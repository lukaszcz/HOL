(* Typed parser DATA, with genuine graph leaves and owned closure frames. *)
structure SmtLib_GraphParserValue :> SmtLib_GraphParserValue =
struct
  structure G = SmtReplayGraph
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphParserValue"
  datatype value = Value of {owner:unit ref,id:int}
  datatype view = Variable of G.variable_kind * Term.term
    | Constant of Term.term | RetainedGraph
    | Application of value * value
    | Abstraction of {binder:value,body:value,body_frame:G.scope}
  type entry =
    {scope:G.scope,hol_type:Type.hol_type,view:view,free:int list,
     graph_node:G.node option,closure:G.closure_child option}
  type owned_scope =
    {scope:G.scope,parent:G.scope,bindings:(Term.term * value) list,
     active:bool ref}
  datatype context = Context of
    {owner:unit ref,graph:G.graph,scope:G.scope,
     spend_owner:IntInf.int -> unit,retire_owner:unit -> unit,
     active:bool ref,next:int ref,
     entries:(int,entry) Redblackmap.dict ref,
     leaves:(int,value) Redblackmap.dict ref,
     constructor_children:(int,value) Redblackmap.dict ref,
     mapped:(int,value) Redblackmap.dict ref,
     applications:((int * int * int),value) Redblackmap.dict ref,
     scopes:(int,owned_scope) Redblackmap.dict ref,order:owned_scope list ref}
  fun compare_application ((ls,lf,la),(rs,rf,ra)) =
    case Int.compare (ls,rs) of EQUAL =>
      (case Int.compare (lf,rf) of EQUAL => Int.compare (la,ra)
         | result => result) | result => result
  fun close (Context {active,graph,order,...}) =
    let
      val _ = active := false
      fun release ({scope,active,...}:owned_scope) =
        if not (!active) then () else
          (G.close_scope graph scope;active := false)
      fun releases [] failure =
            Option.app (fn primary => raise primary) failure
        | releases (scope::rest) failure =
            let val outcome = Exn.capture release scope
                val failure = case (failure,outcome) of
                    (NONE,Exn.Exn primary) => SOME primary | _ => failure
            in releases rest failure end
    in releases (!order) NONE end
  fun failure_requires_propagation (Context {active,...}) = not (!active)
  fun protected (context as Context {retire_owner,...}) action = action ()
    handle primary =>
      ((retire_owner () handle _ => ());
       (close context handle _ => ());raise primary)
  fun tick (context as Context {spend_owner,...}) amount =
    protected context (fn () => spend_owner amount)
  val spend = tick
  val protect = protected
  fun create {graph,scope,spend=spend_owner,retire=retire_owner} =
    Context {owner=ref (),graph=graph,scope=scope,
      spend_owner=spend_owner,retire_owner=retire_owner,
      active=ref true,next=ref 0,
      entries=ref (Redblackmap.mkDict Int.compare),
      leaves=ref (Redblackmap.mkDict Int.compare),
      constructor_children=ref (Redblackmap.mkDict Int.compare),
      mapped=ref (Redblackmap.mkDict Int.compare),
      applications=ref (Redblackmap.mkDict compare_application),
      scopes=ref (Redblackmap.mkDict Int.compare),order=ref []}
  fun key (_:context) (Value {id,...}) = id
  fun saved (Context {entries,...}) id = Redblackmap.find (!entries,id)
  fun row context current = saved context (key context current)
  fun view context current = #view (row context current)
  fun type_of context current = #hol_type (row context current)
  fun scope_of context current = #scope (row context current)
  fun value (Context {owner,...}) id = Value {owner=owner,id=id}
  fun free_variables context current =
    let fun copy [] = []
          | copy (id::rest) =
              (tick context 1;value context id :: copy rest)
    in copy (#free (row context current)) end
  fun remember (context as Context {entries,next,...}) scope ty syntax free
      graph_node =
    let
      val _ = tick context 1 val Context {graph,...} = context
      val id = !next val _ = next := id+1
      val closure = Option.map (G.closure_root graph scope) graph_node
      val row:entry = {scope=scope,hol_type=ty,view=syntax,free=free,
        graph_node=graph_node,closure=closure}
      val _ = entries := Redblackmap.insert (!entries,id,row)
    in value context id end
  fun graph_leaf context node = protected context (fn () =>
    let
      val _ = tick context 1
      val Context {graph,leaves,next,...} = context
      val scope = G.node_scope graph node
    in case Redblackmap.peek (!leaves,G.node_id node) of
        SOME current => current
      | NONE =>
          let val (syntax,free) = case G.view graph node of
                  G.Variable (kind,lexical) =>
                    (Variable (kind,lexical),[!next])
                | G.Constant _ =>
                    (Constant (G.representative graph node),[])
                | _ => raise ERR "leaf" "graph leaf is not atomic"
              val current = remember context scope (G.type_of graph node)
                syntax free (SOME node)
              val _ = leaves := Redblackmap.insert
                (!leaves,G.node_id node,current)
          in current end
    end)
  fun variable context scope kind lexical = protected context (fn () =>
    let val _ = tick context 1
        val Context {graph,...} = context
        val node = G.variable graph scope kind lexical
    in graph_leaf context node end)
  fun fresh_bound context scope lexical = protected context (fn () =>
    let val _ = tick context 1
        val Context {graph,...} = context
    in graph_leaf context
      (G.fresh_bound_variable graph scope lexical) end)
  fun fresh_flexible context scope lexical = protected context (fn () =>
    let val _ = tick context 1
        val Context {graph,...} = context
    in graph_leaf context
      (G.fresh_flexible_variable graph scope lexical) end)
  fun mapped_variable context {identity,kind,lexical} =
    protected context (fn () =>
      let val _ = tick context 1
          val Context {mapped,...} = context in
        case Redblackmap.peek (!mapped,identity) of
          SOME current =>
            let val _ = case view context current of
                    Variable (held,name) =>
                      if held=kind andalso Term.aconv name lexical then () else
                        raise ERR "mapped_variable" "mapping identity changed"
                  | _ => raise ERR "mapped_variable" "mapping identity changed"
            in current end
        | NONE =>
            let val Context {scope=root,next,...} = context
                val _ = if Term.is_var lexical then () else
                  raise ERR "mapped_variable" "mapping variable is not atomic"
                val current = remember context root (Term.type_of lexical)
                  (Variable (kind,lexical)) [!next] NONE
                val _ = mapped := Redblackmap.insert (!mapped,identity,current)
            in current end
      end)
  fun import context scope maximum original = protected context (fn () =>
    let
      val _ = tick context 1
      val Context {graph,...} = context
      (* Fuse the mandatory import lookup and raw contract. This never
         speculatively spends Work on an optional geometry miss; completed
         native DATA replaces the original raw visitor, not its payment. *)
      val source = G.import_sized_with_policy graph scope maximum
        {original=original,admit=tick context}
        handle G.RawImportBound =>
          raise ERR "import" "source exceeds bounded contract"
      val node = #node source
    in case G.view graph node of
        G.Variable _ => graph_leaf context node
      | G.Constant _ => graph_leaf context node
      | _ =>
          let val free = List.map (fn lexical => graph_leaf context
                (G.resolve_variable graph scope lexical))
                (Term.free_vars original)
          in remember context scope (G.type_of graph node) RetainedGraph
            (List.map (key context) free) (SOME node) end
    end)
  fun constructor_view context current = protected context (fn () =>
    let
      val original = row context current
      val Context {graph,constructor_children,...} = context
      fun observed G.DependencyVisit = tick context 1
        | observed G.DependencyCompare = tick context 1
        | observed (G.DependencyExcluded entries) =
            tick context (IntInf.fromInt (length entries)+1)
        | observed (G.DependencyVisited entries) =
            tick context (IntInf.fromInt (length entries)+1)
        | observed _ = tick context 1
      fun child node =
        let val _ = tick context 1 in
          case Redblackmap.peek (!constructor_children,G.node_id node) of
            SOME value => SOME value
          | NONE => case G.view graph node of
              G.Variable _ => SOME (graph_leaf context node)
            | G.Constant _ => SOME (graph_leaf context node)
            | _ => case G.free_variable_nodes_observed observed graph node of
                NONE => NONE
              | SOME variables =>
                  let val free = List.map (fn variable =>
                        (tick context 1;
                         key context (graph_leaf context variable)))
                        variables
                      val value = remember context (#scope original)
                        (G.type_of graph node) RetainedGraph free (SOME node)
                      val _ = constructor_children := Redblackmap.insert
                        (!constructor_children,G.node_id node,value)
                  in SOME value end
        end
    in case (#view original,#graph_node original) of
        (RetainedGraph,SOME node) =>
          (case G.view graph node of
             G.Application (f,x) =>
               (case (child f,child x) of
                  (SOME f,SOME x) => Application (f,x)
                | _ => RetainedGraph)
           | _ => RetainedGraph)
      | _ => #view original
    end)

  fun literal context scope maximum original = protected context (fn () =>
    let val _ = tick context 1
        val _ = case SmtReplayImport.raw_size_with_policy maximum original of
            SOME _ => () | NONE =>
              raise ERR "literal" "literal exceeds bounded contract"
        val _ = if null (Term.free_vars original) then () else
          raise ERR "literal" "literal contains an unowned free variable"
    in if Term.is_const original then
        let val Context {graph,...} = context
        in graph_leaf context (G.constant graph scope original) end
      else import context scope maximum original end)
  fun union context left right =
    let val _ = tick context (IntInf.fromInt (length left+length right))
    in Redblackset.listItems (Redblackset.addList
      (Redblackset.addList (Redblackset.empty Int.compare,left),right)) end
  fun application_body on_type_error context scope (function,argument) =
    let
      val _ = tick context 1
      val (domain,range) = Type.dom_rng (type_of context function)
        handle error as Feedback.HOL_ERR _ =>
          (on_type_error error;raise error)
      val _ = if Type.compare (domain,type_of context argument)=EQUAL then ()
        else let val error=ERR "application" "application operand type mismatch"
             in on_type_error error;raise error end
      val index = (G.scope_id scope,key context function,key context argument)
      val Context {applications,...} = context
    in case Redblackmap.peek (!applications,index) of
        SOME current => current
      | NONE =>
          let val free = union context (#free (row context function))
                (#free (row context argument))
              val current = remember context scope range
                (Application (function,argument)) free NONE
              val _ = applications := Redblackmap.insert
                (!applications,index,current)
          in current end
    end
  fun application context scope operands =
    protected context (fn () => application_body ignore context scope operands)
  exception IndexApplicationTypeError of exn
  fun index_application context scope operands =
    application_body (fn error => raise IndexApplicationTypeError error)
      context scope operands
    handle typed as IndexApplicationTypeError _ => raise typed
      | primary => protected context (fn () => raise primary)
  fun abstraction context scope {binder,body,body_frame} =
    protected context (fn () =>
      let
        val _ = tick context 1
        val _ = case view context binder of Variable (G.Bound,_) => ()
          | _ => raise ERR "abstraction" "binder is not an owned Bound value"
        val identity = key context binder
        fun exclude [] = []
          | exclude (id::rest) =
              (tick context 1;
               if id=identity then exclude rest else id::exclude rest)
        val free = exclude (#free (row context body))
        val ty = Type.--> (type_of context binder,type_of context body)
      in remember context scope ty
        (Abstraction {binder=binder,body=body,body_frame=body_frame}) free NONE
      end)
  fun register_scope (context as Context {scopes,order,...}) scope parent
      bindings =
    let val row:owned_scope =
          {scope=scope,parent=parent,bindings=bindings,active=ref true}
        val _ = order := row :: !order
        val _ = scopes := Redblackmap.insert (!scopes,G.scope_id scope,row)
    in scope end
  fun new_scope context parent bindings = protected context (fn () =>
    let val _ = tick context 2
        val Context {graph,...} = context
        val _ = List.app (fn (lexical,current) =>
          (if Term.is_var lexical andalso
               Type.compare
                 (Term.type_of lexical,type_of context current)=EQUAL
             then () else raise ERR "scope" "ill-typed lexical binding"))
          bindings
        val scope = G.new_scope graph parent []
    in register_scope context scope parent bindings end)
  fun new_construction_scope context
      (request as {lexical,construction}) =
    protected context (fn () =>
      let
        val _ = tick context 2
        val Context {graph,scopes,...} = context
        fun collect current =
          if current=construction then [] else
            case Redblackmap.peek (!scopes,G.scope_id current) of
                NONE => []
              | SOME {parent,bindings,...} =>
                  let val _ = tick context 1
                      fun append [] tail = tail
                        | append (binding::rest) tail =
                            (tick context 1;binding::append rest tail)
                  in append bindings (collect parent) end
        val bindings = collect lexical
        val scope = G.new_construction_scope graph request
      in register_scope context scope construction bindings end)
  (* Scope creation prepays its eventual release. Cleanup must remain
     available after Work/context retirement and must not mask a Primary.
     Only scopes found in this context's private owned table can close. *)
  fun close_scope (Context {graph,scopes,...}) scope =
    case Redblackmap.peek (!scopes,G.scope_id scope) of
        SOME {active,...} =>
          if !active then
            (G.close_scope graph scope;active := false) else ()
      | NONE => raise ERR "scope" "scope is not owned by parser values"
  fun lexical_lookup context caller lexical =
    let
      val Context {scopes,...} = context
      fun lookup scope =
        let val _ = tick context 1 in
          case Redblackmap.peek (!scopes,G.scope_id scope) of NONE => NONE
          | SOME {parent,bindings,...} =>
              (case List.find (fn (name,_) => Term.aconv name lexical)
                  bindings of
                 SOME (_,current) => SOME current | NONE => lookup parent)
        end
    in lookup caller end
  fun resolve_variable context caller lexical = protected context (fn () =>
    case lexical_lookup context caller lexical of
        SOME current => current
      | NONE => let val Context {graph,...} = context in
          graph_leaf context (G.resolve_variable graph caller lexical)
        end)
  fun reference context caller (lexical,default) = protected context (fn () =>
    let
      val Context {graph,...} = context
    in case lexical_lookup context caller lexical of
        SOME current => current
      | NONE =>
          (case #graph_node (row context default) of
             SOME node =>
               (case view context default of Variable _ =>
                  graph_leaf context
                    (G.resolve_reference graph caller lexical node)
                | _ => default)
           | NONE => default)
    end)

  datatype natural_index = NaturalIndex of Arbnum.num
    | ExpandedIndex | OpaqueIndex | NonNaturalIndex
  datatype index_term = ParserIndexTerm of value | GraphIndexTerm of G.node
  datatype index_view = IndexAtom of Term.term
    | IndexApplication of index_term * index_term
    | IndexBinder of index_term
    | IndexOther of IntInf.int option

  fun natural_index_with_policy context maximum original =
    protected context (fn () =>
    let
      val _ = tick context 64
      val Context {graph,...} = context
      exception NotNumber
      fun normalize (current as ParserIndexTerm value) =
            let val held = row context value in
              case (#view held,#graph_node held) of
                  (RetainedGraph,SOME node) => GraphIndexTerm node
                | (RetainedGraph,NONE) =>
                    raise ERR "natural_index" "missing retained backing"
                | _ => current
            end
        | normalize current = current
      fun guarded action = protected context (fn () =>
        (tick context 4;action ()))
      fun identity current = guarded (fn () => case normalize current of
          ParserIndexTerm value => (0,key context value)
        | GraphIndexTerm node =>
            (1,G.node_id node))
      fun compare_key ((lr,lk,ln),(rr,rk,rn)) =
        (tick context 1;
         case IntInf.compare (lr,rr) of EQUAL =>
           (case Int.compare (lk,rk) of EQUAL => Int.compare (ln,rn)
              | result => result)
         | result => result)
      val sizes = ref (Redblackmap.mkDict compare_key)
      val bit_values = ref (Redblackmap.mkDict compare_key)
      val naturals = ref (Redblackmap.mkDict compare_key)
      val integers = ref (Redblackmap.mkDict compare_key)
      fun memo table current compute =
        let val (kind,id) = identity current
            val revision = G.validation_revision graph
            val index = (revision,kind,id)
            val _ = tick context 1
        in case Redblackmap.peek (!table,index) of
            SOME answer => answer
          | NONE =>
              let val answer = compute ()
                  val _ = if G.validation_revision graph=revision then
                    (tick context 1;
                     table:=Redblackmap.insert (!table,index,answer)) else ()
              in answer end
        end
      fun observe current = guarded (fn () => case normalize current of
          ParserIndexTerm value =>
            (case view context value of
                Constant atom => IndexAtom atom
              | Application (left,right) => IndexApplication
                  (ParserIndexTerm left,ParserIndexTerm right)
              | Abstraction {body,...} => IndexBinder (ParserIndexTerm body)
              | Variable _ => IndexOther (SOME 1)
              | RetainedGraph =>
                  raise ERR "natural_index" "unresolved retained backing")
        | GraphIndexTerm node =>
            (case G.view graph node of
                G.Constant _ => IndexAtom (G.representative graph node)
              | G.Application (left,right) => IndexApplication
                  (GraphIndexTerm left,GraphIndexTerm right)
              | G.Variable _ => IndexOther (SOME 1)
              | _ => IndexOther (G.unfolded_nodes_with_policy graph
                  G.RawNodes maximum node)))
      fun bounded amount = case maximum of
          SmtReplayResourcePolicy.Uncapped => amount
        | SmtReplayResourcePolicy.AtMost bound =>
            if amount<=bound then amount else bound+1
      fun amount current =
        let val (kind,id) = identity current
            val revision = G.validation_revision graph
            val index = (revision,kind,id)
            val _ = tick context 1
        in case Redblackmap.peek (!sizes,index) of
            SOME answer => SOME answer
          | NONE =>
              let val answer = case observe current of
                      IndexAtom _ => SOME 1
                    | IndexOther amount => amount
                    | IndexBinder body =>
                        Option.map (fn n => bounded (n+1)) (amount body)
                    | IndexApplication (left,right) =>
                        let val left = amount left val right = amount right
                        in case (left,right) of (SOME a,SOME b) =>
                          SOME (bounded (1+a+b)) | _ => NONE end
                  val _ = case answer of NONE => () | SOME n =>
                    if G.validation_revision graph=revision then
                      (tick context 1;
                       sizes:=Redblackmap.insert (!sizes,index,n)) else ()
              in answer end
        end
      fun matches current expected = case observe current of
          IndexAtom atom => Term.same_const atom expected | _ => false
      fun application current = case observe current of
          IndexApplication pair => pair | _ => raise NotNumber
      fun unary expected current =
        let val (head,argument) = application current in
          if matches head expected then argument else raise NotNumber end
      fun bits current = memo bit_values current (fn () =>
        if matches current numSyntax.alt_zero_tm then (Arbnum.zero,0)
        else
          let val (head,argument) = application current
              val addition = if matches head numSyntax.bit1_tm then Arbnum.one
                else if matches head numSyntax.bit2_tm then Arbnum.two
                else raise NotNumber
              val (previous,depth) = bits argument
              val _ = tick context (depth+1)
          in (Arbnum.+ (Arbnum.* (Arbnum.two,previous),addition),depth+1) end)
      fun natural current = memo naturals current (fn () =>
        if matches current numSyntax.zero_tm then Arbnum.zero else
          #1 (bits (unary numSyntax.numeral_tm current)))
      fun integer current = memo integers current (fn () =>
        let val (head,argument) = application current in
          if matches head intSyntax.negate_tm then Arbint.~ (integer argument)
          else if matches head intSyntax.int_injection then
            Arbint.fromNat (natural argument)
          else raise NotNumber end)
      val root = ParserIndexTerm original
      val result = case amount root of NONE => OpaqueIndex
        | SOME size => if not (SmtReplayResourcePolicy.allows maximum size)
            then ExpandedIndex
            else
              ((NaturalIndex (natural root)
                handle NotNumber => NaturalIndex
                  (Arbint.toNat (integer root)))
               handle NotNumber => NonNaturalIndex)
    in result end)

  datatype graph_correspondence = Corresponding | DifferentGraphSyntax
    | NeedsGraphOpening of G.scope * G.node
  datatype comparison_term = ParserTerm of value
    | GraphTerm of G.scope * G.node
  fun corresponds_to_graph_with_policy context caller
      {value=original,node=target} = protected context (fn () =>
    let
      val Context {graph,...} = context
      fun step () = tick context 1
      fun normalize (ParserTerm current) =
            let val held = row context current
            in case #graph_node held of SOME node =>
                  GraphTerm (#scope held,node)
              | NONE => ParserTerm current end
        | normalize current = current
      fun identity current =
        (step ();case normalize current of
            ParserTerm value => (0,key context value)
          | GraphTerm (_,node) => (1,G.node_id node))
      fun compare_pair ((la,lb),(ra,rb)) =
        (tick context 1;case Int.compare (la,ra) of
            EQUAL => Int.compare (lb,rb) | order => order)
      fun compare_environment ((left,a),(right,b)) =
        case compare_pair (left,right) of EQUAL => Int.compare (a,b)
          | order => order
      fun compare_key ((la,lf,ls,ln,le),(ra,rf,rs,rn,re)) =
        case compare_pair (la,ra) of EQUAL =>
          (case Int.compare (lf,rf) of EQUAL =>
          (case Int.compare (ls,rs) of EQUAL =>
             (case Int.compare (ln,rn) of EQUAL =>
                List.collate compare_environment (le,re) | order => order)
           | order => order) | order => order) | order => order
      val memo = ref (Redblackmap.mkDict compare_key)
      val type_weights=ref ([]:(Type.hol_type * IntInf.int) list)
      fun type_weight ty =
        let
          fun lookup []=NONE
            | lookup ((held,amount)::rest)=
                (step ();if Portable.pointer_eq (ty,held) then SOME amount
                 else lookup rest)
        in case lookup (!type_weights) of SOME amount=>amount
          | NONE=>
              let val _=step ()
                  val amount=if Type.is_vartype ty then
                      1+IntInf.fromInt (String.size (Type.dest_vartype ty))
                    else List.foldl (fn (child,total)=>
                      total+type_weight child) 1 (#2 (Type.dest_type ty))
                  val _=step ()
                  val _=type_weights:=(ty,amount):: !type_weights
              in amount end
        end
      fun same_type left right =
        let val a=type_weight left val b=type_weight right
            val _=tick context (1+a+b)
        in Type.compare (left,right)=EQUAL end
      fun same_constant left right =
        let val {Thy=a,Name=b,...}=Term.dest_thy_const left
            val {Thy=c,Name=d,...}=Term.dest_thy_const right
            val _=tick context (1+IntInf.fromInt (String.size a)+
              IntInf.fromInt (String.size b)+IntInf.fromInt (String.size c)+
              IntInf.fromInt (String.size d))
        in Term.same_const left right end
      fun compare current frame node environment =
        let
          val _ = step ()
          val current = normalize current
          val id = identity current
          val environment_key = List.map (fn (left,right) =>
            (step ();(left,G.node_id right))) environment
          val left_frame = case current of ParserTerm value =>
                scope_of context value | GraphTerm (scope,_) => scope
          val index = (id,G.scope_id left_frame,G.scope_id frame,
            G.node_id node,environment_key)
          fun result () =
            let
              val bound = List.find (fn (held,_) => (step ();held=id))
                environment
              val captured = List.exists (fn (_,held) => (step ();held=node))
                environment
              val ty = case current of ParserTerm value =>
                    type_of context value
                | GraphTerm (_,left) => G.type_of graph left
              val _ = tick context 1
            in if not (same_type ty (G.type_of graph node)) then
                DifferentGraphSyntax
              else case bound of SOME (_,actual) =>
                  if actual=node then Corresponding else DifferentGraphSyntax
                | NONE => if captured then DifferentGraphSyntax else
                  compare_unbound current frame node environment
            end
        in case Redblackmap.peek (!memo,index) of
            SOME answer => (step ();answer)
          | NONE =>
              let val answer = result () val _ = step ()
                  val _ = memo := Redblackmap.insert (!memo,index,answer)
              in answer end
        end
      and compare_unbound current frame node environment =
        case current of GraphTerm (_,left) =>
            if left=node andalso null environment then Corresponding else
              compare_views current frame node environment
          | _ => compare_views current frame node environment
      and compare_views current frame node environment =
        let
          fun application (left,right) (a,b) =
            case compare left frame a environment of Corresponding =>
              compare right frame b environment | result => result
          fun binder left body =
            let
              val closure = G.binder_closure graph frame node
              val data = G.binder_closure_data graph frame closure
              val left_id = identity left
              val _ = if same_type
                  (case left of ParserTerm value => type_of context value
                     | GraphTerm (_,value) => G.type_of graph value)
                  (G.type_of graph (#binder data)) then () else
                raise ERR "correspondence" "binder type differs"
            in compare body (#body_frame data) (#body data)
              ((left_id,#binder data)::environment) end
          val right = G.view graph node
        in case right of G.OpaqueRetained => NeedsGraphOpening (frame,node)
          | _ =>
            (case current of ParserTerm value =>
                (case view context value of
                    Constant atom =>
                      (case right of G.Constant _ =>
                         if same_constant atom (G.representative graph node)
                           then Corresponding else DifferentGraphSyntax
                       | _ => DifferentGraphSyntax)
                  | Application (left,right_value) =>
                      (case right of G.Application pair =>
                         application (ParserTerm left,ParserTerm right_value)
                           pair | _ => DifferentGraphSyntax)
                  | Abstraction {binder=left,body,...} =>
                      (case right of G.AdmittedBinder _ =>
                         binder (ParserTerm left) (ParserTerm body)
                       | _ => DifferentGraphSyntax)
                  | Variable _ => DifferentGraphSyntax
                  | RetainedGraph =>
                      raise ERR "correspondence" "missing retained backing")
              | GraphTerm (left_frame,value) =>
                  (case (G.view graph value,right) of
                      (G.Variable _,G.Variable _) =>
                        if value=node then Corresponding
                        else DifferentGraphSyntax
                    | (G.Constant _,G.Constant _) =>
                        if same_constant (G.representative graph value)
                            (G.representative graph node) then Corresponding
                        else DifferentGraphSyntax
                    | (G.Application (left,right),G.Application pair) =>
                        application (GraphTerm (left_frame,left),
                          GraphTerm (left_frame,right)) pair
                    | (G.AdmittedBinder _,G.AdmittedBinder _) =>
                        let val data = G.binder_closure_data graph left_frame
                              (G.binder_closure graph left_frame value)
                        in binder
                          (GraphTerm (#binder_frame data,#binder data))
                          (GraphTerm (#body_frame data,#body data)) end
                    | (G.OpaqueRetained,_) =>
                        NeedsGraphOpening (left_frame,value)
                    | _ => DifferentGraphSyntax))
        end
    in compare (ParserTerm original) caller target [] end)
  datatype proof_term = ProofValue of context * value
    | ProofGraph of context * value * G.scope * G.closure_child
  datatype proof_view = ProofVariable of G.variable_kind * Term.term
    | ProofConstant of Term.term | ProofApplication of proof_term * proof_term
    | ProofAbstraction of
        {binder:proof_term,body:proof_term,body_frame:G.scope}
    | ProofOpaque
  fun proof_term context current = protected context (fn () =>
    let val held=row context current in
      case (#graph_node held,#closure held) of
          (SOME _,SOME child)=>ProofGraph (context,current,#scope held,child)
        | (NONE,NONE)=>ProofValue (context,current)
        | _=>raise ERR "proof_view" "invalid retained backing"
    end)
  fun proof_key context term = protected context (fn () =>
    let val Context {graph,...}=context
    in case term of ProofValue (_,current)=>(0,key context current)
      | ProofGraph (_,_,caller,child)=>
          (1,G.node_id (G.closure_child_node graph caller child)) end)
  fun proof_graph_reference context term = protected context (fn () =>
    let val _ = tick context 2
        val Context {graph,...} = context
    in case term of ProofValue _ => NONE
      | ProofGraph (_,_,caller,child) =>
          let val _ = tick context 4
              val node = G.closure_child_node graph caller child
          in SOME {graph=graph,scope=caller,child=child,node=node} end
    end)
  fun proof_type_of context term = protected context (fn () =>
    let val Context {graph,...}=context
    in case term of ProofValue (_,current)=>type_of context current
      | ProofGraph (_,_,caller,child)=>
          G.type_of graph (G.closure_child_node graph caller child) end)
  fun proof_view context term = protected context (fn () =>
    let val _=tick context 1
        val Context {graph,...}=context
    in case term of ProofValue (_,current)=>
        (case view context current of
            Variable pair=>ProofVariable pair
          | Constant atom=>ProofConstant atom
          | Application (left,right)=>ProofApplication
              (proof_term context left,proof_term context right)
          | Abstraction {binder,body,body_frame}=>ProofAbstraction
              {binder=proof_term context binder,body=proof_term context body,
               body_frame=body_frame}
          | RetainedGraph=>
              raise ERR "proof_view" "unresolved retained backing")
      | ProofGraph (_,anchor,caller,child)=>
          let val node=G.closure_child_node graph caller child
              fun retained child=ProofGraph (context,anchor,caller,child)
          in case G.view graph node of
              G.Variable pair=>ProofVariable pair
            | G.Constant _=>ProofConstant (G.representative graph node)
            | G.Application _=>
                let val (left,right)=G.closure_application_children graph
                      caller child
                in ProofApplication (retained left,retained right) end
            | G.AdmittedBinder _=>
                let val closure=G.closure_child_binder graph caller child
                    val data=G.binder_closure_data graph caller closure
                    val binder=G.closure_root graph (#binder_frame data)
                      (#binder data)
                    val body=G.binder_closure_body graph caller closure
                in ProofAbstraction
                  {binder=ProofGraph (context,anchor,#binder_frame data,
                     binder),body=retained body,body_frame= #body_frame data}
                end
            | G.OpaqueRetained=>ProofOpaque
          end
    end)
end
