(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtReplayGraph :> SmtReplayGraph =
struct
  structure R = ReplayRedblackPrivateWork
  val ERR = Feedback.mk_HOL_ERR "SmtReplayGraph"
  datatype node = Node of {id : int}
  datatype scope = Scope of {id : int}
  datatype variable_kind = RigidSource | SolverFlexible | Generated | Bound
  datatype view =
      Variable of variable_kind * Term.term
    | Constant of KernelSig.kernelid
    | Application of node * node
    | OpaqueRetained
    | AdmittedBinder of {binder : node, body : node, frame : scope}
  datatype metric = RawNodes | BinderInclusiveNodes
  datatype variable_summary = Known of Term.term list | Unknown
  type source = {node : node, original : Term.term, bridge : Thm.thm}
  (* Captured only by genuine initial admission, never reconstructed by a
     getter or adopted from a later canonical/source-anchor lookup. *)
  type admitted_binder_origin =
    {scope : scope,
     binder_term : Term.term,binder : node,frame : scope,
     body_frame : scope,body : source,node : node,
     raw : IntInf.int,epoch : int,symbols : int}
  (* Closure provenance is canonical constructor metadata, not raw Source. *)
  type binder_closure_creation =
    {node : node,declaring_scope : scope,
     binder : node,binder_term : Term.term,binder_frame : scope,
     body : node,body_frame : scope}
  datatype binder_closure_record = ClosureRecord of
    {node : node,node_frame : scope,
     creation : binder_closure_creation,
     backing : binder_closure_record option}
  datatype closure_child =
      ClosureRoot of {caller : scope,node : node}
    | ClosureBodyChild of
        {parent : closure_child,record : binder_closure_record}
  datatype binder_closure = BinderClosure of
    {child : closure_child,record : binder_closure_record}
  datatype opened_recipe = OpenedAtom
    | OpenedBinder of admitted_binder_origin
    | OpenedApplication of node * node
  type opened_record =
    {source : source, recipe : opened_recipe, raw : IntInf.int option}
  datatype opaque_profile = OpaqueProfile of
    {scope : scope,node : node,
     raw : int,inc : int,ann : IntInf.int,ty : IntInf.int,
     type_bytes : IntInf.int,types : Type.hol_type list,
     ready : unit -> bool}
  datatype origin = ImportedSource | ConstructedSyntax

  datatype type_key = TypeVariable of string
    | TypeOperator of KernelSig.kernelid * int list
  datatype key = VariableKey of int * int * string * int
    | ConstantKey of KernelSig.kernelid * int
    | ApplicationKey of int * int * int
  datatype native_raw = UnknownRaw | KnownRaw of IntInf.int
    | ApplicationRaw of native_raw ref * native_raw ref
  fun known_raw cell = case !cell of KnownRaw count => SOME count | _ => NONE
  type entry = {scope : scope, ty : Type.hol_type, type_id : int,
                term : Term.term, view : view,
                raw : int option, inclusive : int option,
                source : source option ref,
                (* Exact UNFOLDED native raw geometry, not the saturated
                   legacy raw metric and never admission permission. *)
                exact_raw : native_raw ref}
  (* Exactly one authoritative semantic representation per graph.
     FixedStorage metadata IDs below are a separate, unchanged API. *)
  type frame = {parent : scope option, active : bool ref,
                bindings : ((string * int), node) Redblackmap.dict}
  type cached_type = Type.hol_type * (int * int)
  type legacy_index_state =
    {types:(type_key,int) Redblackmap.dict ref,
     keys:(key,node) Redblackmap.dict ref,
     entries:(int * entry) option array,
     frames:(int * frame) array,
     metrics:(int,(IntInf.int * IntInf.int) option) Redblackmap.dict ref,
     recent:cached_type list ref,
     recent_size:int ref,
     retained:cached_type list ref}
  type paid_index_state =
    {root:scope,meter:R.scope_meter,
     types:int R.graph_key_map ref,keys:node R.graph_key_map ref,
     recent:(Type.hol_type * int) list ref,
     empty_placeholders:Term.term R.int_map}
  datatype semantic_indices = LegacyIndices of legacy_index_state
    | PaidIndices of paid_index_state
  type graph =
    {next : int ref, next_scope : int ref,
     scope_retirements : IntInf.int ref,
     validation_changes : IntInf.int ref,
     nodes : entry R.int_map ref,
     scopes : frame R.int_map ref,
     indices : semantic_indices,
     imports : (Term.term * int * source * native_raw ref)
       list Array.array,
     binders : (int, (Term.term, admitted_binder_origin) Redblackmap.dict)
               Redblackmap.dict ref,
     binder_closures : (int,binder_closure_record) Redblackmap.dict ref,
     opened_views : ((int * int), opened_record) Redblackmap.dict ref,
     partial_profiles : (int,opaque_profile list) Redblackmap.dict ref,
     reserved : R.string_set ref,
     placeholders : Term.term R.int_map ref,
     next_name : int ref, next_bound_name : int ref,
     next_flexible_name : int ref,
     equalities : ((int * int), Thm.thm) Redblackmap.dict ref}

  fun node_id (Node {id, ...}) = id
  fun scope_id (Scope {id, ...}) = id
  fun pair_compare compare1 compare2 ((a,b), (c,d)) =
    case compare1 (a,c) of EQUAL => compare2 (b,d) | order => order
  fun list_compare _ ([], []) = EQUAL
    | list_compare _ ([], _) = LESS
    | list_compare _ (_, []) = GREATER
    | list_compare compare (x::xs, y::ys) =
        (case compare (x,y) of EQUAL => list_compare compare (xs,ys)
         | order => order)
  fun type_compare (TypeVariable a, TypeVariable b) = String.compare (a,b)
    | type_compare (TypeVariable _, _) = LESS
    | type_compare (_, TypeVariable _) = GREATER
    | type_compare (TypeOperator (a,xs), TypeOperator (b,ys)) =
        pair_compare KernelSig.id_compare (list_compare Int.compare)
          ((a,xs), (b,ys))
  fun key_compare (VariableKey (s,k,n,t), VariableKey (s',k',n',t')) =
        pair_compare (pair_compare Int.compare Int.compare)
          (pair_compare String.compare Int.compare)
          (((s,k),(n,t)), ((s',k'),(n',t')))
    | key_compare (VariableKey _, _) = LESS
    | key_compare (_, VariableKey _) = GREATER
    | key_compare (ConstantKey x, ConstantKey y) =
        pair_compare KernelSig.id_compare Int.compare (x,y)
    | key_compare (ConstantKey _, _) = LESS
    | key_compare (_, ConstantKey _) = GREATER
    | key_compare (ApplicationKey (s,l,r), ApplicationKey (s',l',r')) =
        pair_compare Int.compare (pair_compare Int.compare Int.compare)
          ((s,(l,r)), (s',(l',r')))

  val cap = case Int.maxInt of SOME maximum => maximum
    | NONE => 1073741823
  fun plus a b = if a >= cap - b then cap else a + b
  fun sum a b = case (a,b) of
      (SOME x, SOME y) => SOME (plus 1 (plus x y))
    | _ => NONE
  fun new () : graph =
    let val root_active = ref true
        val vacant = {parent = NONE,active = ref false,
          bindings = Redblackmap.mkDict
            (pair_compare String.compare Int.compare)}
    in
      {next = ref 0, next_scope = ref 1,
       scope_retirements = ref 0,
       validation_changes = ref 0,
       nodes = ref (R.empty_int ()),
       scopes = ref (R.put_int
         (R.empty_int (), 0,
          {parent = NONE, active = root_active,
           bindings = Redblackmap.mkDict
             (pair_compare String.compare Int.compare)})),
       indices = LegacyIndices
         {keys=ref (Redblackmap.mkDict key_compare),
          types=ref (Redblackmap.mkDict type_compare),
          entries=Array.array (256,NONE),
          (* 256 scope hints keyed by the low 8 ID bits; each vacant
             slot holds an ID that never maps to that slot. *)
          frames=Array.tabulate (256,fn slot => (slot+1,vacant)),
          metrics=ref (Redblackmap.mkDict Int.compare),recent=ref [],
          recent_size=ref 0,retained=ref []},
       imports = Array.array (4093, []),
       binders = ref (Redblackmap.mkDict Int.compare),
       binder_closures = ref (Redblackmap.mkDict Int.compare),
       opened_views = ref (Redblackmap.mkDict
         (pair_compare Int.compare Int.compare)),
       partial_profiles = ref (Redblackmap.mkDict Int.compare),
       reserved = ref (R.empty_string ()),
       placeholders = ref (R.empty_int ()),
       next_name = ref 0, next_bound_name = ref 0,
       next_flexible_name = ref 0,
       equalities = ref (Redblackmap.mkDict
         (pair_compare Int.compare Int.compare))}
    end
  fun root_scope (g : graph) = Scope {id=0}
  (* Slot of an ID in the 256-entry legacy hints: [id mod 256]. *)
  fun hint_slot id = Word.toIntX (Word.andb (Word.fromInt id,0w255))
  fun legacy_scope_frame (g : graph) frames slot id =
    case R.peek_int (!(#scopes g),id) of
        SOME frame => (Array.update (frames,slot,(id,frame));frame)
      | NONE => raise ERR "scope" "unknown scope"
  fun scope_frame (g : graph) (Scope {id,...}) =
    case #indices g of
        LegacyIndices state =>
            let
              (* Legacy scopes only append and a frame is never replaced,
                 so a direct-mapped hint (256 slots) is exact when its
                 complete ID matches. The persistent map stays
                 authoritative; paid programmes stay unchanged. *)
              val frames = #frames state
              val slot = hint_slot id
              val (saved,frame) = Array.sub (frames,slot)
            in if saved = id then frame
               else legacy_scope_frame g frames slot id
            end
      | PaidIndices p =>
          let val meter= #meter p
              val _=R.scope_meter_charge meter 64
          in case R.scope_lookup_int meter (!(#scopes g),id) of
              SOME frame => frame
            | NONE => raise ERR "scope" "unknown scope" end
  fun descendant g scope ancestor =
    if scope = ancestor then true else
    case #parent (scope_frame g scope) of NONE => false
      | SOME parent => descendant g parent ancestor
  (* A closed required scope is never visible. *)
  fun scope_visible g active required =
    !(#active (scope_frame g required)) andalso descendant g active required
  (* DATA change counter, not admission or Work credit. Every publication
     to the graph's registries and every scope retirement advances it. *)
  fun validation_change (g : graph) =
    #validation_changes g := !(#validation_changes g) + 1
  fun validation_revision (g : graph) = !(#validation_changes g)
  fun unpriced_validation_revision (g : graph) =
    case #indices g of
      LegacyIndices _ => SOME (validation_revision g)
    | PaidIndices _ => NONE
  fun close_scope (g : graph) (Scope {id,...}) =
    let
        (* Retirement is cleanup, not a productive semantic lookup. Use
           THIS exact frame without reopening paid indices or touching
           any other store. Ordinary scope_frame stays paid. *)
        val frame = case R.peek_int (!(#scopes g),id) of
            SOME frame => frame
          | NONE => raise ERR "scope" "unknown scope"
        (* Allocate the unbounded next witness BEFORE changing frame state. *)
        val next = !(#scope_retirements g) + 1
    in validation_change g;
       #active frame := false;#scope_retirements g := next end
  fun legacy_entry (g : graph) entries slot id =
    case R.peek_int (!(#nodes g),id) of
        SOME result => (Array.update (entries,slot,SOME (id,result));result)
      | NONE => raise ERR "node" "unknown node"
  fun entry (g : graph) (Node {id,...}) : entry =
    case #indices g of
        LegacyIndices state =>
            let
              (* Legacy nodes only append. Keep 256 direct-mapped hints,
                 with the complete ID checked on every hit. No lookup
                 grows/copies a backing table. The persistent map
                 remains authoritative; paid programmes stay unchanged. *)
              val entries = #entries state
              val slot = hint_slot id
              val result = case Array.sub (entries,slot) of
                  SOME (saved,result) => if saved=id then result
                    else legacy_entry g entries slot id
                | NONE => legacy_entry g entries slot id
            in result end
      | PaidIndices p =>
          let val meter= #meter p
              val _=R.scope_meter_charge meter 64
          in case R.scope_lookup_int meter (!(#nodes g),id) of
              SOME result => result
            | NONE => raise ERR "node" "unknown node" end
  fun node_scope g node = #scope (entry g node)
  fun type_of g node = #ty (entry g node)
  fun type_id g node = #type_id (entry g node)
  fun representative g node = #term (entry g node)
  fun view g node = #view (entry g node)
  fun source_anchor g node = !(#source (entry g node))
  fun origin g node = if Option.isSome (source_anchor g node) then
      ImportedSource else ConstructedSyntax

  type paid_index_snapshot =
    {types:int R.graph_key_map,keys:node R.graph_key_map,
     recent:(Type.hol_type * int) list,nodes:entry R.int_map,
     scopes:frame R.int_map,reserved:R.string_set,next:int,
     next_scope:int,retirements:IntInf.int,revision:IntInf.int}
  fun paid_index_snapshot (g:graph) (p:paid_index_state) =
    (R.scope_meter_charge (#meter p) 128;
     {types= !(#types p),keys= !(#keys p),recent= !(#recent p),
      nodes= !(#nodes g),scopes= !(#scopes g),reserved= !(#reserved g),
      next= !(#next g),next_scope= !(#next_scope g),
      retirements= !(#scope_retirements g),
      revision= !(#validation_changes g)} : paid_index_snapshot)
  fun paid_first_indices (g:graph) =
    case #indices g of
        LegacyIndices _ =>
          raise ERR "paid_indices" "paid original graph required"
      | PaidIndices p => p
  fun semantic_entry_charge (g:graph) amount =
    case #indices g of LegacyIndices _ => ()
      | PaidIndices p => R.scope_meter_charge (#meter p) amount
  fun semantic_member_name (g:graph) name =
    case #indices g of
        LegacyIndices _ => R.member_string (!(#reserved g),name)
      | PaidIndices p =>
          (R.scope_meter_charge (#meter p) 32;
           R.scope_member_string (#meter p) (!(#reserved g),name))
  val expensive_type = 64
  fun remember_legacy_type (state:legacy_index_state) item =
    (#recent state := item :: !(#recent state);
     #recent_size state := !(#recent_size state) + 1)

  fun seek_retained_type (state:legacy_index_state) ty =
    let
      fun seek _ [] = NONE
        | seek previous ((item as (saved,data))::rest) =
            if Portable.pointer_eq (saved,ty) then
              (#retained state := List.revAppend (previous,rest);
               remember_legacy_type state item;
               SOME data)
            else seek (item::previous) rest
    in seek [] (!(#retained state)) end

  fun seek_legacy_type beyond_recent (state:legacy_index_state) ty
      prior entries =
    let
      fun seek _ [] =
            if beyond_recent then seek_retained_type state ty else NONE
        | seek previous ((item as (saved,data))::rest) =
            if Portable.pointer_eq (saved,ty) then
              (if List.null previous then () else
                 #recent state := item :: List.revAppend (previous,rest);
               SOME data)
            else seek (item::previous) rest
    in seek prior entries end

  (* Keep large shared annotations even when many cheap aliases are new.
     Trim between descents, so a traversal can reuse every subtype it has
     visited, including cheap children reached again from another branch. *)
  fun trim_legacy_types (state:legacy_index_state) =
    if !(#recent_size state) < 64 then () else
      let
        val entries = !(#recent state)
        fun retain (item as (_,(_,size)), rest) =
          if size = expensive_type then item :: rest else rest
        val retained = List.foldr retain (!(#retained state))
          (List.drop (entries,32))
      in
        #recent state := List.take (entries,32);
        #recent_size state := 32;
        #retained state := retained
      end
  fun paid_recent_type (g:graph) (p:paid_index_state) ty =
    let val meter= #meter p
        val saved=paid_index_snapshot g p
        fun rebuild previous tail =
          (R.scope_meter_charge meter 32;
           case previous of [] => tail
             | item::rest => rebuild rest (item::tail))
        fun seek previous current =
          (R.scope_meter_charge meter 32;
           case current of [] => NONE
             | (item as (held,id))::rest =>
                 if Portable.pointer_eq (held,ty) then
                   (case previous of [] => SOME id
                    | _ =>
                      let val _=R.scope_meter_charge meter 16
                          val next=item::rebuild previous rest
                          val _=R.scope_meter_charge meter 128
                          val revision= #revision saved+1
                      in #recent p := next;
                         #validation_changes g := revision;SOME id end)
                 else seek (item::previous) rest)
    in seek [] (#recent saved) end
  fun legacy_type_key (state:legacy_index_state) key =
    case Redblackmap.peek (!(#types state),key) of
      SOME id => id
    | NONE =>
        let val id=Redblackmap.numItems (!(#types state))
        in #types state := Redblackmap.insert (!(#types state),key,id);
           id end

  fun legacy_type_miss beyond_recent state ty =
    let
      val {Tyop,Args,...}=Type.dest_thy_typeid ty
      val (ids,size)=legacy_type_arguments beyond_recent state Args
      val data=(legacy_type_key state (TypeOperator (Tyop,ids)),size)
      val _=remember_legacy_type state (ty,data)
    in data end
  and legacy_child_type beyond_recent state ty =
    if Type.is_vartype ty then
      (legacy_type_key state (TypeVariable (Type.dest_vartype ty)),1)
    else
      case seek_legacy_type beyond_recent state ty [] (!(#recent state)) of
        SOME data => data
      | NONE => legacy_type_miss beyond_recent state ty
  and legacy_type_arguments _ _ [] = ([],1)
    | legacy_type_arguments beyond_recent state (child::rest) =
        let val (id,child_size)=legacy_child_type beyond_recent state child
            val (ids,size)=legacy_type_arguments beyond_recent state rest
        in (id::ids,Int.min (expensive_type,child_size+size)) end

  fun legacy_root_miss state ty prior entries =
    case seek_legacy_type true state ty prior entries of SOME (id,_) => id
    | NONE => (trim_legacy_types state; #1 (legacy_type_miss true state ty))

  fun intern_type (g:graph) ty =
    case #indices g of
        LegacyIndices state =>
          if Type.is_vartype ty then
            legacy_type_key state (TypeVariable (Type.dest_vartype ty))
          else
            (case !(#recent state) of
               (first as (saved,(id,_)))::rest =>
                 if Portable.pointer_eq (saved,ty) then id
                 else legacy_root_miss state ty [first] rest
             | [] => legacy_root_miss state ty [] [])
      | PaidIndices state =>
          (case paid_recent_type g state ty of SOME id => id
           | NONE =>
             let val meter= #meter state
                 val _=R.scope_meter_charge meter 64
                 fun children current =
                   (R.scope_meter_charge meter 32;
                    case current of [] => []
                      | child::rest =>
                        let val id=intern_type g child
                            val tail=children rest
                            val _=R.scope_meter_charge meter 8
                        in id::tail end)
                 val key=if Type.is_vartype ty then
                     (R.scope_meter_charge meter 32;
                      R.GraphTypeVariable (Type.dest_vartype ty))
                   else
                     let val _=R.scope_meter_charge meter 64
                         val {Tyop,Args,...}=Type.dest_thy_typeid ty
                         val ids=children Args
                         val _=R.scope_meter_charge meter 16
                     in R.GraphTypeOperator(Tyop,ids) end
                 (* Child-Type progress is retained and witnessed. Only
                    this local parent publication is staged here. *)
                 val saved=paid_index_snapshot g state
                 val _=R.scope_meter_charge meter 64
                 val (id,next)=case R.scope_lookup_graph_key meter
                     (#types saved,key) of
                     SOME id => (id,#types saved)
                   | NONE =>
                       let val id=R.scope_graph_key_count meter (#types saved)
                           val next=R.scope_put_graph_key meter
                             (#types saved,key,id)
                       in (id,next) end
                 val _=R.scope_meter_charge meter 128
                 val recent=(ty,id):: !(#recent state)
                 val revision= #revision saved+1
             in #types state := next;#recent state := recent;
                #validation_changes g := revision;id end)
  fun paid_node_key meter key =
    (R.scope_meter_charge meter 64;
     case key of
         VariableKey(s,k,n,t) => R.GraphVariable(s,k,n,t)
       | ConstantKey(n,t) => R.GraphConstant(n,t)
       | ApplicationKey(s,l,r) => R.GraphApplication(s,l,r))
  fun paid_node_stage (g:graph) (p:paid_index_state)
      (saved:paid_index_snapshot) (fields:entry) =
    let val meter= #meter p
        val _=R.scope_meter_charge meter 128
        val id= #next saved
        val node=Node {id=id}
        val next=id+1
        val nodes=R.scope_put_int meter (#nodes saved,id,fields)
    in (node,next,nodes) end
  fun reserve_names (g:graph) variables =
    case #indices g of
        LegacyIndices _ =>
          let fun reserve variable =
                let val name= #1 (Term.dest_var variable)
                in if List.exists
                    (fn (_,allocated) => #1 (Term.dest_var allocated)=name)
                    (R.list_int (!(#placeholders g))) then
                      raise ERR "reserve_names"
                  "frame/schema variable reserved after placeholder allocation"
                   else (validation_change g;
                     #reserved g := R.add_string (!(#reserved g),name)) end
          in List.app reserve variables end
      | PaidIndices p =>
          let val meter= #meter p
              fun collision name =
                let val _=R.scope_meter_charge meter 64
                    val table= !(#placeholders g)
                    val bound= !(#next g)
                    fun scan index =
                      (R.scope_meter_charge meter 64;
                       if index=bound then false else
                         case R.scope_lookup_int meter (table,index) of
                             NONE => scan(index+1)
                           | SOME term =>
                               let val _=R.scope_meter_charge meter 64
                                   val held= #1 (Term.dest_var term)
                               in if R.scope_compare_graph_key meter
                                   (R.GraphTypeVariable held,
                                    R.GraphTypeVariable name)=EQUAL
                                  then true else scan(index+1) end)
                in if R.same_int (table,#empty_placeholders p) then false
                   else scan 0 end
              fun reserve current =
                (R.scope_meter_charge meter 64;
                 case current of [] => () | term::rest =>
                   let val name= #1 (Term.dest_var term)
                       val _=if collision name then
                         raise ERR "reserve_names"
                  "frame/schema variable reserved after placeholder allocation"
                         else ()
                       val saved=paid_index_snapshot g p
                       val next=R.scope_add_string meter
                         (#reserved saved,name)
                       val _=R.scope_meter_charge meter 128
                       val revision= #revision saved+1
                       val _= #reserved g := next
                       val _= #validation_changes g := revision
                   in reserve rest end)
          in reserve variables end
  fun fresh (g:graph) fields =
    case #indices g of
        LegacyIndices _ =>
          let val id= !(#next g)
              val node=Node {id=id}
          in validation_change g;#next g := id+1;
             #nodes g := R.put_int (!(#nodes g),id,fields);node end
      | PaidIndices p =>
          let val saved=paid_index_snapshot g p
              val (node,next,nodes)=paid_node_stage g p saved fields
              val _=R.scope_meter_charge (#meter p) 128
              val revision= #revision saved+1
          in #nodes g := nodes;#next g := next;
             #validation_changes g := revision;node end
  fun intern (g:graph) key fields =
    case #indices g of
        LegacyIndices state =>
          (case Redblackmap.peek (!(#keys state),key) of
              SOME node => node
            | NONE =>
                let val node=fresh g fields
                in #keys state := Redblackmap.insert
                     (!(#keys state),key,node);node end)
      | PaidIndices p =>
          let val meter= #meter p
              val key=paid_node_key meter key
              val saved=paid_index_snapshot g p
              val found=R.scope_lookup_graph_key meter (#keys saved,key)
              val _=R.scope_meter_charge meter 64
          in case found of
              SOME node => node
            | NONE =>
                let val (node,next,nodes)=paid_node_stage g p saved fields
                    val keys=R.scope_put_graph_key meter
                      (#keys saved,key,node)
                    (* Every persistent root and commit instruction is
                       admitted before publishing either new root. *)
                    val _=R.scope_meter_charge meter 128
                    val revision= #revision saved+1
                in #nodes g := nodes;#keys p := keys;#next g := next;
                   #validation_changes g := revision;
                   node end
          end
  fun kind_id RigidSource = 0 | kind_id SolverFlexible = 1
    | kind_id Generated = 2 | kind_id Bound = 3
  fun variable g scope kind term =
    let
      val _ = semantic_entry_charge g 128
      val scope = case kind of RigidSource => root_scope g | _ => scope
      val (name,ty) = Term.dest_var term
      val tid = intern_type g ty
      val _ = reserve_names g [term]
    in intern g (VariableKey (scope_id scope, kind_id kind, name, tid))
      {scope = scope, ty = ty, type_id = tid, term = term,
       view = Variable (kind,term), raw = SOME 1, inclusive = SOME 1,
       source = ref NONE, exact_raw = ref UnknownRaw}
    end
  fun fresh_bound_variable (g : graph) scope lexical =
    let
      val (requested,ty) = Term.dest_var lexical
      fun available name = not (semantic_member_name g name)
      fun choose () =
        let
          val _ = semantic_entry_charge g 64
          val index = !(#next_bound_name g)
          val _ = #next_bound_name g := index + 1
          val name = requested ^ "_" ^ Int.toString index
        in if available name then name else choose () end
      val name = if available requested then requested else choose ()
    in variable g scope Bound (Term.mk_var (name,ty)) end
  fun fresh_flexible_variable (g : graph) scope lexical =
    let
      val (requested,ty) = Term.dest_var lexical
      fun choose () =
        let
          val _ = semantic_entry_charge g 64
          val index = !(#next_flexible_name g)
          val _ = #next_flexible_name g := index + 1
          val name = "smt_solver_" ^ requested ^ "_" ^ Int.toString index
        in if semantic_member_name g name then choose ()
           else name end
    in variable g scope SolverFlexible (Term.mk_var (choose (),ty)) end
  fun constant_using choose_type g scope term =
    let
      val _ = semantic_entry_charge g 128
      val scope = root_scope g
      val {Name,Ty,...} = Term.dest_thy_constid term
      val tid = choose_type g Ty
    in intern g (ConstantKey (Name,tid))
      {scope = scope, ty = Ty, type_id = tid, term = term,
       view = Constant Name, raw = SOME 1, inclusive = SOME 1,
       source = ref NONE, exact_raw = ref UnknownRaw}
    end
  val constant = constant_using intern_type
  fun new_scope (g : graph) parent bindings =
    let
      fun bind ((term,node),table) =
        let
          val (name,ty) = Term.dest_var term
          val tid = intern_type g ty
          val _ = if tid = type_id g node then () else
            raise ERR "new_scope" "binding type mismatch"
          val _ = reserve_names g [term]
        in Redblackmap.insert (table, (name,tid), node) end
      val table = List.foldl bind
        (Redblackmap.mkDict (pair_compare String.compare Int.compare))
        bindings
      val id = !(#next_scope g)
      val scope = Scope {id=id}
    in
      validation_change g;#next_scope g := id + 1;
      #scopes g := R.put_int (!(#scopes g), id,
        {parent = SOME parent, active = ref true, bindings = table}); scope
    end
  (* Retain exact typed lexical aliases at genuine NEW construction. The
     new child's lifetime follows the construction ancestor, while temporary
     lexical frames can close after the parser returns its abstraction. *)
  fun new_construction_scope (g : graph) {lexical,construction} =
    let
      fun collect current =
        if current = construction then
          Redblackmap.mkDict (pair_compare String.compare Int.compare)
        else
          let val {parent,bindings,...} = scope_frame g current
              val previous = case parent of SOME parent => collect parent
                | NONE => raise ERR "new_construction_scope"
                    "lexical path lost its construction ancestor"
          in Redblackmap.foldl (fn (key,node,table) =>
               Redblackmap.insert (table,key,node)) previous bindings end
      val table = collect lexical
      val id = !(#next_scope g)
      val scope = Scope {id=id}
    in validation_change g;#next_scope g := id+1;
       #scopes g := R.put_int (!(#scopes g),id,
         {parent = SOME construction,active = ref true,bindings = table});
       scope
    end

  fun lookup_binding (g : graph) scope term =
    let
      val key = (#1 (Term.dest_var term), intern_type g (Term.type_of term))
      fun seek scope =
        let val {parent,bindings,...} =
          case R.peek_int (!(#scopes g), scope_id scope) of
            SOME frame => frame | NONE => raise Redblackmap.NotFound
        in case Redblackmap.peek (bindings,key) of SOME node => SOME node
          | NONE => case parent of NONE => NONE | SOME scope => seek scope
        end
    in seek scope end
  fun declaration_variable_key g (_:scope) term =
    let
      val (name,ty) = Term.dest_var term
    in (name,intern_type g ty) end
  fun resolve_variable g scope term =
    case lookup_binding g scope term of SOME node => node
      | NONE => variable g (root_scope g) RigidSource term
  fun resolve_reference g scope term default =
    let
      val _ = if intern_type g (Term.type_of term) = type_id g default then ()
        else raise ERR "resolve_reference" "declaration type mismatch"
    in case lookup_binding g scope term of
          SOME node => node | NONE => default
    end
  fun application_using choose_type g scope (operator,operand) =
    let
      val _ = semantic_entry_charge g 128
      val left = entry g operator
      val right = entry g operand
      val (domain,range) = Type.dom_rng (#ty left)
      val _ = if choose_type g domain = #type_id right then () else
        raise ERR "application" "application operand type mismatch"
      val tid = choose_type g range
      val term = SmtReplayLeafProof.application (semantic_entry_charge g)
        (#term left) (#term right)
    in intern g
      (ApplicationKey (scope_id scope,node_id operator,node_id operand))
      {scope = scope, ty = range, type_id = tid, term = term,
       view = Application (operator,operand),
       raw = sum (#raw left) (#raw right),
       inclusive = sum (#inclusive left) (#inclusive right), source = ref NONE,
       exact_raw=ref (ApplicationRaw (#exact_raw left,#exact_raw right))}
    end

  val application = application_using intern_type

  (* Reuse an existing source application when its decoded children are
     already the canonical representatives. Retain the same constructor and
     Type checks; paid callers use the original application path verbatim. *)
  fun source_application (g:graph) scope
      {original,children=(source_left,source_right),nodes=(operator,operand)} =
    case #indices g of PaidIndices _ => application g scope (operator,operand)
    | LegacyIndices _ =>
      let
        val _ = semantic_entry_charge g 128
        val left = entry g operator
        val right = entry g operand
        val (domain,range) = Type.dom_rng (#ty left)
        val _ = if intern_type g domain = #type_id right then () else
          raise ERR "application" "application operand type mismatch"
        val tid = intern_type g range
        val constructed = SmtReplayLeafProof.application
          (semantic_entry_charge g) (#term left) (#term right)
        val term = if Portable.pointer_eq (source_left,#term left) andalso
            Portable.pointer_eq (source_right,#term right) then original
          else constructed
      in intern g
        (ApplicationKey (scope_id scope,node_id operator,node_id operand))
        {scope=scope,ty=range,type_id=tid,term=term,
         view=Application (operator,operand),
         raw=sum (#raw left) (#raw right),
         inclusive=sum (#inclusive left) (#inclusive right),source=ref NONE,
         exact_raw=ref (ApplicationRaw (#exact_raw left,#exact_raw right))}
      end

  (* A deliberately fixed Boolean grammar: general constructors may contain
     arbitrarily large Types/strings and cannot use this quotation. Each
     constructor below interns at most seven fixed Boolean Type incidences
     (arity <= 2), and adds at most one node. Caller separately prepays native
     Term.mk_comb operand/type walks; these graph fees do not inspect operand
     syntax. The debit is bookkeeping, never proof or native admission. *)
  fun implication_with_graph_debit (g:graph) scope debit premises target =
    let
      (* The quotation below covers the current recent list and the small
         fixed Type grammar. This construction needs neither trimming nor
         a search beyond that list. Paid indices debit their own work. *)
      fun quoted_type (g:graph) ty =
        case #indices g of
          PaidIndices _ => intern_type g ty
        | LegacyIndices state => #1 (legacy_child_type false state ty)
      (* Red-black height <= 2 ceil(log2(n+1)); include empty leaves
         and prospective growth. Quote arithmetic preparation too. *)
      fun height count =
        let fun bits n = (debit 4;
              if n = 0 then 1 else 2 + bits (n div 2))
        in bits (IntInf.fromInt count + 8) end
      fun prepay annotations =
        (debit 32;
         case #indices g of PaidIndices _ => () (* already internally paid *)
         | LegacyIndices state =>
           let
             val nodes = height (!(#next g))
             val keys = height (Redblackmap.numItems (!(#keys state)))
             val types = height (Redblackmap.numItems (!(#types state)))
             val scopes = height (!(#next_scope g))
             (* Count the actual caller ancestry, not unrelated siblings.
                Pay each planning lookup before reading the parent. *)
             fun ancestry current =
               (debit (128 * (scopes + 1));
                case #parent (scope_frame g current) of NONE => 1
                  | SOME parent => 1 + ancestry parent)
             val path = ancestry scope
             fun children ty =
               (debit 16;ty :: (if Type.is_vartype ty then [] else
                 List.concat (List.map children (#2 (Type.dest_type ty)))))
             val needed = List.concat (List.map children annotations)
             (* Every future recent lookup/rebuild is within this prefix,
                plus <= seven newly cached fixed Types. Once the Boolean
                Types are warm, unrelated old Types are NOT rescanned. *)
             fun remove held [] = (debit 2;[])
               | remove held (ty::rest) =
                   (debit 4;if Portable.pointer_eq (held,ty) then
                      remove held rest else ty :: remove held rest)
             fun recent [] _ = (debit 2;0:IntInf.int)
               | recent _ [] = (debit 2;0)
               | recent ((ty,_)::rest) pending =
                   (debit 4;1 + recent rest (remove ty pending))
             val cached = recent (!(#recent state)) needed
             (* Covers lookups, persistent insert/rebalance, node/observer
                bookkeeping, fixed wrappers, and each recent scan/rebuild.
                Scope visibility walks at most path frames. Fixed Type keys
                compare at most two child IDs. This is a prospective upper
                bound, not a flat fee or credit for later native work. *)
           in debit (128 * (32 + nodes + keys + path * (scopes + 1) +
                7 * (types + cached + 7))) end)
      fun apply (left,right) =
        let
          (* The private left operands are ONLY the fixed implication head
             or its partial App. Pay its entry lookup before reading Type. *)
          val _ = debit (128 * (1 + height (!(#next g))))
          val (domain,range) = Type.dom_rng (type_of g left)
          val _ = prepay [domain,range]
        in application_using quoted_type g scope (left,right) end
      val _ = prepay [Term.type_of boolSyntax.implication]
      val operator =
        constant_using quoted_type g scope boolSyntax.implication
      fun build [] = (debit 2;target)
        | build (premise::rest) =
            let val _ = debit 4
                val result = build rest
                val partial = apply (operator,premise)
            in apply (partial,result) end
    in build premises end

  (* Hashes are bounded routing hints, never equality claims. Abstractions
     are opaque here; no dest_abs/body/free-variable query occurs. *)
  val physical_hint = SmtReplayImport.pointer_bucket 4 4093
  fun memo_row_peek (g : graph) scope term bucket =
    List.find (fn (saved,frame,_,_) => frame = scope_id scope andalso
          Portable.pointer_eq (saved,term))
      (Array.sub (#imports g,bucket))
  fun memo_peek g scope term =
    Option.map (fn (_,_,source,_) => source)
      (memo_row_peek g scope term (physical_hint term))
  (* The cell is the node's geometry cell on ordinary import paths.
     Non-root binder-body paths deliberately keep an empty private cell;
     they are never a root shape-transfer authority. *)
  fun memo_save (g : graph) scope (source : source) raw =
    let val bucket = physical_hint (#original source) in
      validation_change g;
      Array.update (#imports g,bucket,
        (#original source,scope_id scope,source,raw) ::
          Array.sub (#imports g,bucket))
    end
  fun source_for_raw g original node theorem =
    let
      val source = {node = node,original = original,bridge = theorem}
      val fields = entry g node
      val anchor = #source fields
      val _ = if Option.isSome (!anchor) then () else
        (validation_change g;anchor := SOME source)
    in (source,#exact_raw fields) end
  fun source_for g original node theorem =
    #1 (source_for_raw g original node theorem)
  (* The paid Type summary selects a checked proof, never an equality
     verdict or new admission limit. Small native comparisons stay native:
     they must not incur the cold full-GC cost of runtime sharing. *)
  fun atomic_equality g left right =
    if Portable.pointer_eq (left,right) then Thm.REFL left
    else if SmtReplayLeafProof.same_atom left right andalso
        (Thm.kernelid = "expknl" orelse not (Portable.pointer_eq
          (Term.type_of left, Term.type_of right))) andalso
        (if Thm.kernelid = "expknl" then
           SmtReplayLeafProof.large_type (semantic_entry_charge g)
             (Term.type_of left)
         else SmtReplayLeafProof.large_type_pair (semantic_entry_charge g)
           (Term.type_of left) (Term.type_of right)) then
      ((if Thm.kernelid = "expknl" andalso Term.is_var left andalso
           Portable.pointer_eq (Term.type_of left, Term.type_of right) then
          SmtReplayLeafProof.shared_variable left right
        else SmtReplayLeafProof.redex_equality left right)
       handle Feedback.HOL_ERR _ => raise Feedback.mk_HOL_ERR
         "Thm" "ALPHA" "Terms not alpha-convertible")
    else Thm.ALPHA left right

  fun import_atom g scope term =
    let
      val node = if Term.is_var term then
          case lookup_binding g scope term of SOME node => node
            | NONE => variable g (root_scope g) RigidSource term
        else constant g scope term
      (* Environments may denote different terms. Parser elaboration is not
         permission to invent a source bridge; the kernel still checks it. *)
    in (node,atomic_equality g term (representative g node)) end

  fun align_application original left right canonical =
    let
      val theorem = Thm.MK_COMB (left,right)
      val (rebuilt,rebuilt_right) = Term.dest_eq (Thm.concl theorem)
    in Thm.TRANS (Thm.ALPHA original rebuilt)
      (Thm.TRANS theorem (Thm.ALPHA rebuilt_right canonical)) end

  datatype import_plan = ImportPlan of
    {graph : graph,scope : scope,maximum : int,original : Term.term,
     types : Type.hol_type list}
  (* Most plans visit few uncached terms. Allocate the bucket array only
     once the small list fills, preserving the hash on larger imports. *)
  local
    datatype import_seen =
        Small of int * Term.term list
      | Buckets of Term.term list Array.array
  in
  fun new_import_seen () =
    let
      val seen = ref (Small (0,[]))
      fun mark_bucket table term index =
        let val held = Array.sub (table,index)
        in if List.exists (fn old => Portable.pointer_eq (old,term)) held
           then false
           else (Array.update (table,index,term::held);true)
        end
      fun mark term bucket =
        case !seen of
          Buckets table => mark_bucket table term bucket
        | Small (size,held) =>
            if List.exists (fn old => Portable.pointer_eq (old,term)) held
            then false
            else if size < 8 then (seen := Small (size+1,term::held);true)
            else
              let
                val table = Array.array (4093,[])
                val _ = List.app
                  (fn old => ignore (mark_bucket table old (physical_hint old)))
                  (List.rev held)
                val _ = seen := Buckets table
              in mark_bucket table term bucket end
    in mark end
  end

  (* Public applications only; abstractions remain opaque and unopened.
     Count the same exposed DAG misses as import, before any alpha bridge.
     skip_root is private to fused import: its caller has ALREADY
     performed the one mandatory root miss lookup. *)
  fun plan_imports_root skip_root g scope maximum originals =
    let
      val _ = if maximum >= 1 then () else
        raise ERR "import" "nonpositive application import budget"
      val mark_seen = new_import_seen ()
      val observations = ref 0
      val types = ref ([] : Type.hol_type list)
      fun visit term =
        let val bucket = physical_hint term in
          case memo_row_peek g scope term bucket of
            SOME _ => ()
          | NONE => missing term bucket
        end
      and missing term bucket =
        if not (mark_seen term bucket) then ()
        else
          let
            val _ = observations := !observations+1
            val _ = if !observations <= maximum then () else
              raise ERR "import"
                "application import DAG budget exhausted"
            val _ = types := Term.type_of term :: !types
          in if Term.is_comb term then
               let val (f,x) = Term.dest_comb term in visit f;visit x end
             else if Term.is_var term orelse Term.is_const term orelse
                 Term.is_abs term then () else
               raise ERR "import" "unexpected public term constructor"
          end
      fun plan original =
        let val _ = observations := 0
            val _ = types := []
            val _ = if skip_root then
              missing original (physical_hint original) else visit original
        in ImportPlan {graph = g,scope = scope,maximum = maximum,
          original = original,types = List.rev (!types)} end
    in List.map plan originals end
  fun plan_imports g scope maximum originals =
    plan_imports_root false g scope maximum originals
  fun plan_import g scope maximum original =
    List.hd (plan_imports g scope maximum [original])
  fun execute_import (ImportPlan {graph = g,scope,maximum,original,...}) =
    let
      val _ = if maximum >= 1 then () else
        raise ERR "import" "nonpositive application import budget"
      val observations = ref 0
      fun visit term = case memo_peek g scope term of
          SOME source => source
        | NONE =>
          let
            val _ = observations := !observations + 1
            val _ = if !observations <= maximum then () else
              raise ERR "import" "application import DAG budget exhausted"
            val (node,theorem) =
              if Term.is_comb term then
                let
                  val (left,right) = Term.dest_comb term
                  val l = visit left and r = visit right
                  val node = source_application g scope
                    {original=term,children=(left,right),
                     nodes=(#node l,#node r)}
                  val result = representative g node
                  val identical = case #indices g of
                      LegacyIndices _ => Portable.pointer_eq (term,result)
                    | PaidIndices _ => false
                  val theorem = if identical then Thm.REFL term else
                    align_application term (#bridge l) (#bridge r) result
                in (node,theorem) end
              else if Term.is_var term orelse Term.is_const term then
                import_atom g scope term
              else if Term.is_abs term then
                let
                  val ty = Term.type_of term
                  val node = fresh g
                    {scope = scope, ty = ty, type_id = intern_type g ty,
                     term = term, view = OpaqueRetained,
                     raw = NONE, inclusive = NONE, source = ref NONE,
                     exact_raw=ref UnknownRaw}
                in (node,Thm.REFL term) end
              else raise ERR "import" "unexpected public term constructor"
            val (source,raw) = source_for_raw g term node theorem
            val _ = memo_save g scope source raw
          in source end
    in visit original end

  fun import g scope maximum original =
    execute_import (plan_import g scope maximum original)

  fun retain_source g scope original =
    (case memo_peek g scope original of SOME source => source
     | NONE =>
       let
         val ty = Term.type_of original
         val node = fresh g
           {scope=scope,ty=ty,type_id=intern_type g ty,term=original,
            view=OpaqueRetained,raw=NONE,inclusive=NONE,source=ref NONE,
            exact_raw=ref UnknownRaw}
         val (source,raw) =
           source_for_raw g original node (Thm.REFL original)
         val _ = memo_save g scope source raw
       in source end)

  fun fold_reachable descend_binders collect g roots initial =
    let
      fun pending node rest = case view g node of
          Application (left,right) => left :: right :: rest
        | AdmittedBinder {binder,body,...} =>
            if descend_binders then binder :: body :: rest else rest
        | _ => rest
      fun loop [] _ result = result
        | loop (node::rest) visited result =
          if Redblackset.member (visited,node_id node) then
            loop rest visited result
          else loop (pending node rest)
            (Redblackset.add (visited,node_id node)) (collect (node,result))
    in loop roots (Redblackset.empty Int.compare) initial end
  fun reachable_using descend_binders g roots =
    List.rev (fold_reachable descend_binders (op ::) g roots [])
  val reachable = reachable_using true
  val block_reachable = reachable_using false
  fun dag_nodes g roots =
    fold_reachable true (fn (_,count) => count + 1) g roots 0
  fun partial_scope_live g scope =
    let val {parent,active,...} = scope_frame g scope
    in !active andalso (case parent of NONE => true
      | SOME outer => partial_scope_live g outer) end
  fun opaque_profile_data (_ : graph) (_ : scope)
      (OpaqueProfile {node,raw,inc,ann,ty,type_bytes,types,...}) =
    {node = node,raw = raw,inc = inc,ann = ann,ty = ty,
     type_bytes = type_bytes,types = types}

  (* Count availability is authenticated by actual no-op scans, not a
     caller number. Ordinary unknown metrics stay unknown. Cached first
     raw/opened provenance and free-variable summaries remain unchanged. *)
  fun partial_metric_program observe (g : graph) metric root =
    let val _ = observe ()
        val caller = node_scope g root
        fun compare pair = (observe ();Int.compare pair)
        val _ = observe ()
        val memo = ref (Redblackmap.mkDict compare)
        fun retained current =
          let val _ = observe ()
              val rows = Option.getOpt
                (Redblackmap.peek (!(#partial_profiles g),node_id current),[])
              fun choose [] answer = (observe ();answer)
                | choose ((profile as OpaqueProfile {scope,ready,...})::rest)
                    answer =
                    (observe ();
                     if not (ready ()) orelse
                        not (scope_visible g caller scope) then
                      choose rest answer
                    else let val _ = observe ()
                        val data = opaque_profile_data g caller profile
                        val _ = observe ()
                        val value = case metric of RawNodes => #raw data
                          | BinderInclusiveNodes => #inc data
                    in choose rest (case answer of NONE => SOME value
                      | SOME _ => answer)
                    end)
          in choose rows NONE end
        fun visit current =
          let val _ = observe ()
              val fields = entry g current val key = node_id current
              val _ = observe ()
          in case Redblackmap.peek (!memo,key) of SOME value => value
            | NONE =>
              let val _ = observe ()
                  val saved = case metric of RawNodes => #raw fields
                    | BinderInclusiveNodes => #inclusive fields
                  val value = case saved of SOME _ => saved
                    | NONE => (case #view fields of
                        OpaqueRetained => retained current
                      | Application (left,right) =>
                          sum (visit left) (visit right)
                      | _ => NONE)
                  val _ = observe ()
                  val _ = memo := Redblackmap.insert (!memo,key,value)
              in value end
          end
    in visit root end

  fun unfolded_nodes_program observe g metric limit node =
    let
      val _ = observe ()
      val _ = if limit >= 0 andalso limit < cap then () else
        raise ERR "unfolded_nodes" "invalid size limit"
      val _ = observe ()
      val fields = entry g node
      val cached = case metric of RawNodes => #raw fields
                                | BinderInclusiveNodes => #inclusive fields
      val _ = observe ()
      val size = case cached of SOME _ => cached
        | NONE => partial_metric_program observe g metric node
    in Option.map (fn n => (observe ();Int.min (limit+1,n))) size end
  fun unfolded_nodes g metric limit node =
    unfolded_nodes_program (fn () => ()) g metric limit node
  (* Metadata only. The observer pays actual traversal and registry work;
     no native syntax is opened and no metric/profile is created. *)
  fun unfolded_nodes_observed observe g metric limit node =
    unfolded_nodes_program observe g metric limit node
  exception UnknownFreeVariables
  datatype dependency_event = DependencyVisit | DependencyCompare
    | DependencyExcluded of int list | DependencyVisited of int list
    | DependencyVariable of int
  (* Keep event construction and instrumented comparators off the ordinary
     path. Only the explicitly observed entry points install those actions. *)
  fun free_variable_nodes_using
      {compare,visit,excluded_items,visited_key,variable} g root =
    let
      val initial = (Redblackset.empty compare,[])
      fun loop [] _ variables =
            SOME (List.map #2 (Redblackmap.listItems variables))
        | loop ((node,context as (excluded,exclusions))::rest) visited
            variables =
          let
            val _ = visit ()
            val fields = entry g node
            val _ = excluded_items exclusions
            val key = (node_id node,exclusions)
          in if Redblackset.member (visited,key) then
              loop rest visited variables
            else
              let
                val visited = Redblackset.add (visited,key)
                val _ = visited_key exclusions
                fun next pending vars = loop pending visited vars
              in case #view fields of
                  OpaqueRetained => raise UnknownFreeVariables
                | Variable _ =>
                    next rest
                      (if Redblackset.member (excluded,node_id node) then
                         variables else
                           (variable (node_id node);
                            Redblackmap.insert
                              (variables,node_id node,node)))
                | Application (left,right) =>
                    next ((left,context)::(right,context)::rest) variables
                | AdmittedBinder {binder,body,...} =>
                    let val bound = Redblackset.add (excluded,node_id binder)
                        (* All descendants in this binder context can share
                           the same ordered IDs in their visited keys. *)
                        val context = (bound,Redblackset.listItems bound)
                    in next ((body,context)::rest) variables end
                | Constant _ => next rest variables
              end
          end
    in loop [(root,initial)]
      (Redblackset.empty
        (pair_compare compare (list_compare compare)))
      (Redblackmap.mkDict compare)
    end handle UnknownFreeVariables => NONE
  val free_variable_nodes = free_variable_nodes_using
    {compare = Int.compare,visit = fn () => (),excluded_items = fn _ => (),
     visited_key = fn _ => (),variable = fn _ => ()}
  fun free_variable_nodes_observed observe = free_variable_nodes_using
    {compare = fn pair => (observe DependencyCompare; Int.compare pair),
     visit = fn () => observe DependencyVisit,
     excluded_items = fn ids => observe (DependencyExcluded ids),
     visited_key = fn ids => observe (DependencyVisited ids),
     variable = fn id => observe (DependencyVariable id)}
  fun free_variables_using {query,read_type,compare_name,compare_type} g root =
    case query g root of NONE => Unknown
    | SOME nodes =>
      let
        fun collect (node,variables) =
          let val term = representative g node
              val ty = read_type g node
          in Redblackmap.insert (variables,
            (#1 (Term.dest_var term),ty),term) end
      in Known (List.map #2 (Redblackmap.listItems
        (List.foldl collect (Redblackmap.mkDict
          (pair_compare compare_name compare_type)) nodes))) end
  val free_variables = free_variables_using
    {query = free_variable_nodes,read_type = type_id,
     compare_name = String.compare,compare_type = Int.compare}

  fun placeholder (g : graph) node =
    let val fields = entry g node
    in
      case R.peek_int (!(#placeholders g),node_id node) of
        SOME term => term
      | NONE =>
        let
          fun choose () =
            let
              val id = !(#next_name g)
              val _ = #next_name g := id + 1
              val name = "__smt_replay_" ^ Int.toString id
            in if semantic_member_name g name then choose ()
               else name end
          val name = choose ()
          val term = Term.mk_var (name,#ty fields)
          val _ = validation_change g
          val _ = #reserved g := R.add_string (!(#reserved g),name)
          val _ = validation_change g
          val _ = #placeholders g := R.put_int
            (!(#placeholders g),node_id node,term)
        in term end
    end

  fun reserve_schema_holes (g : graph) pairs =
    let
      fun reserve (term,node) =
        case R.peek_int (!(#placeholders g),node_id node) of
            SOME owned =>
              if Portable.pointer_eq (term,owned) then ()
              else reserve_names g [term]
          | NONE => reserve_names g [term]
    in List.app reserve pairs end

  fun abstraction g scope maximum (binder,body) =
    let
      val binder_fields = entry g binder
      val body_fields = entry g body
      val raw = Option.map (plus 1) (#raw body_fields)
      val inclusive = sum (#inclusive binder_fields) (#inclusive body_fields)
      val _ = case raw of SOME size =>
          if size <= maximum then () else
            raise ERR "abstraction" "bounded binder budget exhausted"
        | NONE => raise ERR "abstraction" "opaque binder body is unadmitted"
      val binder_name = #1 (Term.dest_var (#term binder_fields))
      val _ = case free_variable_nodes g body of NONE =>
          raise ERR "abstraction" "unknown free-variable binder body"
        | SOME variables => List.app (fn node =>
            if node <> binder andalso
               type_id g node = #type_id binder_fields andalso
               #1 (Term.dest_var (representative g node)) = binder_name then
              raise ERR "abstraction"
                "binder captures a different graph variable"
            else ()) variables
      val term = Term.mk_abs (#term binder_fields,#term body_fields)
      val ty = Type.mk_type ("fun",[#ty binder_fields,#ty body_fields])
      (* [ty] is a new object, which the recent-Type cache cannot hit; its
         argument IDs are known. *)
      val type_id = case #indices g of
          LegacyIndices state =>
            (case Redblackmap.peek (!(#types state),
                TypeOperator (#Tyop (Type.dest_thy_typeid ty),
                  [#type_id binder_fields,#type_id body_fields])) of
               SOME id => id
             | NONE => intern_type g ty)
        | PaidIndices _ => intern_type g ty
    in fresh g
      {scope = scope, ty = ty, type_id = type_id, term = term,
       view = AdmittedBinder {binder = binder,body = body,
                             frame = #scope binder_fields},
       raw = raw, inclusive = inclusive, source = ref NONE,
       exact_raw = ref UnknownRaw}
    end

  (* An old abstraction has no body-frame argument; never infer that frame
     from an ancestor constant/body node. This additive constructor records
     the explicit actual lexical frame at this NEW construction only. *)
  fun recorded_abstraction (g : graph) scope maximum
      {binder,body,body_frame} =
    let
      val binder_frame = node_scope g binder
      val node = abstraction g scope maximum (binder,body)
      val creation : binder_closure_creation =
        {node = node,declaring_scope = scope,
         binder = binder,binder_term = representative g binder,
         binder_frame = binder_frame,body = body,body_frame = body_frame}
      val record = ClosureRecord {node = node,node_frame = scope,
        creation = creation,backing = NONE}
      val next = Redblackmap.insert (!(#binder_closures g),node_id node,record)
      val _ = validation_change g
      val _ = #binder_closures g := next
    in node end

  (* Copy ONLY an already recorded creation; no lookup by Term/raw spelling.
     New node scope and original creation/backing scopes remain distinct. *)
  fun carry_binder_closure (g : graph) scope original target =
    if original = target then () else
    case Redblackmap.peek (!(#binder_closures g),node_id original) of
        NONE => ()
      | SOME (record as ClosureRecord {creation,...}) =>
          let val copied = ClosureRecord {node = target,node_frame = scope,
                creation = creation,backing = SOME record}
              val next = Redblackmap.insert
                (!(#binder_closures g),node_id target,copied)
          in validation_change g;#binder_closures g := next end

  fun rehome g scope original =
    let
      val memo = ref (Redblackmap.mkDict Int.compare)
      fun visit node = case Redblackmap.peek (!memo,node_id node) of
          SOME source => source
        | NONE =>
            let
              val fields = entry g node
              val term = #term fields
              val (result,bridge) =
                if scope_visible g scope (#scope fields) then
                  (node,Thm.REFL term)
                else case #view fields of
                    Application (operator,operand) =>
                      let val left = visit operator val right = visit operand
                          val result = application g scope
                            (#node left,#node right)
                      in (result,align_application term (#bridge left)
                        (#bridge right) (representative g result)) end
                  | AdmittedBinder _ =>
                      let
                        val result = fresh g
                          {scope = scope,ty = #ty fields,
                           type_id = #type_id fields,term = term,
                           view = #view fields,raw = #raw fields,
                           inclusive = #inclusive fields,source = ref NONE,
                           exact_raw=ref UnknownRaw}
                      in (result,Thm.REFL term) end
                  | _ => raise ERR "rehome"
                      "retained node cannot escape its declaring frame"
              val source = source_for g term result bridge
              val _ = carry_binder_closure g scope node result
              val _ = memo := Redblackmap.insert (!memo,node_id node,source)
            in source end
    in visit original end

  (* A nested abstraction lies inside one whose size was bounded, so it is
     not walked again: its raw size is its built node's. *)
  fun admit_binder_within (g : graph) scope maximum nested original =
    let
      val _ = if Term.is_abs original then () else
        raise ERR "admit_binder" "not an abstraction"
      val walked = if nested then NONE else
        case SmtReplayImport.bounded_raw_size maximum original of
          SOME count => SOME (IntInf.fromInt count)
        | NONE => raise ERR "admit_binder" "bounded binder budget exhausted"
      val epoch = Type.type_epoch () val symbols = Term.term_epoch ()
      val table = Option.getOpt
        (Redblackmap.peek (!(#binders g),scope_id scope),
         Redblackmap.mkDict Term.compare)
    in case Redblackmap.peek (table,original) of
        SOME (admission : admitted_binder_origin) =>
          let val node = #node admission
          in (source_for g original node
            (Thm.ALPHA original (representative g node)),admission) end
      | NONE =>
        let
          val (binder_term,body_term) = Term.dest_abs original
          val frame = new_scope g scope []
          val binder = variable g frame Bound binder_term
          val body_frame = new_scope g frame [(binder_term,binder)]
          fun bounded term = case memo_peek g body_frame term of
              SOME source =>
                (case view g (#node source) of OpaqueRetained => compute term
                 | _ => source)
            | NONE => compute term
          and compute term =
            let val source =
              if Term.is_abs term then
                #1 (admit_binder_within g body_frame maximum true term)
              else if Term.is_comb term then
              let
                val (left,right) = Term.dest_comb term
                val l = bounded left and r = bounded right
                val node = application g body_frame (#node l,#node r)
              in source_for g term node
                (align_application term (#bridge l) (#bridge r)
                  (representative g node)) end
              else import g body_frame maximum term
              val _ = memo_save g body_frame source (ref UnknownRaw)
            in source end
          val body = bounded body_term
          val node = recorded_abstraction g scope maximum
            {binder = binder,body = #node body,body_frame = body_frame}
          val theorem = Thm.TRANS
            (Thm.ALPHA original
              (Term.mk_abs (binder_term,#original body)))
            (Thm.TRANS (Thm.ABS binder_term (#bridge body))
              (Thm.ALPHA
                (Term.mk_abs (binder_term,representative g (#node body)))
                (representative g node)))
          val source = source_for g original node theorem
          val raw = case walked of
              SOME raw => raw
            | NONE => (case #raw (entry g node) of
                SOME count => IntInf.fromInt count
              | NONE => raise ERR "admit_binder" "unknown nested binder size")
          (* All these are the actual held values used above. Publish only
             AFTER the whole source bridge passes its endpoint checks. *)
          val admission : admitted_binder_origin =
            {scope = scope,
             binder_term = binder_term,binder = binder,frame = frame,
             body_frame = body_frame,body = body,node = node,
             raw = raw,epoch = epoch,symbols = symbols}
          (* Stage the immutable dictionary before publishing the reference.
             Missing/partial metadata always fails closed in new getters. *)
          val next_binders = Redblackmap.insert (!(#binders g),scope_id scope,
            Redblackmap.insert (table,original,admission))
          val _ = validation_change g
          val _ = #binders g := next_binders
          val _ = validation_change g
        in (source,admission) end
    end

  (* Existing public proof/admission behavior is retained. *)
  fun admit_binder_record g scope maximum original =
    admit_binder_within g scope maximum false original

  fun admit_binder g scope maximum original =
    #1 (admit_binder_record g scope maximum original)

  fun exact_raw_sum (SOME (left:IntInf.int)) (SOME right) =
        SOME (1+left+right)
    | exact_raw_sum _ _ = NONE

  (* The private table records the actual construction, not a caller's
     assertion that a closed semantic equality is an alpha syntax view.
     Each application retains the two ORIGINAL child IDs. Binder discovery
     uses the old bounded admit_binder callback envelope, separately from
     the later normalization planner's cached-metric admission. *)
  fun record_opened_view (g : graph) scope maximum original =
    let
      val _ = if maximum > 0 then () else
        raise ERR "record_opened_view" "nonpositive discovery budget"
      val remaining = ref maximum
      fun key node = (scope_id scope,node_id node)
      fun visit node =
        (case Redblackmap.peek (!(#opened_views g),key node) of
           SOME record => record
         | NONE =>
           let
             val _ = if !remaining > 0 then remaining := !remaining-1
               else raise ERR "record_opened_view"
                 "opened recipe discovery budget exhausted"
             (* Capture the OLD node's cell at the existing representative
                read. Do not look up the newly opened representative. *)
             val fields = entry g node
             val term = #term fields
             val (source,recipe,raw) = case view g node of
                 OpaqueRetained =>
                   let val (source,admission) =
                     admit_binder_record g scope maximum term
                   in (source,OpenedBinder admission,
                       SOME (#raw admission)) end
               | Application (operator,operand) =>
                   let val left = visit operator val right = visit operand
                       val l = #source left val r = #source right
                       val rich = application g scope (#node l,#node r)
                       val bridge = align_application term (#bridge l)
                         (#bridge r) (representative g rich)
                       val raw = exact_raw_sum (#raw left) (#raw right)
                   in (source_for g term rich bridge,
                       OpenedApplication (operator,operand),raw) end
               | Variable _ =>
                   (source_for g term node (Thm.REFL term),OpenedAtom,SOME 1)
               | Constant _ =>
                   (source_for g term node (Thm.REFL term),OpenedAtom,SOME 1)
               | _ => (source_for g term node (Thm.REFL term),OpenedAtom,
                       known_raw (#exact_raw fields))
             (* Do not erase an App's child links when an older opened
                recipe is incomplete; its raw option remains unchanged. *)
             val raw = case raw of NONE => known_raw (#exact_raw fields)
               | _ => raw
             val record = {source = source,recipe = recipe,raw = raw}
             val _ = validation_change g
             val _ = #opened_views g := Redblackmap.insert
               (!(#opened_views g),key node,record)
             val _ = case raw of SOME count =>
                 #exact_raw fields := KnownRaw count | NONE => ()
           in record end)
    in #source (visit original) end

  (* Recover only the actual private import and opened-view records.
     This getter creates no view and never changes the first source anchor. *)
  (* Old discovery table only: identity/partial rows cannot acquire this
     receipt by matching a semantic node or presenting another theorem. *)
  fun cached_opened_view (g : graph) scope original =
    case Redblackmap.peek (!(#opened_views g),
        (scope_id scope,node_id original)) of SOME record => #source record
      | NONE => raise ERR "cached_opened_view" "missing discovered record"

  fun imported_opened_source (g : graph) scope original (_ : node) =
    let
      val imported = case memo_peek g scope original of SOME source => source
        | NONE => raise ERR "imported_opened_source" "missing exact import"
      val opened = case Redblackmap.peek (!(#opened_views g),
          (scope_id scope,node_id (#node imported))) of
          SOME record => #source record
        | NONE => raise ERR "imported_opened_source" "missing opened import"
    in (imported,opened) end

  (* These paths inspect stored entries/frames only, never a Term/theorem.
     The original caller scope is carried through structural descendants. *)
  fun indexed_closure (g : graph) node =
    case Redblackmap.peek (!(#binder_closures g),node_id node) of
      SOME record => record
    | NONE => raise ERR "binder_closure" "actual body frame not recorded"

  fun closure_child_target child = case child of
      ClosureRoot {caller,node,...} => (caller,node)
    | ClosureBodyChild {record = ClosureRecord {creation,...},...} =>
        (#body_frame creation,#body creation)

  fun closure_root g caller node =
    ClosureRoot {caller = caller,node = node}

  fun closure_child_node (_ : graph) (_ : scope) child =
    #2 (closure_child_target child)

  fun closure_child_binder g (_ : scope) child =
    BinderClosure {child = child,
      record = indexed_closure g (#2 (closure_child_target child))}

  fun binder_closure g caller node =
    closure_child_binder g caller (closure_root g caller node)

  fun recorded_binder_closure (g : graph) caller node =
    case Redblackmap.peek (!(#binder_closures g),node_id node) of
      NONE => NONE
    | SOME record =>
        SOME (BinderClosure {child = closure_root g caller node,
          record = record})

  fun binder_closure_data (_ : graph) (_ : scope)
      (BinderClosure {record = ClosureRecord
        {node,node_frame,creation,backing,...},...}) =
    let val {node = first,declaring_scope,binder,binder_term,binder_frame,
             body,body_frame,...} = creation
    in {node = node,node_frame = node_frame,creation_node = first,
        declaring_scope = declaring_scope,binder = binder,
        binder_term = binder_term,binder_frame = binder_frame,body = body,
        body_frame = body_frame,rehomed = Option.isSome backing} end

  fun binder_closure_body (_ : graph) (_ : scope)
      (BinderClosure {child,record}) =
    ClosureBodyChild {parent = child,record = record}

  (* Source discovery only: no Work entitlement is conferred by step.
     The caller's hook must debit its SAME invocation before each primitive.
     Private map/frame and primitive kernel/type costs remain unquoted. *)
  (* Shared actual annotation traversal. The existing discovery callers
     retain their precise count_body/debit protocol. A separately bounded
     native producer may inspect the ordinary abstraction body instead. *)
  fun native_annotation_profile {size,bucket} debit body original =
    let
      fun invoke action = (debit ();action ())
      val memo = Array.array (size,[])
      val types = ref ([] : Type.hol_type list)
      fun add (a : IntInf.int) (b : IntInf.int) = a+b
      fun text_bytes text : IntInf.int =
        let val size = String.size text
            fun walk index = if index = size then () else
              (debit ();ignore (String.sub (text,index));
               walk (index+1))
            val _ = walk 0
        in IntInf.fromInt size end
      fun weight ty : IntInf.int * IntInf.int =
        let val _ = debit ()
        in if invoke (fn () => Type.is_vartype ty) then
            (1,text_bytes (invoke
              (fn () => Type.dest_vartype ty)))
          else
            let val {Thy,Tyop,Args} = invoke
                  (fn () => Type.dest_thy_typeid ty)
                val name = invoke (fn () => KernelSig.name_of Tyop)
                val own = add (text_bytes Thy) (text_bytes name)
            in List.foldl (fn (child,(nodes,bytes)) =>
                 let val (n,b) = weight child
                 in (add nodes n,add bytes b) end) (1,own) Args end
        end
      fun annotation ty =
        let val counts = weight ty val _ = debit ()
            val _ = types := ty :: !types
        in counts end
      fun lookup term [] = NONE
        | lookup term ((held,value)::rest) =
            (debit ();if Portable.pointer_eq (term,held) then
              SOME value else lookup term rest)
      fun visit term =
        let val bucket = invoke (fn () => bucket term)
            val _ = debit ()
        in case lookup term (Array.sub (memo,bucket)) of
            SOME value => value
          | NONE =>
            let val ty = invoke (fn () => Term.type_of term)
                val (own,own_bytes) = annotation ty
                val value = if invoke (fn () => Term.is_comb term)
                  then
                    let val (f,x) = invoke
                          (fn () => Term.dest_comb term)
                        val a = visit f val b = visit x
                    in {raw = plus 1 (plus (#raw a) (#raw b)),
                        inc = plus 1 (plus (#inc a) (#inc b)),
                        ann = add own (add (#ann a) (#ann b)),
                        type_bytes = add own_bytes
                          (add (#type_bytes a) (#type_bytes b)),
                        ty = own} end
                  else if invoke
                      (fn () => Term.is_abs term) then
                    let val domain = invoke
                          (fn () => #1 (Type.dom_rng ty))
                        val (binder,binder_bytes) = annotation domain
                        val body = visit (invoke
                          (fn () => body term))
                    in {raw = plus 1 (#raw body),
                        inc = plus 2 (#inc body),
                        ann = add own (add binder (#ann body)),
                        type_bytes = add own_bytes
                          (add binder_bytes (#type_bytes body)),ty = own}
                    end
                  else {raw = 1,inc = 1,ann = own,
                        type_bytes = own_bytes,ty = own}
                val _ = debit ()
                val _ = Array.update (memo,bucket,
                  (term,value) :: Array.sub (memo,bucket))
            in value end
        end
      val original = invoke original
      val value = visit original
    in (original,value,!types) end

  (* A bounded native theorem operand may need metrics without opening or
     changing any graph syntax. The actual annotation scanner above measures
     it; this entry accepts no caller counts, bridge or proof permission. *)
  fun profile_bounded_native_observed (g:graph) caller
      {node,bound,maximum,observe} =
    let
      val _ = if maximum > 0 andalso maximum < cap then () else
        raise ERR "bounded_native_profile" "invalid native profile bound"
      val declared = node_scope g node
      val original = representative g node
      val admitted = SmtReplayImport.raw_bound_data bound original
      val _ = if #raw_upper admitted <= IntInf.fromInt maximum andalso
          #inc_upper admitted <= IntInf.fromInt maximum then () else
        raise ERR "bounded_native_profile"
          "authentic native bound exceeds caller maximum"
      val epoch = Type.type_epoch () and symbols = Term.term_epoch ()
      val debit = observe
      fun ready () = partial_scope_live g caller andalso
        partial_scope_live g declared andalso Type.type_epoch ()=epoch
        andalso Term.term_epoch ()=symbols
      val size = Int.max (1,Int.min
        (4093,IntInf.toInt (#raw_upper admitted)))
      (* Actual local table initialization, separate from each observed
         pointer collision and native/type annotation operation below. *)
      fun setup 0 = debit ()
        | setup count = (debit ();debit ();setup (count-1))
      val _ = setup size
      fun bucket term =
        let val value = physical_hint term val _ = debit ()
        in value mod size end
      val (_,value,types) = native_annotation_profile
        {size=size,bucket=bucket} debit
        (fn term => #2 (Term.dest_abs term)) (fn () => original)
      val _ = debit ()
      val _ = if #raw value <= maximum andalso #inc value <= maximum then ()
        else raise ERR "bounded_native_profile"
          "actual native profile exceeds caller bound"
      val _ = debit ()
      val profile = OpaqueProfile
        {scope=caller,node=node,
         raw= #raw value,inc= #inc value,ann= #ann value,ty= #ty value,
         type_bytes= #type_bytes value,types=types,ready=ready}
      (* These are the existing registry's public map operations, not a
         claimed private comparator/rotation envelope. No Work callback is
         retained in its comparator or in the profile. *)
      val _ = debit ()
      val registry = !(#partial_profiles g)
      val _ = debit ()
      val rows = Option.getOpt (Redblackmap.peek (registry,node_id node),[])
      val _ = debit ()
      val updated = profile::rows
      val _ = debit ()
      val next = Redblackmap.insert (registry,node_id node,updated)
      val _ = debit ()
      val _ = validation_change g
      val _ = debit ()
      val _ = #partial_profiles g := next
    in profile end

  fun equality (g : graph) (left,right) =
    let
      val l = entry g left and r = entry g right
      val key = (node_id left,node_id right)
      val _ = if #type_id l = #type_id r then () else
        raise ERR "equality" "node types differ"
    in case Redblackmap.peek (!(#equalities g),key) of
        SOME theorem => theorem
      | NONE =>
        let
          val theorem = if left = right then Thm.REFL (#term l) else
            case (#view l,#view r) of
              (Application (lf,lx), Application (rf,rx)) =>
                align_application (#term l) (equality g (lf,rf))
                  (equality g (lx,rx)) (#term r)
            | (Variable (lk,lv),Variable (rk,rv)) =>
                if lk = rk andalso #scope l = #scope r then
                  atomic_equality g lv rv else
                  raise ERR "equality" "variable ownership differs"
            | (Constant lc,Constant rc) =>
                if KernelSig.id_compare (lc,rc) = EQUAL then
                  atomic_equality g (#term l) (#term r) else
                  raise ERR "equality" "constant declarations differ"
            | (AdmittedBinder _,AdmittedBinder _) =>
                Thm.ALPHA (#term l) (#term r)
            | (OpaqueRetained,OpaqueRetained) =>
                if Portable.pointer_eq (#term l,#term r) then
                  Thm.REFL (#term l) else
                  raise ERR "equality" "independent opaque binders unadmitted"
            | _ => raise ERR "equality" "constructors differ"
          val _ = #equalities g := Redblackmap.insert
            (!(#equalities g),key,theorem)
        in theorem end
    end
  (* Source-only additive fragment. Fixed R tables are a prerequisite.
     The local ceiling is borrowed from SAME W by the future P owner;
     this opaque metadata plan itself does not issue a Work/Root grant. *)
  datatype placeholder_row = CachedName of node * Term.term
    | NewName of node * string * Type.hol_type
  datatype placeholder_plan = PlaceholderPlan of
    {placeholders : Term.term R.int_map,next_reserved : R.string_set,
     next_name : int,rows : placeholder_row list,
     names : (node * string) list,
     bindings : (node * string * Type.hol_type) list,
     batch : Term.term R.int_batch,work : IntInf.int}
  (* Private source-event accounts. Arithmetic/meter and primitive internals
     are explicit exclusions, as in the selected fixed-table prerequisite. *)
  datatype placeholder_account = MeterAccount of R.scope_meter
  fun placeholder_charged (MeterAccount meter) =
        R.scope_meter_charged_policy meter
  (* One indivisible debit. A refusal keeps every earlier debit. *)
  fun placeholder_spend account amount =
    case account of
      MeterAccount meter =>
        R.scope_meter_charge meter amount handle R.Limit =>
          raise ERR "plan_placeholders" "original remaining Work exhausted"
  (* A scope meter prices and pays an R plan inside its own planner. *)
  fun placeholder_plan account meter =
    case account of
      MeterAccount m => meter m
  fun placeholder_lookup_int account (table,key) = placeholder_plan account
    (fn m => R.scope_plan_lookup_int m (table,key))
  fun placeholder_lookup_string account (set,name) = placeholder_plan account
    (fn m => R.scope_plan_lookup_string m (set,name))
  fun placeholder_insert_string account (set,name) = placeholder_plan account
    (fn m => R.scope_plan_insert_string m (set,name))
  fun placeholder_insert_int_batch account (table,keys) =
    placeholder_plan account
      (fn m => R.scope_plan_insert_int_batch m (table,keys))
  fun placeholder_plan_bindings (PlaceholderPlan {bindings,...}) = bindings

  (* The ONE placeholder planning walk. The entries below differ only in
     the account that pays for it: a local int or policy ceiling, or the
     caller's own scope meter. Initial is the account's charge before the
     two initial conversion/ref events its entry admitted. *)
  fun plan_placeholders_walk (g : graph) account initial nodes =
    let
      val spend = placeholder_spend account
      fun tick () = spend 1
      val _ = tick ()
      val original_nodes = !(#nodes g)
      val _ = tick ()
      val original_reserved = !(#reserved g)
      val _ = tick ()
      val original_placeholders = !(#placeholders g)
      val _ = tick ()
      val first_name = !(#next_name g)
      fun int_value table key =
        let val _ = tick ()
            val plan = placeholder_lookup_int account (table,key)
            val _ = tick ()
        in R.int_lookup_value (table,plan) end
      val _ = tick () val staged_reserved = ref original_reserved
      val _ = tick () val next_name = ref first_name
      val _ = tick () val rows = ref ([] : placeholder_row list)
      val _ = tick () val names = ref ([] : (node * string) list)
      val _ = tick ()
      val bindings = ref ([] : (node * string * Type.hol_type) list)
      val _ = tick () val keys = ref ([] : int list)
      (* Decimal formatting has a fixed machine-int input. Borrowed source
         events reserve each digit/cons plus concatenation bytes BEFORE the
         primitive formatter/concatenator; internal primitive costs remain
         outside this event model. No arbitrary name-length cutoff exists. *)
      fun candidate id =
        let
          fun digits n = (tick ();if n < 10 then 1 else 1+digits (n div 10))
          val n = digits id
          val _ = spend (IntInf.fromInt n)
          val decimal = Int.toString id
          val _ = spend (IntInf.fromInt (String.size "__smt_replay_"))
          val _ = spend (IntInf.fromInt n)
        in "__smt_replay_" ^ decimal end
      fun choose () =
        let val _ = tick () val id = !next_name
            val name = candidate id
            val _ = tick () val _ = tick () val _ = next_name := id+1
            val _ = tick () val staged = !staged_reserved
            val _ = tick ()
            val plan = placeholder_lookup_string account (staged,name)
            val _ = tick ()
        in if R.string_lookup_value (staged,plan) then choose ()
           else name end
      fun one (node as Node {id,...}) =
        let
          val _ = tick ()
          val fields = case int_value original_nodes id of SOME v => v
            | NONE => raise ERR "plan_placeholders" "unknown node"
        in case int_value original_placeholders id of
            SOME term =>
              let val _ = tick () val name = #1 (Term.dest_var term)
                  val _ = tick () val _ = tick ()
                  val _ = tick () val _ = tick ()
                  val _ = rows := CachedName (node,term) :: !rows
                  val _ = tick () val _ = tick () val _ = tick ()
                  val _ = names := (node,name) :: !names
                  (* Type read, tuple, cons, write before allocation. *)
                  val _ = spend 4
                  val _ = bindings := (node,name,#ty fields) :: !bindings
              in () end
          | NONE =>
              let
                val name = choose ()
                val _ = tick () val staged = !staged_reserved
                val _ = tick ()
                val insertion = placeholder_insert_string account
                  (staged,name)
                val _ = tick ()
                val next = R.finish_string (staged,insertion)
                val _ = tick () val _ = staged_reserved := next
                val _ = tick () val _ = tick ()
                val _ = tick () val _ = tick ()
                val _ = rows := NewName (node,name,#ty fields) :: !rows
                val _ = tick () val _ = tick () val _ = tick ()
                val _ = names := (node,name) :: !names
                val _ = spend 4
                val _ = bindings := (node,name,#ty fields) :: !bindings
                val _ = tick () val _ = tick () val _ = keys := id :: !keys
              in () end
        end
      fun walk pending =
        (tick ();case pending of [] => () | node::rest =>
          (one node;tick ();walk rest))
      val _ = walk nodes
      (* Actual private row grammar, including cached skip and empty tail.
         One event precedes each planning inspection; separate events retain
         the future branch, variable constructor and output-list cons. *)
      fun reserve_payloads pending =
        (tick ();tick ();case pending of [] => spend 4
         | CachedName _::rest =>
             (spend 5;reserve_payloads rest)
         | NewName _::rest =>
             (spend 8;reserve_payloads rest))
      val _ = reserve_payloads (!rows)
      (* Exact output reversal: tail visit, cons and branch for each row. *)
      fun reserve_reverse [] = tick ()
        | reserve_reverse (_::rest) = (spend 4;reserve_reverse rest)
      val _ = reserve_reverse (!rows)
      val batch = placeholder_insert_int_batch account
        (original_placeholders,!keys)
      (* Three graph writes, minted wrapper/write; final immutable plan
         record and wrapper. No future source search. *)
      val _ = tick () val _ = tick () val _ = tick () val _ = tick ()
      val _ = tick () val _ = tick () val _ = tick ()
    in PlaceholderPlan
      {placeholders = original_placeholders,
       next_reserved = !staged_reserved,next_name = !next_name,
       rows = !rows,names = !names,bindings = !bindings,batch = batch,
       work = placeholder_charged account-initial} end

  fun mint_placeholder_terms (g : graph) (PlaceholderPlan
      {placeholders,next_reserved,next_name,rows,batch,...}) =
      let
        fun payloads [] = ([],[])
          | payloads (CachedName (node,term)::rest) =
              let val (pairs,values) = payloads rest
              in ((node,term)::pairs,values) end
          | payloads (NewName (node,name,ty)::rest) =
              let val term = Term.mk_var (name,ty)
                  val (pairs,values) = payloads rest
              in ((node,term)::pairs,term::values) end
        val (pairs,values) = payloads rows
        val table = R.finish_int_batch (placeholders,batch,values)
        fun reverse [] result = result
          | reverse (pair::rest) result = reverse rest (pair::result)
        val ordered = reverse pairs []
        (* No callback/search/Term remains after protected preparation.
           SAME Context exclusive writer remains an explicit prerequisite. *)
        val _ = validation_change g
        val _ = #placeholders g := table
        val _ = validation_change g
        val _ = #reserved g := next_reserved
        val _ = #next_name g := next_name
      in ordered end

  (* Additive import policy. Old int APIs above remain literal.
     Representable finite requests use the original exact import programs.
     Uncapped and large finite requests retain exact IntInf miss counts. *)
  datatype policy_import_plan =
      FinitePolicyImportPlan of import_plan
    | ExactPolicyImportPlan of
        {graph : graph,scope : scope,
         maximum : SmtReplayResourcePolicy.limit,original : Term.term,
         types : Type.hol_type list}
  val policy_import_int_limit = SmtReplayResourcePolicy.to_int_limit
  fun plan_exact_policy_imports_root skip_root g scope maximum originals =
    let
      val _ = if SmtReplayResourcePolicy.positive maximum then () else
        raise ERR "import" "nonpositive application import budget"
      val mark_seen = new_import_seen ()
      val observations = ref (0 : IntInf.int)
      val types = ref ([] : Type.hol_type list)
      fun visit term =
        let val bucket = physical_hint term in
          case memo_row_peek g scope term bucket of
            SOME _ => ()
          | NONE => missing term bucket
        end
      and missing term bucket =
        if not (mark_seen term bucket) then ()
        else
          let
            val _ = observations := !observations+1
            val _ = if SmtReplayResourcePolicy.allows maximum
                (!observations) then () else
              raise ERR "import"
                "application import DAG budget exhausted"
            val _ = types := Term.type_of term :: !types
          in if Term.is_comb term then
               let val (f,x) = Term.dest_comb term in visit f;visit x end
             else if Term.is_var term orelse Term.is_const term orelse
                 Term.is_abs term then () else
               raise ERR "import" "unexpected public term constructor"
          end
      fun plan original =
        let val _ = observations := 0
            val _ = types := []
            val _ = if skip_root then
              missing original (physical_hint original) else visit original
        in ExactPolicyImportPlan {graph = g,scope = scope,maximum = maximum,
          original = original,types = List.rev (!types)} end
    in List.map plan originals end
  fun plan_exact_policy_imports g scope maximum originals =
    plan_exact_policy_imports_root false g scope maximum originals
  fun plan_imports_with_policy g scope maximum originals =
    case policy_import_int_limit maximum of
        SOME finite => List.map FinitePolicyImportPlan
          (plan_imports g scope finite originals)
      | NONE => plan_exact_policy_imports g scope maximum originals
  fun plan_import_with_policy g scope maximum original =
    List.hd (plan_imports_with_policy g scope maximum [original])
  fun execute_import_with_policy (FinitePolicyImportPlan plan) =
        execute_import plan
    | execute_import_with_policy
        (ExactPolicyImportPlan {graph = g,scope,maximum,original,...}) =
    let
      val _ = if SmtReplayResourcePolicy.positive maximum then () else
        raise ERR "import" "nonpositive application import budget"
      val observations = ref (0 : IntInf.int)
      fun visit term = case memo_peek g scope term of
          SOME source => source
        | NONE =>
          let
            val _ = observations := !observations + 1
            val _ = if SmtReplayResourcePolicy.allows maximum
                (!observations) then () else
              raise ERR "import" "application import DAG budget exhausted"
            val (node,theorem) =
              if Term.is_comb term then
                let
                  val (left,right) = Term.dest_comb term
                  val l = visit left and r = visit right
                  val node = application g scope (#node l,#node r)
                in (node,align_application term (#bridge l) (#bridge r)
                      (representative g node)) end
              else if Term.is_var term orelse Term.is_const term then
                import_atom g scope term
              else if Term.is_abs term then
                let
                  val ty = Term.type_of term
                  val node = fresh g
                    {scope = scope, ty = ty, type_id = intern_type g ty,
                     term = term, view = OpaqueRetained,
                     raw = NONE, inclusive = NONE, source = ref NONE,
                     exact_raw=ref UnknownRaw}
                in (node,Thm.REFL term) end
              else raise ERR "import" "unexpected public term constructor"
            val (source,raw) = source_for_raw g term node theorem
            val _ = memo_save g scope source raw
          in source end
    in visit original end

  fun import_with_policy g scope maximum original =
    execute_import_with_policy
      (plan_import_with_policy g scope maximum original)

  (* Exact policy-route metrics are retained by this completed result.
     They are never projected into legacy int opaque-profile caches. *)
  datatype policy_opaque_profile = PolicyOpaqueProfile of
    {scope:scope,node:node,original:Term.term,
     raw:IntInf.int,inc:IntInf.int,ann:IntInf.int,ty:IntInf.int,
     type_bytes:IntInf.int,types:Type.hol_type list,
     heads:Term.term list,raw_cell:native_raw ref,
     ready:unit->bool}
  datatype policy_metric_task = PolicyMetricVisit of node
    | PolicyMetricJoin of node * int * node list
  (* Memoize real owned constructors, then sum each child incidence. No
     cached saturated int is an exact metric or a caller-supplied bound. *)
  fun policy_node_metrics (g : graph) root =
    let
      (* Legacy views are immutable and acyclic, so completed metrics of
         this graph's nodes stay exact across calls. Paid graphs keep
         the original per-call memo. *)
      val memo=case #indices g of
          LegacyIndices state => #metrics state
        | PaidIndices _ => ref (Redblackmap.mkDict Int.compare)
      fun save current result =
        memo := Redblackmap.insert (!memo,node_id current,result)
      fun get current=case Redblackmap.peek (!memo,node_id current) of
          SOME value=>value
        | NONE=>raise ERR "policy_node_metrics" "unfinished actual child"
      fun add children (raw:IntInf.int) (inc:IntInf.int) =
        case children of []=>SOME(raw,inc)
        | child::rest=>case get child of NONE=>NONE
          | SOME(r,i)=>add rest (raw+r) (inc+i)
      fun loop []=get root
        | loop (PolicyMetricVisit current::rest)=
          (case Redblackmap.peek (!memo,node_id current) of
            SOME _=>loop rest
          | NONE=>
            let
              val fields=entry g current
              fun children own nodes = loop
                (List.map PolicyMetricVisit nodes @
                 PolicyMetricJoin(current,own,nodes)::rest)
            in case #view fields of
                Variable _ => (save current (SOME(1,1));loop rest)
              | Constant _ => (save current (SOME(1,1));loop rest)
              | OpaqueRetained => (save current NONE;loop rest)
              | Application(left,right)=>children 1 [left,right]
              | AdmittedBinder {body,...}=>children 2 [body]
            end)
        | loop (PolicyMetricJoin(current,own,children)::rest)=
            let val result=add children (1:IntInf.int) (IntInf.fromInt own)
                val _=save current result
            in loop rest end
    in loop [PolicyMetricVisit root] end
  fun policy_metric_int value = SOME (IntInf.toInt value)
    handle Overflow=>NONE

  fun abstraction_with_policy g scope maximum (binder,body) =
    let
      val binder_fields = entry g binder
      val body_fields = entry g body
      val exact = policy_node_metrics g body
      val (raw,inclusive) = case exact of NONE =>
          raise ERR "abstraction" "opaque binder body is unadmitted"
        | SOME(r,i) =>
          if SmtReplayResourcePolicy.allows maximum (r+1) then
            (policy_metric_int (r+1),policy_metric_int (i+2))
          else raise ERR "abstraction" "bounded binder budget exhausted"
      val binder_name = #1 (Term.dest_var (#term binder_fields))
      val _ = case free_variable_nodes g body of NONE =>
          raise ERR "abstraction" "unknown free-variable binder body"
        | SOME variables => List.app (fn node =>
            if node <> binder andalso
               type_id g node = #type_id binder_fields andalso
               #1 (Term.dest_var (representative g node)) = binder_name then
              raise ERR "abstraction"
                "binder captures a different graph variable"
            else ()) variables
      val term = Term.mk_abs (#term binder_fields,#term body_fields)
      val ty = Type.mk_type ("fun",[#ty binder_fields,#ty body_fields])
    in fresh g
      {scope = scope, ty = ty, type_id = intern_type g ty, term = term,
       view = AdmittedBinder {binder = binder,body = body,
                             frame = #scope binder_fields},
       raw = raw, inclusive = inclusive, source = ref NONE,
       exact_raw = ref UnknownRaw}
    end

  fun recorded_abstraction_with_policy (g : graph) scope maximum
      {binder,body,body_frame} =
    let
      val binder_frame = node_scope g binder
      val node = abstraction_with_policy g scope maximum (binder,body)
      val creation : binder_closure_creation =
        {node = node,declaring_scope = scope,
         binder = binder,binder_term = representative g binder,
         binder_frame = binder_frame,body = body,body_frame = body_frame}
      val record = ClosureRecord {node = node,node_frame = scope,
        creation = creation,backing = NONE}
      val next = Redblackmap.insert (!(#binder_closures g),node_id node,record)
      val _ = validation_change g
      val _ = #binder_closures g := next
    in node end

  fun admit_binder_record_with_policy (g : graph) scope maximum original =
    let
      val _ = if Term.is_abs original then () else
        raise ERR "admit_binder" "not an abstraction"
      val raw = case SmtReplayImport.raw_size_with_policy maximum original of
          SOME count => count
        | NONE => raise ERR "admit_binder" "bounded binder budget exhausted"
      val epoch = Type.type_epoch () val symbols = Term.term_epoch ()
      val table = Option.getOpt
        (Redblackmap.peek (!(#binders g),scope_id scope),
         Redblackmap.mkDict Term.compare)
    in case Redblackmap.peek (table,original) of
        SOME (admission : admitted_binder_origin) =>
          let val node = #node admission
          in (source_for g original node
            (Thm.ALPHA original (representative g node)),admission) end
      | NONE =>
        let
          val (binder_term,body_term) = Term.dest_abs original
          val frame = new_scope g scope []
          val binder = variable g frame Bound binder_term
          val body_frame = new_scope g frame [(binder_term,binder)]
          fun bounded term = case memo_peek g body_frame term of
              SOME source =>
                (case view g (#node source) of OpaqueRetained => compute term
                 | _ => source)
            | NONE => compute term
          and compute term =
            let val source =
              if Term.is_abs term then
                #1 (admit_binder_record_with_policy g body_frame maximum term)
              else if Term.is_comb term then
              let
                val (left,right) = Term.dest_comb term
                val l = bounded left and r = bounded right
                val node = application g body_frame (#node l,#node r)
              in source_for g term node
                (align_application term (#bridge l) (#bridge r)
                  (representative g node)) end
              else import_with_policy g body_frame maximum term
              val _ = memo_save g body_frame source (ref UnknownRaw)
            in source end
          val body = bounded body_term
          val node = recorded_abstraction_with_policy g scope maximum
            {binder = binder,body = #node body,body_frame = body_frame}
          val theorem = Thm.TRANS
            (Thm.ALPHA original
              (Term.mk_abs (binder_term,#original body)))
            (Thm.TRANS (Thm.ABS binder_term (#bridge body))
              (Thm.ALPHA
                (Term.mk_abs (binder_term,representative g (#node body)))
                (representative g node)))
          val source = source_for g original node theorem
          (* All these are the actual held values used above. Publish only
             AFTER the whole source bridge passes its endpoint checks. *)
          val admission : admitted_binder_origin =
            {scope = scope,
             binder_term = binder_term,binder = binder,frame = frame,
             body_frame = body_frame,body = body,node = node,
             raw = raw,epoch = epoch,symbols = symbols}
          (* Stage the immutable dictionary before publishing the reference.
             Missing/partial metadata always fails closed in new getters. *)
          val next_binders = Redblackmap.insert (!(#binders g),scope_id scope,
            Redblackmap.insert (table,original,admission))
          val _ = validation_change g
          val _ = #binders g := next_binders
          val _ = validation_change g
        in (source,admission) end
    end

  fun record_opened_view_with_policy (g : graph) scope maximum original =
    let
      val _ = if SmtReplayResourcePolicy.positive maximum then () else
        raise ERR "record_opened_view" "nonpositive discovery budget"
      val observations = ref (0:IntInf.int)
      fun key node = (scope_id scope,node_id node)
      fun visit node =
        (case Redblackmap.peek (!(#opened_views g),key node) of
           SOME record => record
         | NONE =>
           let
             val _ = if SmtReplayResourcePolicy.allows maximum
                 (!observations+1) then observations := !observations+1
               else raise ERR "record_opened_view"
                 "opened recipe discovery budget exhausted"
             val fields = entry g node
             val term = #term fields
             val (source,recipe,raw) = case view g node of
                 OpaqueRetained =>
                   let val (source,admission) =
                     admit_binder_record_with_policy g scope maximum term
                   in (source,OpenedBinder admission,
                       SOME (#raw admission)) end
               | Application (operator,operand) =>
                   let val left = visit operator val right = visit operand
                       val l = #source left val r = #source right
                       val rich = application g scope (#node l,#node r)
                       val bridge = align_application term (#bridge l)
                         (#bridge r) (representative g rich)
                       val raw = exact_raw_sum (#raw left) (#raw right)
                   in (source_for g term rich bridge,
                       OpenedApplication (operator,operand),raw) end
               | Variable _ =>
                   (source_for g term node (Thm.REFL term),OpenedAtom,SOME 1)
               | Constant _ =>
                   (source_for g term node (Thm.REFL term),OpenedAtom,SOME 1)
               | _ => (source_for g term node (Thm.REFL term),OpenedAtom,
                       known_raw (#exact_raw fields))
             (* Do not erase an App's child links when an older opened
                recipe is incomplete; its raw option remains unchanged. *)
             val raw = case raw of NONE => known_raw (#exact_raw fields)
               | _ => raw
             val record = {source = source,recipe = recipe,raw = raw}
             val _ = validation_change g
             val _ = #opened_views g := Redblackmap.insert
               (!(#opened_views g),key node,record)
             val _ = case raw of SOME count =>
                 #exact_raw fields := KnownRaw count | NONE => ()
           in record end)
    in #source (visit original) end

  (* Preserve old representable finite metric/profile lookup. The exact
     route counts genuine constructors and never opens opaque binders. *)
  fun exact_unfolded_nodes_with_policy g metric maximum node =
    let
      val _=if SmtReplayResourcePolicy.allows maximum 0 then () else
        raise ERR "unfolded_nodes" "invalid size limit"
      val _=entry g node
      fun bounded (raw,inc) =
        let val amount=case metric of RawNodes=>raw
              | BinderInclusiveNodes=>inc
        in case maximum of SmtReplayResourcePolicy.Uncapped=>amount
          | SmtReplayResourcePolicy.AtMost bound=>
              if amount<=bound then amount else bound+1 end
    in Option.map bounded (policy_node_metrics g node) end
  fun unfolded_nodes_with_policy g metric maximum node =
    case policy_import_int_limit maximum of
        SOME finite =>
          if finite<cap then Option.map IntInf.fromInt
            (unfolded_nodes g metric finite node)
          else exact_unfolded_nodes_with_policy g metric maximum node
      | NONE => exact_unfolded_nodes_with_policy g metric maximum node

  (* SAME-meter counterpart of the genuine placeholder programme. The
     ordinary planners above retain their exact standalone accounting and
     diagnostics. Only this route uses already-paid R plans; their costs
     must NOT be charged a second time. All partial debits survive refusal.
     Meter snapshots report cost DATA, never create a new allowance. *)
  fun plan_placeholders_with_meter (g : graph) meter {nodes} =
    let
      val initial = R.scope_meter_charged_policy meter
      val _ = R.scope_meter_charge meter 2 handle R.Limit =>
        raise ERR "plan_placeholders" "remaining Work cannot create meter"
    in plan_placeholders_walk g (MeterAccount meter) initial nodes end

  (* Exact DATA rooted in owned immutable graph constructors and genuine
     retained profiles. No semantic limit, Work credit or freshness lease. *)
  datatype profiled_metric = ProfiledMetric of
    {node:node,raw:IntInf.int,inc:IntInf.int}
  fun profiled_metric_data (_:graph) (_:scope)
      (ProfiledMetric {node,raw,inc}) =
    {node=node,raw=raw,inc=inc}

  (* Companion, UNSELECTED. The effective requester comes only from the
     actual checked binder creation; a profile issuer cannot choose it.
     No policy opaque profile is ever issued, so opaque syntax is refused. *)
  fun prepare_scoped_profiled_metric (g:graph) caller {node,profiles=_} =
    let
      val memo=ref (Redblackmap.mkDict
        (pair_compare Int.compare Int.compare):
        (int*int,IntInf.int*IntInf.int) Redblackmap.dict)
      fun visit frame current=
        let val key=(scope_id frame,node_id current)
        in case Redblackmap.peek(!memo,key) of SOME result=>result | NONE=>
          let val value=case view g current of
                  Variable _=>(1,1) | Constant _=>(1,1)
                | OpaqueRetained=>raise ERR "scoped_profiled_metric"
                    "opaque syntax lacks genuine scoped profile"
                | Application(f,x)=>
                    let val(a,b)=visit frame f val(c,d)=visit frame x
                    in (1+a+c,1+b+d) end
                | AdmittedBinder _=>
                    let val closure=binder_closure g frame current
                        val data=binder_closure_data g frame closure
                        val(a,b)=visit (#body_frame data) (#body data)
                    in (1+a,2+b) end
              val _=memo:=Redblackmap.insert(!memo,key,value)
          in value end
        end
      val(raw,inc)=visit caller node
    in ProfiledMetric{node=node,raw=raw,inc=inc} end

(* Metered root/node ports. They share the supplied genuine opaque
   R.scope_meter; this does not connect an A/Ready payer. *)

  fun root_scope_with_meter (g:graph) meter =
    (R.scope_meter_charge meter 3;
     Scope {id=0})

  (* The two node ports remain EXACT design1 twins after this point.
     Their inherited13 is not silently upgraded to this finer local model.
     Their datatype parameter matching/observer/primitive CPU qualifications
     remain explicit; they are not selected into A or a Graph provider here. *)
  fun representative_with_meter (g:graph) held meter =
    let
      val _ = R.scope_meter_charge meter 9
    in
      case held of Node {id,...} =>
        let
          val _ = R.scope_meter_charge meter 3
          val table = !(#nodes g)
          val _ = R.scope_meter_charge meter 5
          val found = R.scope_lookup_int meter (table,id)
        in
          case found of
              NONE =>
                (R.scope_meter_charge meter 15;
                 raise ERR "node" "unknown node")
            | SOME fields =>
                let
                  val _ = R.scope_meter_charge meter 3
                in
                  R.scope_meter_charge meter 2;
                  R.scope_meter_charge meter 4;
                  R.scope_meter_charge meter 1;
                  R.scope_meter_charge meter 1;
                  #term fields
                end
        end
    end


  (* Isolated closed initializer. The supplied genuine policy meter owns
     every debit. No A, Work, Seed, Type/Hyp or native grant is constructed.
     Control transport and pre-charge metadata retain design qualifications. *)
  fun new_with_bootstrap_meter meter : graph =
    let
      val _=R.scope_meter_charge meter 4
      val policy_sample=R.scope_meter_remaining_with_policy meter
      val local_admin=case policy_sample of
          SmtReplayResourcePolicy.Uncapped => 4238
        | SmtReplayResourcePolicy.AtMost _ => 4245
      (* Retain the accepted conservative constructor administration.
         Additional paid-index/root capture has its own local128; no
         removed quote work is relabelled as a prospective payment. *)
      val _=R.scope_meter_charge meter local_admin
      val _=R.scope_meter_charge meter 128
      val empty_scopes : frame R.int_map=R.empty_int ()
      val frame={parent=NONE,active=ref true,
        bindings=Redblackmap.mkDict
          (pair_compare String.compare Int.compare)}
      val scopes=R.scope_int_singleton_from_empty meter
        (empty_scopes,0,frame)
      val semantic_types : int R.graph_key_map=
        R.scope_empty_graph_key meter
      val semantic_keys : node R.graph_key_map=
        R.scope_empty_graph_key meter
      val empty_placeholders : Term.term R.int_map=R.empty_int ()
      (* Fixed birth-meter debit; its amount is part of the accepted
         constructor administration. *)
      val _=R.scope_meter_charge meter 2
    in
      {next = ref 0, next_scope = ref 1,
       scope_retirements = ref 0,
       validation_changes = ref 0,
       nodes = ref (R.empty_int ()),
       scopes = ref scopes,
       indices = PaidIndices
         {root=Scope {id=0},meter=meter,
          types=ref semantic_types,keys=ref semantic_keys,recent=ref [],
          empty_placeholders=empty_placeholders},
       imports = Array.array (4093, []),
       binders = ref (Redblackmap.mkDict Int.compare),
       binder_closures = ref (Redblackmap.mkDict Int.compare),
       opened_views = ref (Redblackmap.mkDict
         (pair_compare Int.compare Int.compare)),
       partial_profiles = ref (Redblackmap.mkDict Int.compare),
       reserved = ref (R.empty_string ()),
       placeholders = ref empty_placeholders,
       next_name = ref 0, next_bound_name = ref 0,
       next_flexible_name = ref 0,
       equalities = ref (Redblackmap.mkDict
         (pair_compare Int.compare Int.compare))}
    end


  (* Closed structural storage only. No Term/Type object or G.node is
     admitted by these ports; returned integers are metadata table IDs.
     The backing fresh graph never escapes and no existing graph can be
     converted. The opaque handle captures the one original payer. *)
  datatype fixed_storage = FixedStorage of
    {graph:graph,root:scope,meter:R.scope_meter,
     types:int R.graph_key_map ref,
     keys:int R.graph_key_map ref}


  fun new_fixed_storage_with_bootstrap_meter meter =
    let
      (* Scoped defined administration tariff, paid before the backing
         constructor call. Not a complete Source-event/CPU upper bound. *)
      val _ = R.scope_meter_charge meter 128
      val graph = new_with_bootstrap_meter meter
      val root = root_scope_with_meter graph meter
      val types = R.scope_empty_graph_key meter
      val keys = R.scope_empty_graph_key meter
      val _ = R.scope_meter_charge meter 4
      val held = FixedStorage
        {graph=graph,root=root,meter=meter,
         types=ref types,keys=ref keys}
    in (held,root) end

  (* Additive ORIGINAL birth bundle, not an extractor accepting an existing
     fixed_storage handle. The ONE newly born graph is deliberately
     returned alongside storage; old fixed-only factory handles retain
     their original privacy. No ID becomes a semantic G node/Ready receipt. *)
  fun new_original_with_fixed_storage_bootstrap_meter meter =
    let
      (* Defined local reservation; not a whole Source-event/CPU upper. *)
      val _ = R.scope_meter_charge meter 16
      val (storage as FixedStorage held,root) =
        new_fixed_storage_with_bootstrap_meter meter
    in {graph= #graph held,root=root,storage=storage} end

  (* ONE FIRST canonical Bool variable, on this same fresh original graph.
     No raw theorem, callback, metadata ID or arbitrary existing graph is
     accepted. Returned source has a genuine registry node and private REFL.
     A must additionally authenticate its original request/native history. *)
  type first_boolean_variable_limits =
    {construction_limits:SmtReplayResourcePolicy.graph_policy,
     semantic_limits:SmtReplayResourcePolicy.semantic_policy,
     native_limits:
       {semantic_limits:SmtReplayResourcePolicy.semantic_policy,
        import_limit:SmtReplayResourcePolicy.limit,
        type_work_limit:SmtReplayResourcePolicy.limit}}

  (* Owned ordered-original acquisition PREFIX only. No executor, native
     admission, Source, denial, Ready or policy credit is issued here. *)
  type original_import_usage =
    {construction_import:IntInf.int,construction_literal:IntInf.int,
     construction_binder:IntInf.int,recipe_template:IntInf.int,
     recipe_index:IntInf.int,recipe_operand:IntInf.int,
     recipe_token:IntInf.int,semantic_input:IntInf.int,
     semantic_output:IntInf.int,semantic_template:IntInf.int,
     native_input:IntInf.int,native_output:IntInf.int,
     native_template:IntInf.int,native_import:IntInf.int,
     type_work:IntInf.int}
  datatype ordered_function_child = OrderedFunctionChild of
    {source:source,canonical:Term.term,anchor:source,type_id:int}
  datatype original_import_context = OriginalImportContext of
    {storage:fixed_storage,paid:paid_index_state,
     expected:paid_index_snapshot ref,limits:first_boolean_variable_limits,
     originals:Term.term list,usage:original_import_usage ref,
     completed:IntInf.int ref,denial_complete:bool ref,
     remaining:Term.term list ref,sources:source list ref,
     goal_witness:(source * Word.word) option ref,denial_source:source option
       ref,
     source_rows:(source * int) list ref,denial_bucket:int option ref,
     function_children:ordered_function_child list ref}

  fun original_import_context_for (OriginalImportContext saved) = saved

  fun begin_original_import_context storage caller
      ({limits,originals}:{limits:first_boolean_variable_limits,
        originals:Term.term list}) =
    let
      val FixedStorage held = storage
      val graph = #graph held
      val meter = #meter held
      val _ = R.scope_meter_charge meter 256
      val paid = paid_first_indices graph
      val first = paid_index_snapshot graph paid
      val _ = R.scope_meter_charge meter 64
      val usage : original_import_usage =
        {construction_import=0,construction_literal=0,
         construction_binder=0,recipe_template=0,recipe_index=0,
         recipe_operand=0,recipe_token=0,semantic_input=0,
         semantic_output=0,semantic_template=0,native_input=0,
         native_output=0,native_template=0,native_import=0,type_work=0}
      val _ = R.scope_meter_charge meter 4
      val _ = R.scope_meter_charge meter 12
      val _ = R.scope_meter_charge meter 8
      val _ = R.scope_meter_charge meter 8
      val _ = R.scope_meter_charge meter 4
      val _ = R.scope_meter_charge meter 4
      val _ = R.scope_meter_charge meter 4
      val result = OriginalImportContext
        {storage=storage,paid=paid,expected=ref first,limits=limits,
         originals=originals,usage=ref usage,completed=ref 0,
         denial_complete=ref false,remaining=ref originals,
         sources=ref [],
         goal_witness=ref NONE,denial_source=ref NONE,
         source_rows=ref [],denial_bucket=ref NONE,
         function_children=ref []}
    in result end

  fun original_import_progress storage caller context =
    let
      val saved = original_import_context_for context
      val FixedStorage held = storage
      val _ = R.scope_meter_charge (#meter held) 32
    in {completed= !(#completed saved),usage= !(#usage saved),
      revision= #revision (!(#expected saved)),
      denial_complete= !(#denial_complete saved)} end

  (* Cumulative ADMITTED UPPER reservations, not observed event counters.
     Admit actual common classifier/descriptor202 and occurrence geometry
     first. A fresh key later admits REFL1424; a memo admits no REFL, and
     a distinct assumption alias admits its own metadata+ALPHA programme. *)
  fun reserve_ordered_boolean meter
      (limits:first_boolean_variable_limits) (used:original_import_usage) =
    let
      val _ = R.scope_meter_charge meter 256
      val next : original_import_usage =
        {construction_import= #construction_import used+1,
         construction_literal= #construction_literal used+1,
         construction_binder= #construction_binder used,
         recipe_template= #recipe_template used,
         recipe_index= #recipe_index used,recipe_operand= #recipe_operand used,
         recipe_token= #recipe_token used,
         semantic_input= #semantic_input used+1,
         semantic_output= #semantic_output used+11,
         semantic_template= #semantic_template used+11,
         native_input= #native_input used+1,
         native_output= #native_output used+11,
         native_template= #native_template used+11,
         native_import= #native_import used+5,type_work= #type_work used+202}
      val construction = #construction_limits limits
      val recipes = #recipe_limits construction
      val semantic = #semantic_limits limits
      val native = #native_limits limits
      val ns = #semantic_limits native
      val allows = SmtReplayResourcePolicy.allows
      val admitted =
        allows (#import_limit construction) (#construction_import next)
        andalso allows (#literal_limit construction)
          (#construction_literal next)
        andalso allows (#binder_limit construction)
          (#construction_binder next)
        andalso allows (#template_limit recipes) (#recipe_template next)
        andalso allows (#index_limit recipes) (#recipe_index next)
        andalso allows (#operand_limit recipes) (#recipe_operand next)
        andalso allows (#token_limit recipes) (#recipe_token next)
        andalso allows (#input_limit semantic) (#semantic_input next)
        andalso allows (#output_limit semantic) (#semantic_output next)
        andalso allows (#template_limit semantic) (#semantic_template next)
        andalso allows (#input_limit ns) (#native_input next)
        andalso allows (#output_limit ns) (#native_output next)
        andalso allows (#template_limit ns) (#native_template next)
        andalso allows (#import_limit native) (#native_import next)
        andalso allows (#type_work_limit native) (#type_work next)
    in if admitted then next else
      raise ERR "ordered_boolean_original"
        "cumulative original policy exhausted"
    end

  (* Add only actual branch-native work after the common occurrence
     geometry/metadata reservation. The other fourteen counters/limits
     are immutable and unchanged since their complete admission above.
     No caller quote, refund or old REFLEXIVITY credit is consulted. *)
  fun reserve_ordered_extra_native meter
      (limits:first_boolean_variable_limits) (used:original_import_usage)
      amount =
    let
      val _ = R.scope_meter_charge meter 96
      val native = #native_limits limits
      val next_type = #type_work used+amount
      val _ = if amount>=0 andalso
          SmtReplayResourcePolicy.allows (#type_work_limit native) next_type
        then () else raise ERR "ordered_boolean_original"
          "cumulative original policy exhausted"
    in {construction_import= #construction_import used,
        construction_literal= #construction_literal used,
        construction_binder= #construction_binder used,
        recipe_template= #recipe_template used,
        recipe_index= #recipe_index used,recipe_operand= #recipe_operand used,
        recipe_token= #recipe_token used,
        semantic_input= #semantic_input used,
        semantic_output= #semantic_output used,
        semantic_template= #semantic_template used,
        native_input= #native_input used,native_output= #native_output used,
        native_template= #native_template used,
        native_import= #native_import used,type_work=next_type}
      : original_import_usage end

  (* Private immediate-Type observer. This is structural metadata, not
     authority to run native equality over an arbitrary Type forest. Only
     the separately checked sealed nullary Bool root becomes a Source.
     Every new pointer cell pays native128 before its public observation;
     all native-free pointer/key/list/cache programmes use this SAME meter. *)
  fun observe_ordered_native_type storage caller context actual_type =
    let
      val saved = original_import_context_for context
      val FixedStorage held = storage
      val graph = #graph held
      val meter = #meter held
      val paid = #paid saved
      val _ = R.scope_meter_charge meter 128
      fun cached ty rows =
        (R.scope_meter_charge meter 32;
         case rows of [] => NONE
         | (prior,id)::rest =>
             if Portable.pointer_eq(ty,prior) then SOME id
             else cached ty rest)
      fun reverse ids acc =
        (R.scope_meter_charge meter 16;
         case ids of [] => acc
         | id::rest => (R.scope_meter_charge meter 16;
             reverse rest (id::acc)))
      fun walk ty =
        let
          val _ = R.scope_meter_charge meter 64
          val current = !(#expected saved)
        in case cached ty (#recent current) of
            SOME id => id
          | NONE =>
            let
              val admitted = reserve_ordered_extra_native meter
                (#limits saved) (!(#usage saved)) 128
              val _ = R.scope_meter_charge meter 16
              val _ = #usage saved := admitted
              val _ = R.scope_meter_charge meter 128
              (* No recursive native observer: these public destructors
                 return immediate payloads only. Native child visits below
                 are individually admitted before their own observations. *)
              val key = if Type.is_vartype ty then
                  R.GraphTypeVariable(Type.dest_vartype ty)
                else
                  let
                    val {Tyop,Args,...} = Type.dest_thy_typeid ty
                    fun children pending ids =
                      (R.scope_meter_charge meter 32;
                       case pending of [] => reverse ids []
                       | child::rest =>
                           (R.scope_meter_charge meter 32;
                            children rest (walk child::ids)))
                    val ids = children Args []
                  in R.GraphTypeOperator(Tyop,ids) end
              (* A child may legitimately have published its OWN completed
                 Type/cache prefix. Use its authentic current witness;
                 never reinstate/adopt the pre-child revision or roots. *)
              val first = !(#expected saved)
              val (types,id) =
                case R.scope_lookup_graph_key meter (#types first,key) of
                    SOME id => (#types first,id)
                  | NONE =>
                      let val id = R.scope_graph_key_count meter (#types first)
                      in (R.scope_put_graph_key meter (#types first,key,id),id)
                      end
              val _ = R.scope_meter_charge meter 192
              val recent = (ty,id):: #recent first
              val revision = #revision first+1
              val next_snapshot : paid_index_snapshot =
                {types=types,keys= #keys first,recent=recent,
                 nodes= #nodes first,scopes= #scopes first,
                 reserved= #reserved first,next= #next first,
                 next_scope= #next_scope first,retirements= #retirements first,
                 revision=revision}
              (* No callback/native operation/debit between these own
                 persistent cache/root stores and the expected witness. *)
              val _ = #types paid := types
              val _ = #recent paid := recent
              val _ = #validation_changes graph := revision
              val _ = #expected saved := next_snapshot
            in id end
        end
    in walk actual_type end

  (* A typed child is not an admitted Boolean original occurrence. These
     receipts remain private until a genuine owning App programme uses
     them. In particular this port never pops remaining or increments
     completed, and cannot publish a hypothesis/Ready payload.
     The ONE body is shared by both entries. Select runs before the
     already/memo reuse below and returns the function term to prepare. *)
  fun prepare_function_child storage caller context select =
    let
      val saved = original_import_context_for context
      val FixedStorage held = storage
      val graph = #graph held
      val paid = #paid saved
      val meter = #meter held
      val _ = R.scope_meter_charge meter 192
      val original = select saved meter
      fun already rows =
        (R.scope_meter_charge meter 32;
         case rows of [] => false
         | OrderedFunctionChild {source,...}::rest =>
             Portable.pointer_eq(#original source,original)
             orelse already rest)
      fun memo rows =
        (R.scope_meter_charge meter 32;
         case rows of [] => NONE
         | (term,frame,source,_)::rest =>
             if frame=scope_id caller andalso
                 Portable.pointer_eq(term,original) then SOME source
             else memo rest)
      fun admit amount =
        let val usage = reserve_ordered_extra_native meter
              (#limits saved) (!(#usage saved)) amount
            val _ = R.scope_meter_charge meter 16
            val _ = #usage saved := usage
        in R.scope_meter_charge meter amount end
    in if already (!(#function_children saved)) then () else
      let
        (* The same authentic fifteen counters are monotone. A failed
           classifier/type observation retains its actual paid prefix. *)
        val usage = reserve_ordered_boolean meter (#limits saved)
          (!(#usage saved))
        val _ = R.scope_meter_charge meter 16
        val _ = #usage saved := usage
        val _ = R.scope_meter_charge meter 74
        val is_variable = Term.is_var original
        val is_constant = if is_variable then false
          else Term.is_const original
        val _ = if is_variable orelse is_constant then () else
          raise ERR "ordered_function_child" "current original is not an atom"
        val actual_type = Term.type_of original
        val observed = observe_ordered_native_type storage caller context
          actual_type
        (* Fixed metadata512 is admitted independently of both the Type
           forest's actual per-cell128 and the later proof programme.
           The trusted builtin supplies the complete function UID; its
           two actual leaves are verified semantically, never by pointer. *)
        val _ = admit 512
        val {Ty=negation_type,...} =
          Term.dest_thy_constid boolSyntax.negation
        val bool_name = #Tyop(Type.dest_thy_typeid Type.bool)
        val {Tyop=fun_name,...} = Type.dest_thy_typeid negation_type
        val _ = R.scope_meter_charge meter 96
        val typed_snapshot = !(#expected saved)
        val bool_id = case R.scope_lookup_graph_key meter
            (#types typed_snapshot,R.GraphTypeOperator(bool_name,[])) of
            SOME id => id
          | NONE => raise ERR "ordered_function_child" "missing observed Bool"
        val type_id = case R.scope_lookup_graph_key meter
            (#types typed_snapshot,
             R.GraphTypeOperator(fun_name,[bool_id,bool_id])) of
            SOME id => if id=observed then id else
              raise ERR "ordered_function_child" "different observed function"
          | NONE => raise ERR "ordered_function_child"
            "different observed function"
        (* Actual raw descriptor and name hashing are distinct from the
           separately priced native equality/REFL/ALPHA calls below. *)
        val _ = R.scope_meter_charge meter
          (if is_variable then 64 else 128)
        val (ty,key,view,name,bucket) = if is_variable then
            let
              val (text,ty) = Term.dest_var original
              val _ = R.scope_meter_charge meter 32
              val length = String.size text
              fun hash i value =
                (R.scope_meter_charge meter 8;
                 if i=length then value else
                   (R.scope_meter_charge meter 16;
                    hash (i+1) (Word.+(Word.*(value,0w33),
                      Word.fromInt(Char.ord(String.sub(text,i)))))))
              val value = hash 0 0w17
              val _ = R.scope_meter_charge meter 32
              val bucket = Word.toInt(Word.mod
                (Word.+(Word.*(0w37,value),value),Word.fromInt 4093))
            in (ty,R.GraphVariable
                (scope_id caller,kind_id RigidSource,text,type_id),
                Variable(RigidSource,original),SOME text,bucket) end
          else
            let val {Name,Ty=ty,...} = Term.dest_thy_constid original
                val value = Word.fromInt(KernelSig.epoch_of Name)
                val bucket = Word.toInt(Word.mod
                  (Word.+(Word.*(0w37,value),value),Word.fromInt 4093))
            in (ty,R.GraphConstant(Name,type_id),Constant Name,NONE,bucket) end
        val _ = R.scope_meter_charge meter 128
        val first = !(#expected saved)
        val old_bucket = Array.sub(#imports graph,bucket)
      in case memo old_bucket of SOME _ => ()
        | NONE =>
          (case R.scope_lookup_graph_key meter (#keys first,key) of
              NONE =>
                let
                  (* Fresh typed atom REFL1668: the equality template
                     still has five input nodes; instantiated polymorphic
                     scan now has nine nodes and seventeen list cases. *)
                  val branch = reserve_ordered_extra_native meter
                    (#limits saved) (!(#usage saved)) 1668
                  val _ = R.scope_meter_charge meter 16
                  val _ = #usage saved := branch
                  val _ = R.scope_meter_charge meter 640
                  val id = #next first
                  val node = Node {id=id}
                  val anchor : source option ref = ref NONE
                  val fields : entry =
                    {scope=caller,ty=ty,type_id=type_id,term=original,
                     view=view,raw=SOME 1,inclusive=SOME 1,source=anchor,
                     exact_raw=ref UnknownRaw}
                  val keys = R.scope_put_graph_key meter (#keys first,key,node)
                  val nodes = R.scope_put_int meter (#nodes first,id,fields)
                  val reserved = case name of NONE => #reserved first
                    | SOME text => R.scope_add_string meter (#reserved
                      first,text)
                  val revision = #revision first+1
                  val next : paid_index_snapshot =
                    {types= #types first,keys=keys,recent= #recent first,
                     nodes=nodes,scopes= #scopes first,reserved=reserved,
                     next=id+1,next_scope= #next_scope first,
                     retirements= #retirements first,revision=revision}
                  val _ = R.scope_meter_charge meter 256
                  val _ = R.scope_meter_charge meter 1668
                  val theorem = Thm.REFL original
                  val source : source =
                    {node=node,original=original,bridge=theorem}
                  val receipt = OrderedFunctionChild
                    {source=source,canonical=original,anchor=source,
                     type_id=type_id}
                  (* All root/list/receipt stores were funded before REFL.
                     No native/debit/callback occurs inside own publication. *)
                  val _ = anchor := SOME source
                  val _ = #keys paid := keys
                  val _ = #nodes graph := nodes
                  val _ = #next graph := id+1
                  val _ = #reserved graph := reserved
                  val _ = Array.update(#imports graph,bucket,
                    (original,scope_id caller,source,
                     #exact_raw fields)::old_bucket)
                  val _ = #validation_changes graph := revision
                  val _ = #expected saved := next
                  val _ = #function_children saved :=
                    receipt :: !(#function_children saved)
                in () end
            | SOME node =>
                let
                  val _ = R.scope_meter_charge meter 256
                  val Node {id,...} = node
                  val fields = case R.scope_lookup_int meter (#nodes first,id)
                    of
                      SOME fields => fields
                    | NONE => raise ERR "ordered_function_child" "missing node"
                  val canonical = #term fields
                  val anchor = case !(#source fields) of SOME source => source
                    | NONE => raise ERR "ordered_function_child"
                      "missing anchor"
                  val _ = admit 256
                  fun bytes text = IntInf.fromInt(String.size text)
                  val mass =
                    case (view,#view fields,name) of
                      (Variable(RigidSource,_),
                       Variable(RigidSource,_),SOME raw) =>
                        bytes raw+bytes (#1 (Term.dest_var canonical))
                    | (Constant raw_id,Constant _,NONE) =>
                        let val {Name=canonical_id,...} =
                              Term.dest_thy_constid canonical
                            val {Thy=a,Name=b} = KernelSig.name_of_id raw_id
                            val {Thy=c,Name=d} =
                              KernelSig.name_of_id canonical_id
                        in bytes a+bytes b+bytes c+bytes d end
                    | _ => raise ERR "ordered_function_child"
                      "different atom kind"
                  val alpha : IntInf.int = 3801+32*(mass+1)
                  val _ = admit (alpha+256)
                  val _ = R.scope_meter_charge meter 640
                  val revision = #revision first+1
                  val next : paid_index_snapshot =
                    {types= #types first,keys= #keys first,recent= #recent
                      first,
                     nodes= #nodes first,scopes= #scopes first,
                     reserved= #reserved first,next= #next first,
                     next_scope= #next_scope first,
                     retirements= #retirements first,revision=revision}
                  val theorem = Thm.ALPHA original canonical
                  val source : source =
                    {node=node,original=original,bridge=theorem}
                  val receipt = OrderedFunctionChild
                    {source=source,canonical=canonical,anchor=anchor,
                     type_id=type_id}
                  val _ = Array.update(#imports graph,bucket,
                    (original,scope_id caller,source,
                     #exact_raw fields)::old_bucket)
                  val _ = #validation_changes graph := revision
                  val _ = #expected saved := next
                  val _ = #function_children saved :=
                    receipt :: !(#function_children saved)
                in () end)
      end
    end

  (* Fixed authenticated G-to-A completion port. A keeps both handles
     private. No caller Source/hash/proof, native operation or Ready grant. *)
  fun original_source_preparation_data storage caller context =
    let
      val saved = original_import_context_for context
      val FixedStorage held = storage
      val graph = #graph held
      val meter = #meter held
      val _ = R.scope_meter_charge meter 128
      val first = !(#expected saved)
      val _ = R.scope_meter_charge meter 8
      fun restore rows acc =
        (R.scope_meter_charge meter 16;
         case rows of [] => acc
         | row::rest => (R.scope_meter_charge meter 16;
             restore rest (row::acc)))
      val rows = restore (!(#source_rows saved)) []
      val denied = case (!(#denial_source saved),!(#denial_bucket saved)) of
          (SOME source,SOME bucket) => (source,bucket)
        | _ => raise ERR "original_source_preparation" "missing issued denial"
      val _ = R.scope_meter_charge meter 32
    in {originals=rows,denied=denied,revision= #revision first} end

  (* Closed supported-atomic finalisation only. Raw F is DATA: immutable
     issued Sources, canonical representatives and captured limits below
     decide admission. These conservative prototype reservations do not
     assert tight unchanged-budget acceptance or any Ready publication. *)
  fun reserve_ordered_finaliser meter
      (limits:first_boolean_variable_limits) (used:original_import_usage)
      (count:IntInf.int) denied_present =
    let
      val _ = R.scope_meter_charge meter 256
      (* The authenticated membership scan supplies this presence bit.
         Occurrence telemetry below stays cumulative; it is NOT remaining
         per-operand capacity. Bool atoms have raw=inclusive1 and their
         owned negation raw=inclusive3; the empty-Hyp goal bridge is5. *)
      val _ = R.scope_meter_charge meter 32
      val denied_count : IntInf.int = if denied_present then 1 else 0
      val input_extent = IntInf.max(5,1+count+2*denied_count)
      val output_extent = IntInf.max(5,1+count-denied_count)
      val native_work = 7903+512*(count+1)
      val next : original_import_usage =
        {construction_import= #construction_import used,
         construction_literal= #construction_literal used,
         construction_binder= #construction_binder used,
         recipe_template= #recipe_template used,
         recipe_index= #recipe_index used,recipe_operand= #recipe_operand used,
         recipe_token= #recipe_token used,
         semantic_input= #semantic_input used+25+6*count,
         semantic_output= #semantic_output used+13+2*count,
         semantic_template= #semantic_template used+18+2*count,
         native_input= #native_input used+25+6*count,
         native_output= #native_output used+13+2*count,
         native_template= #native_template used+18+2*count,
         native_import= #native_import used+10+2*count,
         type_work= #type_work used+native_work}
      val construction = #construction_limits limits
      val recipes = #recipe_limits construction
      val semantic = #semantic_limits limits
      val native = #native_limits limits
      val ns = #semantic_limits native
      val allows = SmtReplayResourcePolicy.allows
      val admitted = count>=denied_count andalso
        allows (#import_limit construction) (#construction_import next)
        andalso allows (#literal_limit construction)
          (#construction_literal next)
        andalso allows (#binder_limit construction)
          (#construction_binder next)
        andalso allows (#template_limit recipes) (#recipe_template next)
        andalso allows (#index_limit recipes) (#recipe_index next)
        andalso allows (#operand_limit recipes) (#recipe_operand next)
        andalso allows (#token_limit recipes) (#recipe_token next)
        andalso allows (#input_limit semantic) input_extent
        andalso allows (#output_limit semantic) output_extent
        andalso allows (#template_limit semantic) (#semantic_template next)
        andalso allows (#input_limit ns) input_extent
        andalso allows (#output_limit ns) output_extent
        andalso allows (#template_limit ns) (#native_template next)
        andalso allows (#import_limit native) (#native_import next)
        andalso allows (#type_work_limit native) (#type_work next)
    in if admitted then (next,native_work) else
      raise ERR "ordered_boolean_finalise"
        "cumulative original policy exhausted"
    end

  fun finalise_original_boolean_goal storage caller context raw_false =
    let
      (* This port cannot adopt a Source, proof profile, meter or goal. *)
      val saved = original_import_context_for context
      val FixedStorage held = storage
      val graph = #graph held
      val meter = #meter held
      val _ = R.scope_meter_charge meter 256
      val data = original_source_preparation_data storage caller context
      val first = !(#expected saved)
      val (goal,assumptions) = case #originals data of
          (source,_)::rest => (source,rest)
        | [] => raise ERR "ordered_boolean_finalise" "missing issued goal"
      val denied = #1 (#denied data)
      val canonical_goal = #original goal
      (* Goal is the fresh first occurrence. It is never an assumption
         alias: its actual private REFL has raw==canonical endpoints. *)
      val _ = R.scope_meter_charge meter 32
      val hypotheses = Thm.hypset raw_false
      val count = IntInf.fromInt(HOLset.numItems hypotheses)
      (* Real protected cached cardinality, not a caller size or maxInt
         conversion. listItems is prepaid before native set extraction. *)
      val _ = R.scope_meter_charge meter (256+256*count)
      val terms = HOLset.listItems hypotheses
      fun member term rows =
        (R.scope_meter_charge meter 32;
         case rows of [] => false
         | ((source:source,_)::rest) =>
             let
               val _ = R.scope_meter_charge meter 96
               val Node {id,...} = #node source
               val fields = case R.scope_lookup_int meter (#nodes first,id) of
                   SOME fields => fields
                 | NONE => raise ERR "ordered_boolean_finalise"
                     "missing canonical hypothesis"
             in if Portable.pointer_eq(term,#term fields) then true
                else member term rest end)
      (* Return only the presence of the EXACT private denied pointer.
         No caller profile/hash/proof is authority. The extra8 per list
         case funds the threaded result/call metadata before its use. *)
      fun all rows denied_seen =
        (R.scope_meter_charge meter 40;
         case rows of [] => denied_seen
         | term::rest =>
             (R.scope_meter_charge meter 32;
              if Portable.pointer_eq(term,#original denied) then
                all rest true
              else if member term assumptions then all rest denied_seen
              else raise ERR "ordered_boolean_finalise"
                "hypothesis is not a canonical source"))
      val denied_present = all terms false
      (* Fixed literal gates precede full protected UID equality. No raw
         term/type recursion, arbitrary name hash or string comparison. *)
      fun fixed expected candidate =
        let
          val _ = R.scope_meter_charge meter 16
          val size = String.size expected
          fun bytes index =
            (R.scope_meter_charge meter 8;
             if index=size then true else
               (R.scope_meter_charge meter 8;
                String.sub(candidate,index)=String.sub(expected,index)
                andalso bytes(index+1)))
        in String.size candidate=size andalso bytes 0 end
      val _ = R.scope_meter_charge meter 128
      val conclusion = Thm.concl raw_false
      val genuine_false = Portable.pointer_eq(conclusion,boolSyntax.F) orelse
        (Term.is_const conclusion andalso
         let
           val {Name=id,...} = Term.dest_thy_constid conclusion
           val {Thy,Name} = KernelSig.name_of_id id
         in fixed "bool" Thy andalso fixed "F" Name andalso
            Term.same_const conclusion boolSyntax.F end)
      val _ = if genuine_false then () else
        raise ERR "ordered_boolean_finalise" "replay did not prove F"
      val _ = R.scope_meter_charge meter 32
      val tag = Thm.tag raw_false
      (* Public dest_tag traverses axioms: only its genuinely empty case
         is permitted. Oracles use their actual paid head/byte stream. *)
      val _ = case Tag.axioms_of tag of [] => () | _::_ =>
        raise ERR "ordered_boolean_finalise" "unexpected replay tags"
      val _ = R.scope_meter_charge meter 32
      val (oracles,_) = Tag.dest_tag tag
      fun allowed names =
        (R.scope_meter_charge meter 16;
         case names of [] => true
         | name::rest =>
             (R.scope_meter_charge meter 16;
              fixed "DISK_THM" name andalso allowed rest))
      val _ = if allowed oracles then () else
        raise ERR "ordered_boolean_finalise" "unexpected replay tags"
      (* Semantic/F/tag checks precede the per-payload reservation, as in
         the retained Source-close adapter. Invalid metadata keeps its
         real paid Work prefix but consumes no fabricated finaliser
         occurrence reservation. No native proof effect occurred above. *)
      val (admitted,native_work) = reserve_ordered_finaliser meter
        (#limits saved) (!(#usage saved)) count denied_present
      val _ = R.scope_meter_charge meter 16
      val _ = #usage saved := admitted
      (* All later local native-call/result administration is paid now.
         No G store, native-type declaration or callback follows it. *)
      val _ = R.scope_meter_charge meter (native_work+128)
      val canonical = Thm.CCONTR canonical_goal raw_false
      val symmetric = Thm.SYM (#bridge goal)
      val final = Thm.EQ_MP symmetric canonical
    in final end
  (* Constructor-origin evidence is created only around THIS real mk_comb.
     It is not granted by a term view, semantic key, flag or caller quote. *)
  datatype owned_application_birth = OwnedApplicationBirth of
    {storage:fixed_storage,original:Term.term,function:Term.term,
     argument:Term.term,limits:first_boolean_variable_limits,
     usage:original_import_usage,
     argument_type:(Type.hol_type * int) option ref,
     argument_source:(source * Word.word) option ref,
     application_source:(source * Word.word * int) option ref}

  fun owned_application_birth_for (OwnedApplicationBirth retained) =
    retained

  fun new_owned_boolean_application_with_bootstrap_meter meter
      ({function,argument,limits}:{function:Term.term,argument:Term.term,
        limits:first_boolean_variable_limits}) =
    let
      val _ = R.scope_meter_charge meter 384
      (* A defined cumulative constructor component: raw output3 and two
         retained leaves; actual annotated input3/output5; no proof is claimed.
           *)
      val usage : original_import_usage =
        {construction_import=3,construction_literal=2,
         construction_binder=0,recipe_template=0,recipe_index=0,
         recipe_operand=0,recipe_token=0,semantic_input=3,
         semantic_output=5,semantic_template=5,native_input=3,
         native_output=5,native_template=5,native_import=3,type_work=1312}
      val construction = #construction_limits limits
      val recipes = #recipe_limits construction
      val semantic = #semantic_limits limits
      val native = #native_limits limits
      val ns = #semantic_limits native
      val allows = SmtReplayResourcePolicy.allows
      val _ = if allows (#import_limit construction) 3 andalso
          allows (#literal_limit construction) 2 andalso
          allows (#binder_limit construction) 0 andalso
          allows (#template_limit recipes) 0 andalso
          allows (#index_limit recipes) 0 andalso
          allows (#operand_limit recipes) 0 andalso
          allows (#token_limit recipes) 0 andalso
          allows (#input_limit semantic) 3 andalso
          allows (#output_limit semantic) 5 andalso
          allows (#template_limit semantic) 5 andalso
          allows (#input_limit ns) 3 andalso
          allows (#output_limit ns) 5 andalso
          allows (#template_limit ns) 5 andalso
          allows (#import_limit native) 3 andalso
          allows (#type_work_limit native) 1312 then () else
        raise ERR "owned_application" "constructor policy exhausted"
      (* Native programme1312 is wholly admitted before the first native
         predicate. It is not an observed cost or later proof credit. *)
      val _ = R.scope_meter_charge meter 1312
      val {graph,root,storage} =
        new_original_with_fixed_storage_bootstrap_meter meter
      fun atom term = Term.is_var term orelse Term.is_const term
      val _ = if atom function andalso atom argument then () else
        raise ERR "owned_application" "constructor children are not atoms"
      val function_type = Term.type_of function
      val argument_type = Term.type_of argument
      val bool_name = #Tyop(Type.dest_thy_typeid Type.bool)
      val {Ty=negation_type,...} =
        Term.dest_thy_constid boolSyntax.negation
      val {Tyop=fun_name,...} = Type.dest_thy_typeid negation_type
      fun boolean_leaf ty =
        if Type.is_vartype ty then false else
          let val {Tyop,Args,...} = Type.dest_thy_typeid ty
              val {Thy,Name} = KernelSig.name_of_id Tyop
          in case Args of [] =>
              String.size Thy=3 andalso String.size Name=4 andalso
              Tyop=bool_name
            | _ => false end
      val _ = if Type.is_vartype function_type then
          raise ERR "owned_application" "different function type"
        else ()
      val {Tyop,Args,...} = Type.dest_thy_typeid function_type
      val {Thy,Name} = KernelSig.name_of_id Tyop
      val {Thy=expected_thy,Name=expected_name} =
        KernelSig.name_of_id fun_name
      val _ = if String.size Thy=String.size expected_thy andalso
          String.size Name=String.size expected_name andalso
          String.size expected_thy<=4 andalso
          String.size expected_name<=4 andalso Tyop=fun_name then () else
        raise ERR "owned_application" "different function declaration"
      val _ = case Args of [domain,range] =>
          if boolean_leaf domain andalso boolean_leaf range andalso
              boolean_leaf argument_type then () else
            raise ERR "owned_application" "different Boolean child type"
        | _ => raise ERR "owned_application" "different function type"
      (* All local result/ref/record publication administration, native
         constructor work and same-root closure precede actual mk_comb. *)
      val _ = R.scope_meter_charge meter 152
      val original = Term.mk_comb(function,argument)
      val birth = OwnedApplicationBirth
        {storage=storage,original=original,function=function,
         argument=argument,limits=limits,usage=usage,argument_type=ref NONE,
         argument_source=ref NONE,application_source=ref NONE}
    in {graph=graph,root=root,storage=storage,original=original,birth=birth}
    end

  fun begin_owned_application_import_context storage caller birth =
    let
      val retained = owned_application_birth_for birth
      val FixedStorage held = storage
      val meter = #meter held
      val _ = R.scope_meter_charge meter 128
      val context as OriginalImportContext saved =
        begin_original_import_context storage caller
          {limits= #limits retained,originals=[#original retained]}
      (* This context is newly local and has never escaped. Carry the
         actual birth reservation; no published counter/context is reset. *)
      val _ = R.scope_meter_charge meter 32
      val _ = #usage saved := #usage retained
    in context end

  fun prepare_owned_application_function storage caller context birth =
    prepare_function_child storage caller context (fn saved => fn meter =>
      let
        val retained = owned_application_birth_for birth
        val _ = R.scope_meter_charge meter 128
        val _ = case !(#remaining saved) of _::_ => ()
          | [] => raise ERR "owned_application" "no current original"
      in #function retained end)

  (* Consume only the two genuine constructor-captured raw children.
     Functional child proof is private; argument preparation below is a
     real Type witness only, not an original Source or completed Hyp. *)
  fun prepare_owned_application_children storage caller context birth =
    let
      val retained = owned_application_birth_for birth
      val _ = prepare_owned_application_function storage caller context birth
      val saved = original_import_context_for context
      val FixedStorage held = storage
      val meter = #meter held
      val _ = R.scope_meter_charge meter 128
    in case !(#argument_type retained) of SOME _ => () | NONE =>
      let
        val usage = reserve_ordered_extra_native meter (#limits saved)
          (!(#usage saved)) 106
        val _ = R.scope_meter_charge meter 16
        val _ = #usage saved := usage
        val _ = R.scope_meter_charge meter 106
        val argument = #argument retained
        val ty = Term.type_of argument
        val id = observe_ordered_native_type storage caller context ty
        val _ = #argument_type retained := SOME (ty,id)
      in () end
    end

  (* These private geometry updates describe actual issued equality payloads.
     Input/output policies constrain each operand/result; telemetry retains
     all occurrences. No used counter is reset to a capacity. *)
  fun reserve_owned_application_source meter
      (limits:first_boolean_variable_limits) (used:original_import_usage)
      application =
    let
      val _ = R.scope_meter_charge meter 256
      val next : original_import_usage =
        {construction_import= #construction_import used+
            (if application then 3 else 1),
         construction_literal= #construction_literal used+
            (if application then 0 else 1),
         construction_binder= #construction_binder used,
         recipe_template= #recipe_template used,
         recipe_index= #recipe_index used,recipe_operand= #recipe_operand used,
         recipe_token= #recipe_token used,
         semantic_input= #semantic_input used+(if application then 128 else 1),
         semantic_output= #semantic_output used+(if application then 95 else
           11),
         semantic_template= #semantic_template used+
            (if application then 95 else 11),
         native_input= #native_input used+(if application then 128 else 1),
         native_output= #native_output used+(if application then 95 else 11),
         native_template= #native_template used+(if application then 95 else
           11),
         native_import= #native_import used+(if application then 45 else 5),
         type_work= #type_work used+(if application then 16096 else 1424)}
      val construction = #construction_limits limits
      val recipes = #recipe_limits construction
      val semantic = #semantic_limits limits
      val native = #native_limits limits
      val ns = #semantic_limits native
      val allows = SmtReplayResourcePolicy.allows
      val input : IntInf.int = if application then 21 else 1
      val output : IntInf.int = if application then 19 else 11
      val _ = if
          allows (#import_limit construction) (#construction_import next)
          andalso allows (#literal_limit construction)
            (#construction_literal next)
          andalso allows (#binder_limit construction)
            (#construction_binder next)
          andalso allows (#template_limit recipes) (#recipe_template next)
          andalso allows (#index_limit recipes) (#recipe_index next)
          andalso allows (#operand_limit recipes) (#recipe_operand next)
          andalso allows (#token_limit recipes) (#recipe_token next)
          andalso allows (#input_limit semantic) input
          andalso allows (#output_limit semantic) output
          andalso allows (#template_limit semantic) (#semantic_template next)
          andalso allows (#input_limit ns) input
          andalso allows (#output_limit ns) output
          andalso allows (#template_limit ns) (#native_template next)
          andalso allows (#import_limit native) (#native_import next)
          andalso allows (#type_work_limit native) (#type_work next)
        then () else
          raise ERR "owned_application_source"
            "cumulative original policy exhausted"
    in next end

  fun owned_application_extra_native meter (OriginalImportContext saved) amount
    =
    let val next = reserve_ordered_extra_native meter (#limits saved)
          (!(#usage saved)) amount
        val _ = R.scope_meter_charge meter 16
        val _ = #usage saved := next
    in R.scope_meter_charge meter amount end

  fun prepare_owned_application_argument_source storage caller context birth =
    let
      val retained = owned_application_birth_for birth
      val saved = original_import_context_for context
      val FixedStorage held = storage
      val graph = #graph held
      val meter = #meter held
      val paid = #paid saved
      val _ = R.scope_meter_charge meter 192
    in case !(#argument_source retained) of SOME _ => () | NONE =>
      let
        val original = #argument retained
        val (ty,type_id) = case !(#argument_type retained) of SOME pair => pair
          | NONE => raise ERR "owned_application_source"
            "argument Type is not prepared"
        val next_usage = reserve_owned_application_source meter
          (#limits saved) (!(#usage saved)) false
        val _ = R.scope_meter_charge meter 16
        val _ = #usage saved := next_usage
        val _ = R.scope_meter_charge meter 1424
        val _ = owned_application_extra_native meter context 8
        val is_variable = Term.is_var original
        val _ = owned_application_extra_native meter context
          (if is_variable then 64 else 128)
        val (key,view,name,code) = if is_variable then
            let val (text,_) = Term.dest_var original
                val _ = R.scope_meter_charge meter 32
                val length = String.size text
                fun hash i value =
                  (R.scope_meter_charge meter 8;
                   if i=length then value else
                     (R.scope_meter_charge meter 16;
                      hash (i+1) (Word.+(Word.*(value,0w33),
                        Word.fromInt(Char.ord(String.sub(text,i)))))))
                val value = hash 0 0w17
            in (R.GraphVariable
                (scope_id caller,kind_id RigidSource,text,type_id),
                Variable(RigidSource,original),SOME text,value) end
          else
            let val {Name,...} = Term.dest_thy_constid original
                val _ = R.scope_meter_charge meter 32
            in (R.GraphConstant(Name,type_id),Constant Name,NONE,
                Word.fromInt(KernelSig.epoch_of Name)) end
        val _ = R.scope_meter_charge meter 640
        val first = !(#expected saved)
        val bucket = Word.toInt(Word.mod
          (Word.+(Word.*(0w37,code),code),Word.fromInt 4093))
        val old_bucket = Array.sub(#imports graph,bucket)
        val id = #next first
        val node = Node {id=id}
        val anchor : source option ref = ref NONE
        val fields : entry =
          {scope=caller,ty=ty,type_id=type_id,term=original,
           view=view,raw=SOME 1,inclusive=SOME 1,source=anchor,
           exact_raw=ref UnknownRaw}
        val keys = R.scope_put_graph_key meter (#keys first,key,node)
        val nodes = R.scope_put_int meter (#nodes first,id,fields)
        val reserved = case name of NONE => #reserved first
          | SOME text => R.scope_add_string meter (#reserved first,text)
        val revision = #revision first+1
        val next : paid_index_snapshot =
          {types= #types first,keys=keys,recent= #recent first,
           nodes=nodes,scopes= #scopes first,reserved=reserved,
           next=id+1,next_scope= #next_scope first,
           retirements= #retirements first,revision=revision}
        val _ = R.scope_meter_charge meter 272
        val theorem = Thm.REFL original
        val source : source = {node=node,original=original,bridge=theorem}
        val _ = anchor := SOME source
        val _ = #keys paid := keys
        val _ = #nodes graph := nodes
        val _ = #next graph := id+1
        val _ = #reserved graph := reserved
        val _ = Array.update(#imports graph,bucket,
          (original,scope_id caller,source,#exact_raw fields)::old_bucket)
        val _ = #validation_changes graph := revision
        val _ = #expected saved := next
        val _ = #argument_source retained := SOME (source,code)
      in () end
    end

  (* Reachable on every accepted fresh constructor birth. MK_COMB is never
     replaced by an unreachable branch or a dummy REFL-only completion. *)
  fun complete_owned_application_source storage caller context birth =
    let
      val retained = owned_application_birth_for birth
      val saved_at_entry = original_import_context_for context
      val FixedStorage initial_held = storage
      val initial_meter = #meter initial_held
      val _ = R.scope_meter_charge initial_meter 128
      (* Actual functional-child equality annotations21 (not the old
         prototype11 telemetry), Bool-child11, and App equality19. The
         largest single native operand/result is21. Fund this full actual
         payload gate before invoking either child proof programme. *)
      val semantic = #semantic_limits (#limits saved_at_entry)
      val native_semantic = #semantic_limits
        (#native_limits (#limits saved_at_entry))
      val allows = SmtReplayResourcePolicy.allows
      val _ = if allows (#input_limit semantic) 21 andalso
          allows (#output_limit semantic) 21 andalso
          allows (#template_limit semantic) 21 andalso
          allows (#input_limit native_semantic) 21 andalso
          allows (#output_limit native_semantic) 21 andalso
          allows (#template_limit native_semantic) 21 then () else
        raise ERR "owned_application_source" "native payload policy exhausted"
      val _ = prepare_owned_application_children storage caller context birth
      val _ = prepare_owned_application_argument_source storage caller context
        birth
      val saved = original_import_context_for context
      val FixedStorage held = storage
      val graph = #graph held
      val meter = #meter held
      val paid = #paid saved
      val _ = R.scope_meter_charge meter 256
    in case !(#application_source retained) of SOME _ => () | NONE =>
      let
        fun function_source rows =
          (R.scope_meter_charge meter 32;
           case rows of [] =>
               raise ERR "owned_application_source"
                 "missing private function Source"
           | OrderedFunctionChild {source,...}::rest =>
               if Portable.pointer_eq(#original source,#function retained) then
                 source
               else function_source rest)
        val function = function_source (!(#function_children saved))
        val (argument,argument_code) = case !(#argument_source retained) of
            SOME pair => pair
          | NONE => raise ERR "owned_application_source"
            "missing private argument Source"
        val first = !(#expected saved)
        val _ = R.scope_meter_charge meter 256
        fun own_fields (source:source) =
          let val Node {id,...} = #node source
          in case R.scope_lookup_int meter (#nodes first,id) of SOME fields =>
            fields
            | NONE => raise ERR "owned_application_source" "missing child node"
              end
        val function_fields = own_fields function
        val argument_type_id =
          case !(#argument_type retained) of SOME (_,id) => id
          | NONE => raise ERR "owned_application_source"
            "missing argument Type receipt"
        (* Hash ONLY the captured authenticated function leaf. Its actual
           byte stream is paid; no Term.hash/viewApplication is authority. *)
        val _ = R.scope_meter_charge meter 64
        val function_code = case #view function_fields of
            Variable(RigidSource,term) =>
              let val _ = owned_application_extra_native meter context 64
                  val (text,_) = Term.dest_var term
                  val length = String.size text
                  fun hash i value =
                    (R.scope_meter_charge meter 8;
                     if i=length then value else
                       (R.scope_meter_charge meter 16;
                        hash (i+1) (Word.+(Word.*(value,0w33),
                          Word.fromInt(Char.ord(String.sub(text,i)))))))
              in hash 0 0w17 end
          | Constant id =>
              (owned_application_extra_native meter context 8;
               Word.fromInt(KernelSig.epoch_of id))
          | _ => raise ERR "owned_application_source" "different function atom"
        val next_usage = reserve_owned_application_source meter
          (#limits saved) (!(#usage saved)) true
        val _ = R.scope_meter_charge meter 16
        val _ = #usage saved := next_usage
        (* All input/result native metadata and five actual theorem calls
           are prepaid NOW. No R debit/callback follows the first MK_COMB
           until the actual private node/key/source publication is closed. *)
        val _ = R.scope_meter_charge meter 16096
        val _ = R.scope_meter_charge meter 896
        val {Args,...} = Type.dest_thy_typeid(#ty function_fields)
        val range = case Args of [_,range] => range
          | _ => raise ERR "owned_application_source"
            "different sealed function Type"
        (* Captured constructor result already has exactly these canonical
           children, hence is the preconstructed canonical root as well as
           the actual original. No second mk_comb or native fee credit. *)
        val original = #original retained
        val code = Word.+(Word.+(Word.*(function_code,0w37),0w29),
          Word.*(0w17,argument_code))
        val bucket = Word.toInt(Word.mod
          (Word.+(Word.*(0w37,code),code),Word.fromInt 4093))
        val old_bucket = Array.sub(#imports graph,bucket)
        val key = R.GraphApplication
          (scope_id caller,node_id(#node function),node_id(#node argument))
        val id = #next first
        val node = Node {id=id}
        val anchor : source option ref = ref NONE
        val fields : entry =
          {scope=caller,ty=range,type_id=argument_type_id,term=original,
           view=Application(#node function,#node argument),
           raw=SOME 3,inclusive=SOME 3,source=anchor,
           exact_raw = ref UnknownRaw}
        val keys = R.scope_put_graph_key meter (#keys first,key,node)
        val nodes = R.scope_put_int meter (#nodes first,id,fields)
        val revision = #revision first+1
        val next : paid_index_snapshot =
          {types= #types first,keys=keys,recent= #recent first,
           nodes=nodes,scopes= #scopes first,reserved= #reserved first,
           next=id+1,next_scope= #next_scope first,
           retirements= #retirements first,revision=revision}
        val _ = R.scope_meter_charge meter 384
        (* Retained hash/bucket tuple is allocated only in this own store. *)
        val _ = R.scope_meter_charge meter 4
        val combined = Thm.MK_COMB(#bridge function,#bridge argument)
        val (left,right) = Term.dest_eq(Thm.concl combined)
        val raw_alignment = Thm.ALPHA original left
        val raw_combined = Thm.TRANS raw_alignment combined
        val canonical_alignment = Thm.ALPHA right original
        val theorem = Thm.TRANS raw_combined canonical_alignment
        val source : source = {node=node,original=original,bridge=theorem}
        val _ = anchor := SOME source
        val _ = #keys paid := keys
        val _ = #nodes graph := nodes
        val _ = #next graph := id+1
        val _ = Array.update(#imports graph,bucket,
          (original,scope_id caller,source,#exact_raw fields)::old_bucket)
        val _ = #validation_changes graph := revision
        val _ = #expected saved := next
        val _ = #application_source retained := SOME(source,code,bucket)
      in () end
    end

  (* Only a constructor-owned, already issued App Source may enter this
     completion. Occurrence and denial publish together: the old atomic
     denial can never observe an intermediate App goal witness. *)
  fun reserve_owned_application_denial meter
      (limits:first_boolean_variable_limits) (used:original_import_usage) =
    let
      val _ = R.scope_meter_charge meter 256
      val next : original_import_usage =
        {construction_import= #construction_import used+5,
         construction_literal= #construction_literal used+1,
         construction_binder= #construction_binder used,
         recipe_template= #recipe_template used,
         recipe_index= #recipe_index used,recipe_operand= #recipe_operand used,
         recipe_token= #recipe_token used,
         semantic_input= #semantic_input used+17,
         semantic_output= #semantic_output used+36,
         semantic_template= #semantic_template used+36,
         native_input= #native_input used+17,
         native_output= #native_output used+36,
         native_template= #native_template used+36,
         native_import= #native_import used+18,
         type_work= #type_work used+2504}
      val construction = #construction_limits limits
      val recipes = #recipe_limits construction
      val semantic = #semantic_limits limits
      val native = #native_limits limits
      val ns = #semantic_limits native
      val allows = SmtReplayResourcePolicy.allows
      val _ = if
          allows (#import_limit construction) (#construction_import next)
          andalso allows (#literal_limit construction)
            (#construction_literal next)
          andalso allows (#binder_limit construction)
            (#construction_binder next)
          andalso allows (#template_limit recipes) (#recipe_template next)
          andalso allows (#index_limit recipes) (#recipe_index next)
          andalso allows (#operand_limit recipes) (#recipe_operand next)
          andalso allows (#token_limit recipes) (#recipe_token next)
          andalso allows (#input_limit semantic) 9
          andalso allows (#output_limit semantic) 27
          andalso allows (#template_limit semantic) (#semantic_template next)
          andalso allows (#input_limit ns) 9
          andalso allows (#output_limit ns) 27
          andalso allows (#template_limit ns) (#native_template next)
          andalso allows (#import_limit native) (#native_import next)
          andalso allows (#type_work_limit native) (#type_work next)
        then () else raise ERR "owned_application_denial"
          "cumulative original policy exhausted"
    in next end

  fun complete_owned_application_denial storage caller context birth =
    let
      val retained = owned_application_birth_for birth
      val saved = original_import_context_for context
      val FixedStorage held = storage
      val graph = #graph held
      val meter = #meter held
      val paid = #paid saved
      val _ = R.scope_meter_charge meter 384
      (* Do not reserve any dummy child proof. The actual Source route is
         executed only if needed, with its own admitted native programmes. *)
      val _ = complete_owned_application_source storage caller context birth
      val (goal,goal_hash,goal_bucket) =
        case !(#application_source retained) of SOME triple => triple
        | NONE => raise ERR "owned_application_denial"
          "missing issued App Source"
      val first = !(#expected saved)
      val _ = R.scope_meter_charge meter 192
      val goal_fields = case R.scope_lookup_int meter
          (#nodes first,node_id(#node goal)) of SOME fields => fields
        | NONE => raise ERR "owned_application_denial"
          "missing issued App node"
      val admitted = reserve_owned_application_denial meter (#limits saved)
        (!(#usage saved))
      val _ = R.scope_meter_charge meter 16
      val _ = #usage saved := admitted
      (* 476 fixed metadata +500 constructor +1528 private REFL. The extra
         constructor104 pays App type_of132 instead of leaf28.
         Negation REFL type_of still follows only the builtin not rator. *)
      val _ = R.scope_meter_charge meter 2504
      val negation = boolSyntax.negation
      val {Name=neg_id,Ty=neg_ty,...} = Term.dest_thy_constid negation
      val {Tyop=fun_name,...} = Type.dest_thy_typeid neg_ty
      val _ = R.scope_meter_charge meter 1024
      val fun_id = case R.scope_lookup_graph_key meter
          (#types first,R.GraphTypeOperator(fun_name,[0,0])) of SOME id => id
        | NONE => raise ERR "owned_application_denial"
          "missing sealed function id"
      val not_key = R.GraphConstant(neg_id,fun_id)
      (* f itself may be not. Reuse its genuine semantic entry instead of
         requiring an empty registry or inventing a duplicate constant. *)
      val (not_node,not_term,not_fields,not_is_new) =
        case R.scope_lookup_graph_key meter (#keys first,not_key) of
            SOME node =>
              let val fields = case R.scope_lookup_int meter
                      (#nodes first,node_id node) of SOME fields => fields
                    | NONE => raise ERR "owned_application_denial"
                        "missing existing negation node"
              in (node,#term fields,fields,false) end
          | NONE =>
              let val node = Node {id= #next first}
                  val fields : entry =
                    {scope=caller,ty=neg_ty,type_id=fun_id,term=negation,
                     view=Constant neg_id,raw=SOME 1,inclusive=SOME 1,
                     source=ref NONE, exact_raw = ref UnknownRaw}
              in (node,negation,fields,true) end
      val denial_term = Term.mk_comb(not_term,#original retained)
      val not_hash = Word.fromInt(KernelSig.epoch_of neg_id)
      val code = Word.+(Word.+(Word.*(not_hash,0w37),0w29),
        Word.*(0w17,goal_hash))
      val bucket = Word.toInt(Word.mod
        (Word.+(Word.*(0w37,code),code),Word.fromInt 4093))
      val old_bucket = Array.sub(#imports graph,bucket)
      val app_id = #next first+(if not_is_new then 1 else 0)
      val app_node = Node {id=app_id}
      val app_key = R.GraphApplication
        (scope_id caller,node_id not_node,node_id(#node goal))
      val anchor : source option ref = ref NONE
      val fields : entry =
        {scope=caller,ty= #ty goal_fields,type_id=0,term=denial_term,
         view=Application(not_node,#node goal),raw=SOME 5,
         inclusive=SOME 5,source=anchor, exact_raw = ref UnknownRaw}
      val keys = R.scope_put_graph_key meter
        ((if not_is_new then R.scope_put_graph_key meter
            (#keys first,not_key,not_node) else #keys first),app_key,app_node)
      val nodes = R.scope_put_int meter
        ((if not_is_new then R.scope_put_int meter
            (#nodes first,node_id not_node,not_fields) else #nodes first),
         app_id,fields)
      val revision = #revision first+1
      val next : paid_index_snapshot =
        {types= #types first,keys=keys,recent= #recent first,nodes=nodes,
         scopes= #scopes first,reserved= #reserved first,next=app_id+1,
         next_scope= #next_scope first,retirements= #retirements first,
         revision=revision}
      val _ = R.scope_meter_charge meter 512
      (* Every native/metadata/R programme and own store is funded before
         REFL. No postproof debit/callback occurs before OWN publication. *)
      val theorem = Thm.REFL denial_term
      val source : source =
        {node=app_node,original=denial_term,bridge=theorem}
      val _ = anchor := SOME source
      val _ = #keys paid := keys
      val _ = #nodes graph := nodes
      val _ = #next graph := app_id+1
      val _ = Array.update(#imports graph,bucket,
        (denial_term,scope_id caller,source,#exact_raw fields)::old_bucket)
      val _ = #validation_changes graph := revision
      val _ = #expected saved := next
      val _ = #goal_witness saved := SOME(goal,goal_hash)
      val _ = #source_rows saved := [(goal,goal_bucket)]
      val _ = #sources saved := [goal]
      val _ = #remaining saved := []
      val _ = #completed saved := 1
      val _ = #denial_bucket saved := SOME bucket
      val _ = #denial_source saved := SOME source
      val _ = #denial_complete saved := true
    in () end

  (* Issued only from a completed, private captured programme. A may retain
     this token, but no caller flag/Source/hash can construct or replace it. *)
  datatype owned_application_completion = OwnedApplicationCompletion of
    {goal:source,denied:source,revision:IntInf.int,function:Term.term,
     argument:Term.term}

  fun classified_original_source_preparation_data storage caller context =
    let
      val data = original_source_preparation_data storage caller context
      val OriginalImportContext saved = context
      val FixedStorage held = storage
      val graph = #graph held
      val meter = #meter held
      val first = !(#expected saved)
      val _ = R.scope_meter_charge meter 64
      val goal = case #originals data of (source,_)::_ => source
        | [] => raise ERR "owned_application_completion" "missing issued goal"
      fun fields node =
        let val Node {id,...} = node
        in case R.scope_lookup_int meter (#nodes first,id) of SOME fields =>
          fields
          | NONE => raise ERR "owned_application_completion"
            "missing issued node"
        end
      val goal_fields = fields (#node goal)
      val completion = case #view goal_fields of
          Variable _ => NONE
        | Constant _ => NONE
        | Application(function_node,argument_node) =>
          let
            val _ = R.scope_meter_charge meter 384
            val function_fields = fields function_node
            val argument_fields = fields argument_node
          in SOME (OwnedApplicationCompletion
            {goal=goal,denied= #1 (#denied data),revision= #revision data,
             function= #term function_fields,argument= #term argument_fields})
               end
        | _ => raise ERR "owned_application_completion"
          "unsupported issued programme"
    in {originals= #originals data,denied= #denied data,
      revision= #revision data,application=completion} end

  fun reserve_owned_application_finaliser meter
      (limits:first_boolean_variable_limits) (used:original_import_usage)
      denied_present =
    let
      val _ = R.scope_meter_charge meter 256
      val hypotheses : IntInf.int = if denied_present then 1 else 0
      val native_work : IntInf.int =
        5627+512*(hypotheses+1)+(if denied_present then 2560 else 0)
      val next : original_import_usage =
        {construction_import= #construction_import used,
         construction_literal= #construction_literal used,
         construction_binder= #construction_binder used,
         recipe_template= #recipe_template used,
         recipe_index= #recipe_index used,recipe_operand= #recipe_operand used,
         recipe_token= #recipe_token used,
         semantic_input= #semantic_input used+49+9*hypotheses,
         semantic_output= #semantic_output used+29,
         semantic_template= #semantic_template used+38,
         native_input= #native_input used+49+9*hypotheses,
         native_output= #native_output used+29,
         native_template= #native_template used+38,
         native_import= #native_import used+20,
         type_work= #type_work used+native_work}
      val construction = #construction_limits limits
      val recipes = #recipe_limits construction
      val semantic = #semantic_limits limits
      val native = #native_limits limits
      val ns = #semantic_limits native
      val allows = SmtReplayResourcePolicy.allows
      val admitted =
        allows (#import_limit construction) (#construction_import next)
        andalso allows (#literal_limit construction) (#construction_literal
          next)
        andalso allows (#binder_limit construction) (#construction_binder next)
        andalso allows (#template_limit recipes) (#recipe_template next)
        andalso allows (#index_limit recipes) (#recipe_index next)
        andalso allows (#operand_limit recipes) (#recipe_operand next)
        andalso allows (#token_limit recipes) (#recipe_token next)
        andalso allows (#input_limit semantic) 19
        andalso allows (#output_limit semantic) 19
        andalso allows (#template_limit semantic) (#semantic_template next)
        andalso allows (#input_limit ns) 19
        andalso allows (#output_limit ns) 19
        andalso allows (#template_limit ns) (#native_template next)
        andalso allows (#import_limit native) (#native_import next)
        andalso allows (#type_work_limit native) (#type_work next)
    in if admitted then (next,native_work) else
      raise ERR "owned_application_finalise"
        "cumulative original policy exhausted"
    end

  fun finalise_owned_application_goal storage caller context
      (OwnedApplicationCompletion retained) raw_false =
    let
      val saved = original_import_context_for context
      val FixedStorage held = storage
      val meter = #meter held
      val _ = R.scope_meter_charge meter 256
      val goal = #goal retained
      val denied = #denied retained
      val _ = R.scope_meter_charge meter 32
      val hypotheses = Thm.hypset raw_false
      val count = IntInf.fromInt(HOLset.numItems hypotheses)
      (* No ordinary assumptions exist on this constructor route. More
         than one distinct hypothesis cannot be a permitted private set. *)
      val _ = if count<=1 then () else raise ERR "owned_application_finalise"
        "hypothesis is not the owned denial"
      val _ = R.scope_meter_charge meter (256+256*count)
      val terms = HOLset.listItems hypotheses
      val _ = R.scope_meter_charge meter 32
      val denied_present = case terms of [] => false | [term] =>
          if Portable.pointer_eq(term,#original denied) then true else
            raise ERR "owned_application_finalise"
              "hypothesis is not the owned denial"
        | _ => raise ERR "owned_application_finalise"
          "hypothesis is not the owned denial"
      fun fixed expected candidate =
        let
          val _ = R.scope_meter_charge meter 16
          val size = String.size expected
          fun bytes index =
            (R.scope_meter_charge meter 8;
             if index=size then true else
               (R.scope_meter_charge meter 8;
                String.sub(candidate,index)=String.sub(expected,index)
                andalso bytes(index+1)))
        in String.size candidate=size andalso bytes 0 end
      val _ = R.scope_meter_charge meter 128
      val conclusion = Thm.concl raw_false
      val genuine_false = Portable.pointer_eq(conclusion,boolSyntax.F) orelse
        (Term.is_const conclusion andalso
         let
           val {Name=id,...} = Term.dest_thy_constid conclusion
           val {Thy,Name} = KernelSig.name_of_id id
         in fixed "bool" Thy andalso fixed "F" Name andalso
            Term.same_const conclusion boolSyntax.F end)
      val _ = if genuine_false then () else
        raise ERR "owned_application_finalise" "replay did not prove F"
      val _ = R.scope_meter_charge meter 32
      val tag = Thm.tag raw_false
      (* Public dest_tag traverses axioms: only its genuinely empty case
         is permitted. Oracles use their actual paid head/byte stream. *)
      val _ = case Tag.axioms_of tag of [] => () | _::_ =>
        raise ERR "owned_application_finalise" "unexpected replay tags"
      val _ = R.scope_meter_charge meter 32
      val (oracles,_) = Tag.dest_tag tag
      fun allowed names =
        (R.scope_meter_charge meter 16;
         case names of [] => true
         | name::rest =>
             (R.scope_meter_charge meter 16;
              fixed "DISK_THM" name andalso allowed rest))
      val _ = if allowed oracles then () else
        raise ERR "owned_application_finalise" "unexpected replay tags"
      val (admitted,native_work) = reserve_owned_application_finaliser meter
        (#limits saved) (!(#usage saved)) denied_present
      val _ = R.scope_meter_charge meter 16
      val _ = #usage saved := admitted
      val _ = R.scope_meter_charge meter (native_work+128)
      (* Genuine App-specific native programme; old atomic entry remains
         independently fenced. No debit/callback between these rules. *)
      val canonical = Thm.CCONTR (#original goal) raw_false
      val symmetric = Thm.SYM (#bridge goal)
      val result = Thm.EQ_MP symmetric canonical
    in result end

end
