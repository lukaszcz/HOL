(* Fixed numeric PURE context: no Source or antecedent assumptions. *)
structure SmtLib_FixedNumericSimple :> SmtLib_FixedNumericSimple =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure P = SmtReplayProof
  structure A = SmtReplayFocusAdmission
  structure F = SmtReplayOwnedScopeReceipt
  structure K = SmtLib_GraphNumericCanonical
  structure M = SmtLib_GraphNumericRuleMatch
  structure Conditional = SmtLib_GraphNumericConditional
  structure T = SmtLib_CompactCarrierScheduler
  structure C = SmtReplayCanonGraph
  structure D = SmtReplayOwnedTransport
  structure Core = SmtReplayOwnedLargeProofCore
  structure Lambda = SmtReplayOwnedRealizedLambda
  val _ = SmtLib_GraphNumericRuleMatch.begin_canonical
  val _ = SmtLib_GraphNumericConditional.conversion_for
  val _ = SmtReplayFocusAdmission.initial_condition
  val _ = SmtLib_CompactCarrierScheduler.aux_target_for
  val _ = SmtLib_CompactCarrierScheduler.normalization_ordinal
  val _ = SmtReplayGraph.discover_compact_selected_partial
  val _ = SmtReplayGraph.record_opened_type_projection
  val ERR = Feedback.mk_HOL_ERR "SmtLib_FixedNumericSimple"
  (* Workers shared by the int owner below and the PolicySimple* owner.
     Each takes the operations that differ (Work payer, int or policy
     receipt calls, labels) as arguments, so a caller keeps its own
     calls, order and diagnostics. *)
  type ('a,'l) described = {node:G.node,child:G.closure_child,scope:G.scope,
    frame:F.receipt,admission:'a,source_limit:'l,category:A.category}
  fun protect_with close owner action = action () handle primary =>
    (close owner;raise primary)
  (* The actual-source record that admission and receipt calls take. *)
  fun expected_with graph sources work scope =
    {graph=graph,scope=scope,sources=sources,work=work}
  fun action_with work spend operation =
    W.with_step work (fn () => operation spend)
  fun identity_with graph (d:('x,'y) described) action =
    action (fn observe => C.graph_identity graph (#scope d)
      {observe=observe} (#node d))
  fun join_with joined source left right = case (left,right) of
      (NONE,_) => right
    | (_,NONE) => left
    | (SOME l,SOME r) => SOME (joined source l r)
  (* The exact public PURE_ss clause scan of the int begin and of the
     policy net build: scalar-only patterns, the permutation test, net
     insertion in foldr order, and the recorded discovery heads. *)
  fun fixed_net graph root {label,lambda,schematic,free_var,step,pattern,
      original,maximum} schemas =
    let
      fun nonscalar ty = Type.is_vartype ty orelse
        (case Type.dest_thy_type ty of
           {Thy="min",Tyop="fun",...} => true | _ => false)
      fun scan term =
        (step ();if Term.is_comb term then
           let val (f,x) = Term.dest_comb term in scan f;scan x end
         else if Term.is_abs term then raise ERR label lambda
         else if Term.is_var term then
           (if nonscalar (Term.type_of term) then raise ERR label schematic
            else ())
         else ())
      fun vperm (l,r) =
        (step ();case (Term.dest_term l,Term.dest_term r) of
           (Term.VAR (_,a),Term.VAR (_,b)) => Type.compare (a,b)=EQUAL
         | (Term.LAMB (_,a),Term.LAMB (_,b)) => vperm (a,b)
         | (Term.COMB (a,b),Term.COMB (c,d)) =>
             vperm (a,c) andalso vperm (b,d)
         | _ => Term.aconv l r)
      fun row schema =
        let val {left,right} = pattern schema
            val _ = scan left
            val _ = List.app (fn variable =>
              let val _ = step () val ty = Term.type_of variable
              in if nonscalar ty then raise ERR label free_var else () end)
              (Term.free_vars (Thm.concl (original schema)))
            val perm = vperm (left,right) andalso
              HOLset.equal (Term.FVL [left] Term.empty_tmset,
                Term.FVL [right] Term.empty_tmset)
            val (head,_) = HolKernel.strip_comb left
            val {Thy,Name,...} = Term.dest_thy_const head
            val _ = step ()
            val constant = G.constant graph root head
        in (schema,left,perm,(Thy,Name),constant) end
      val rows = List.map row schemas
      val net = List.foldr (fn ((schema,left,perm,_,_),net) =>
        (step ();Ho_Net.enter ([],left,(schema,perm)) net))
        Ho_Net.empty rows
      val selected = G.record_discovery_heads graph
        {heads=List.map (fn (_,_,_,_,node) => node) rows,
         maximum=maximum,step=step}
    in (net,List.map (fn (_,_,_,head,_) => head) rows,selected) end
  (* The candidate gate of both owners: the constant head of the target
     spine (one observation per visited node) must be a fixed-net head,
     else no net lookup runs and the result is []. On a head the owner's
     [charge] (its size admission and Work debit) runs first, then the
     net walk, which observes once. *)
  fun candidates_with graph action (d:('a,'l) described) heads net charge =
    let fun head observe child =
          let val _ = observe ()
              val n = G.closure_child_node graph (#scope d) child
          in case G.view graph n of G.Application _ =>
               head observe (#1 (G.closure_application_children
                 graph (#scope d) child))
             | G.Constant id =>
                 let val {Thy,Name} = KernelSig.name_of_id id
                 in SOME (Thy,Name) end
             | _ => NONE end
    in action (fn observe =>
      case head observe (#child d) of NONE => []
      | SOME name => if not (List.exists (fn key => key=name) heads)
          then [] else
          let val _ = charge ()
              val answer = Ho_Net.lookup (G.representative graph (#node d))
                net
              val _ = observe ()
          in answer end) end
  (* The memoised pairwise walk of both owners' same: [leaf] decides two
     non-application children. *)
  fun same_tree observe graph scope leaf left right =
    let val memo = ref ([] : (G.node * G.node * bool) list)
        fun lookup x y [] = NONE
          | lookup x y ((a,b,v)::rest) =
              (observe ();if x=a andalso y=b then SOME v
                else lookup x y rest)
        fun compare left right =
          let val _ = observe ()
              val a = G.closure_child_node graph scope left
              val b = G.closure_child_node graph scope right
          in if a=b then true else
            case lookup a b (!memo) of SOME value => value
            | NONE =>
              let val result = if G.type_id graph a<>G.type_id graph b
                    then false else case (G.view graph a,G.view graph b) of
                      (G.Application _,G.Application _) =>
                        let val (f,x) = G.closure_application_children
                              graph scope left
                            val (g,y) = G.closure_application_children
                              graph scope right
                        in compare f g andalso compare x y end
                    | (G.Application _,_) => false
                    | (_,G.Application _) => false
                    | _ => leaf left right
                  val _ = observe ()
                  val _ = memo := (a,b,result):: !memo
              in result end
          end
    in compare left right end
  (* Cond_rewr's exact AC order, with nominal visits/name/type work
     debited at the actual comparison sites. No policy or proof callback.
     [text] pays for a string; [one],[add],[compare] are the size
     arithmetic of the caller's Work (int or IntInf). *)
  fun ac_order_with observe text {one,add,compare=num_compare} pair =
    let fun weight ty =
          (observe ();if Type.is_vartype ty then
             (text (Type.dest_vartype ty);()) else
           let val {Thy,Tyop,Args} = Type.dest_thy_type ty
           in text Thy;text Tyop;List.app weight Args end)
        fun type_order (a,b) = (weight a;weight b;Type.compare (a,b))
        fun size term = (observe ();case Term.dest_term term of
            Term.LAMB (_,body) => add (one,size body)
          | Term.COMB (f,x) => add (size f,size x) | _ => one)
        fun env_find env term = case env of [] => NONE
          | (key,value)::rest =>
              (observe ();if Term.aconv key term then SOME value
                else env_find rest term)
        fun dest_head env term = (observe ();case Term.dest_term term of
            Term.VAR (name,ty) =>
              (case env_find env term of NONE => (((name,""),0),ty)
              | SOME n => ((("",""),~n),Type.alpha))
          | Term.CONST {Name,Thy,Ty} => (((Name,Thy),1),Ty)
          | Term.LAMB (v,_) => ((("",""),2),Term.type_of v)
          | Term.COMB _ => raise ERR "ac_order" "unstripped application head")
        fun name_order (a,b) = (observe ();text a;text b;String.compare (a,b))
        fun heads (e1,e2) (a,b) =
          let val (((an,at),ak),aty) = dest_head e1 a
              val (((bn,bt),bk),bty) = dest_head e2 b
          in case name_order (an,bn) of EQUAL =>
               (case name_order (at,bt) of EQUAL =>
                  (case Int.compare (ak,bk) of EQUAL => type_order (aty,bty)
                    | other => other) | other => other)
             | other => other end
        fun compare n (e1,e2) (a,b) =
          (observe ();case num_compare (size a,size b) of EQUAL =>
             if Term.is_abs a then
               if Term.is_abs b then
                 let val (av,ab) = Term.dest_abs a
                     val (bv,bb) = Term.dest_abs b
                 in case type_order (Term.type_of av,Term.type_of bv) of
                     EQUAL => compare (n+1) ((av,n)::e1,(bv,n)::e2) (ab,bb)
                   | other => other end else GREATER
             else if Term.is_abs b then LESS else
               let val (ah,aa) = HolKernel.strip_comb a
                   val (bh,ba) = HolKernel.strip_comb b
                   fun args ([],[]) = EQUAL
                     | args ([],_) = LESS | args (_,[]) = GREATER
                     | args (x::xs,y::ys) =
                         (case compare n (e1,e2) (x,y) of EQUAL =>
                           args (xs,ys) | other => other)
               in case heads (e1,e2) (ah,bh) of EQUAL =>
                    (case Int.compare (length aa,length ba) of EQUAL =>
                      args (aa,ba) | other => other) | other => other end
           | other => other)
    in compare 0 ([],[]) pair end
  (* The projection of an opened selected source, shared by both
     discover bodies: it pays the exact alpha-equality, primitive
     projection and annotation Work through [spend] and returns the
     cached Types, the source bridge theorem and the target root. *)
  fun opened_projection graph scope {node,view,target,raw:IntInf.int,
      inc:IntInf.int,output,cap,ceiling,spend} =
    let
      val _ = if 3+2*raw<=IntInf.fromInt output andalso
          3+2*inc<=IntInf.fromInt output andalso
          3+2*raw<=IntInf.fromInt cap andalso
          3+2*inc<=IntInf.fromInt cap then () else
        raise ERR "discover" "alpha equality exceeds quota"
      val types = ref ([] : Type.hol_type list)
      fun step () = spend 1
      fun weight ty : IntInf.int =
        (step ();if Type.is_vartype ty then
           (spend (IntInf.fromInt (String.size (Type.dest_vartype ty)));1)
         else let val {Thy,Tyop,Args}=Type.dest_thy_type ty
                  val _ = spend (IntInf.fromInt (String.size Thy)+
                    IntInf.fromInt (String.size Tyop))
              in List.foldl (fn (t,n) => n+weight t) 1 Args end)
      (* Primitive projection provenance belongs to the exact
         original opaque object, not a fake no-op profile. Its
         future capture is planned from the genuine rich path.
         Cached type incidences precede all raw Term getters. *)
      val rich=G.closure_root graph scope target
      fun cached_types child =
        let val _ = step ()
            val n=G.closure_child_node graph scope child
            val ty=G.type_of graph n
            val own=weight ty val _ = types := ty:: !types
        in case G.view graph n of G.Application _ =>
             let val (f,x)=G.closure_application_children graph scope child
             in own+cached_types f+cached_types x end
           | G.AdmittedBinder _ =>
             let val held=G.closure_child_binder graph scope child
                 val data=G.binder_closure_data graph scope held
                 val bt=G.type_of graph (#binder data)
                 val bw=weight bt val _ = types := bt:: !types
                 val body=G.binder_closure_body graph scope held
             in own+bw+cached_types body end
           | G.OpaqueRetained => raise ERR "discover"
               "rich projection has no complete type portfolio"
           | _ => own
        end
      val cached_ann=cached_types rich
      val _ = if cached_ann<=ceiling then spend cached_ann
        else raise ERR "discover"
          "projected annotation portfolio exceeds original Work"
      (* EXACT record_opened_type_projection spend grammar:
         initial representative=1; App=3+operator;
         Binder=6+body; Atom=5. collect pays one per actual
         incoming incidence, skipping descendants on an ID hit. *)
      fun path_visits child : IntInf.int =
        let val _ = step ()
            val n=G.closure_child_node graph scope child
        in case G.view graph n of G.Application _ =>
             3+path_visits (#1 (G.closure_application_children
               graph scope child))
           | G.AdmittedBinder _ =>
             6+path_visits (G.binder_closure_body graph scope
               (G.closure_child_binder graph scope child))
           | G.OpaqueRetained => raise ERR "discover"
               "projection path cannot use an opaque rich node"
           | _ => 5
        end
      val seen=ref ([] : G.node list)
      fun collected child : IntInf.int =
        let val _ = step ()
            val n=G.closure_child_node graph scope child
            fun present [] = false
              | present (held::rest) =
                  (step ();n=held orelse present rest)
        in if present (!seen) then 1 else
          (seen := n:: !seen;
           case G.view graph n of G.Application _ =>
             let val (f,x)=G.closure_application_children graph scope child
             in 1+collected f+collected x end
           | G.AdmittedBinder _ =>
             1+collected (G.binder_closure_body graph scope
               (G.closure_child_binder graph scope child))
           | _ => 1)
        end
      (* This scan is rooted at this exact opaque original, so
         PartialFull's whole ready_root IS its rich annotation.
         The second rich collect is one hit; old opaque is one. *)
      val projection_visits=1+path_visits rich+collected rich+2
      val _ = if projection_visits<=ceiling then spend projection_visits
        else raise ERR "discover"
          "primitive projection capture exceeds original Work"
      val alpha=G.carrier_alpha_for graph scope cap
        {original=node,source=view}
      val _ = G.record_opened_type_projection graph scope
        (IntInf.toInt projection_visits) alpha
      fun measure term :
          IntInf.int * IntInf.int * IntInf.int =
        let val _ = step ()
            val ty=Term.type_of term
            val ann=weight ty val _ = types := ty:: !types
        in if Term.is_comb term then
             let val (f,x)=Term.dest_comb term
                 val (a,b,c)=measure f val (e,h,j)=measure x
             in (1+a+e,1+b+h,ann+c+j) end
           else if Term.is_abs term then
             let val (v,b)=Term.dest_abs term
                 val bt=Term.type_of v
                 val bw=weight bt val _ = types := bt:: !types
                 val (a,c,e)=measure b
             in (1+a,2+c,ann+bw+e) end
           else (1,1,ann)
        end
      val proof= #bridge (view:G.source)
      val (er,ei,ea)=measure (Thm.concl proof)
      val term=G.representative graph target
      val (tr,ti,ta)=measure term
      val (tr2,ti2,ta2)=measure term
      val (eq_partial,_)=Term.dest_comb (Thm.concl proof)
      val (eq_head,_)=Term.dest_comb eq_partial
      val header_types=List.map Term.type_of
        [Thm.concl proof,eq_partial,eq_head]
      val header=List.foldl (fn (ty,n) => n+weight ty) 0
        header_types
      val rr=3+tr+tr2 val ri=3+ti+ti2
      val ra=header+ta+ta2
      val amount=er+ei+ea+rr+ri+ra
      val _ = if ea<=ceiling andalso ra<=ceiling andalso amount<=ceiling
        then () else raise ERR "discover" "alpha metadata exceeds Work"
      val _ = spend amount
      val _ = types := header_types @ !types
      val target_child=G.closure_root graph scope target
    in {types=types,proof=proof,target_child=target_child} end
  type ('f,'p) outcome_of =
    {target:'f,recipe:C.graph_conversion,proof:'p}
  type ('l,'o) memo_row = {node:G.node,scope:G.scope,category:A.category,
    limit:'l,stack:(G.node * G.scope) list,result:'o option}
  type ('f,'a,'l,'p) normalize_ops =
    {work:W.portfolio,graph:G.graph,spend:unit -> unit,
     describe:'f -> ('a,'l) described,capture:F.receipt -> 'a -> 'f,
     identity:'f -> C.graph_conversion,same:'f -> 'f -> bool,
     seal:'f -> C.graph_conversion -> ('f,'p) outcome_of,
     joined:'f -> ('f,'p) outcome_of -> ('f,'p) outcome_of ->
       ('f,'p) outcome_of,
     reuse:('a,'l) described -> ('f,'p) outcome_of -> ('f,'p) outcome_of,
     application_children:G.scope -> 'a -> 'a * 'a,
     body_frame:F.receipt -> G.closure_child -> F.receipt,
     binder_body:G.scope -> 'a -> 'a,
     discover:'f -> ('f,'p) outcome_of option,
     lift:'f -> ('f,'p) outcome_of -> ('f,'p) outcome_of}
  fun is_true_with graph (d:('x,'y) described) action =
    action (fn observe =>
      (observe ();case G.view graph (#node d) of G.Constant id =>
        KernelSig.id_compare
          (id,#Name (Term.dest_thy_constid boolSyntax.T))=EQUAL
       | _ => false))
  (* The memoised fixed-point recursion of both owners. [rewrite] is the
     owner's one-focus rewrite step; it receives this recursion's simplify
     for the conditions it must prove. Everything else is reached through
     [ops], so each owner keeps its own receipts, Work payer and order. *)
  fun normalize_with (ops:('f,'a,''l,'p) normalize_ops) rewrite source =
    let
      val {work,graph,spend,describe,capture,identity,same,seal,joined,
           reuse,application_children,body_frame,binder_body,discover,
           lift} = ops
      val join = join_with joined
      fun action operation = action_with work spend operation
      fun simplify memo stack focus =
        let val d = describe focus
            val stack_key = action (fn observe =>
              List.map (fn held =>
                let val _ = observe () val data = describe held
                in (#node data,#scope data) end) stack)
            fun stack_equal observe ([],[]) = true
              | stack_equal observe ((a,s)::xs,(b,t)::ys) =
                  (observe ();a=b andalso s=t andalso
                    stack_equal observe (xs,ys))
              | stack_equal _ _ = false
            val cached = action (fn observe =>
              let fun find [] = NONE
                    | find ({node,scope,category,limit,stack=held,
                             result}::rest) =
                        (observe ();if node= #node d andalso
                           scope= #scope d andalso category= #category d
                           andalso limit= #source_limit d andalso
                           stack_equal observe (held,stack_key)
                         then SOME result else find rest)
              in find (!memo) end)
        in case cached of SOME NONE => NONE
          | SOME (SOME old) => SOME (reuse d old)
          | NONE =>
            let val result = fresh memo stack focus
                val _ = action (fn observe =>
                  (observe ();memo := {node= #node d,scope= #scope d,
                    category= #category d,limit= #source_limit d,
                    stack=stack_key,result=result}:: !memo))
            in result end
        end
      and fresh memo stack focus =
        let val (middle,roots) = repeat memo stack focus
            val children = descend memo stack middle
        in case children of NONE => roots | SOME child_result =>
          let val prefix = join focus roots (SOME child_result)
              val retry = if same middle (#target child_result) then NONE
                else rewrite simplify memo stack (#target child_result)
          in case retry of NONE => prefix | SOME changed =>
            join focus (join focus prefix (SOME changed))
              (simplify memo stack (#target changed)) end
        end
      and repeat memo stack first =
        let fun loop current accumulated =
              case rewrite simplify memo stack current of
                NONE => (current,accumulated)
              | SOME result => loop (#target result)
                  (join first accumulated (SOME result))
        in loop first NONE end
      and descend memo stack focus =
        let val d = describe focus val scope = #scope d
        in case G.view graph (#node d) of
            G.Application _ =>
              let val (a,b) = application_children scope (#admission d)
                  val left = capture (#frame d) a
                  val right = capture (#frame d) b
                  val l = simplify memo stack left
                  val r = simplify memo stack right
              in case (l,r) of (NONE,NONE) => NONE | _ =>
                 let val lp = case l of NONE => identity left
                       | SOME x => #recipe x
                     val rp = case r of NONE => identity right
                       | SOME x => #recipe x
                     val composed = action (fn observe =>
                       C.graph_application_fused graph scope
                         {source= #node d,left=lp,right=rp,observe=observe})
                 in SOME (seal focus composed) end
              end
          | G.AdmittedBinder _ =>
              let val frame = body_frame (#frame d) (#child d)
                  val body = capture frame (binder_body scope (#admission d))
              in case simplify memo stack body of NONE => NONE
                | SOME result => SOME (lift focus result) end
          | G.OpaqueRetained =>
              (case discover focus of NONE => NONE | SOME prefix =>
                join focus (SOME prefix)
                  (simplify memo stack (#target prefix)))
          | _ => NONE
        end
    in simplify (ref []) [] source end
  (* The one-shot plan protocol of both owners; [label] names the
     owner family in each refusal and [body] is its normalization. *)
  fun prepare_with label protect running make =
    protect (fn () =>
      (if !running then raise ERR label "reentrant SIMPLE preparation"
         else ();
       make ()))
  fun execute_with label protect running used body =
    protect (fn () =>
      let val _ = if !running orelse !used then
            raise ERR label "consumed or reentrant SIMPLE plan"
            else (used := true;running := true)
          fun restore () = running := false
          val answer = body () handle primary => (restore ();raise primary)
          val _ = restore ()
      in answer end)
  (* Auxiliary normalization of the [held] lease: an unchanged result
     keeps the original conversion, a changed one is adopted and composed
     behind it. *)
  fun aux_normalization held {conversion,changed,core,adopt,compose} =
    case changed held of NONE => conversion held
    | SOME result => compose held (adopt held (core result))
  (* The owned-Lambda lift of both owners: run the body's lambda plan,
     convert its value, build the leaf, then seal it. *)
  fun lift_with d run convert leaf seal =
    let val value = run d
        val converted = convert d value
    in seal (leaf d converted) end
  (* The seal of both owners: prepare and execute the closed Core proof
     of the described focus, [publish] its generated target and build the
     closed leaf recipe. *)
  fun seal_with d prepare execute publish closed =
    let val plan = prepare d
        val proof = execute plan
        val target = publish d proof
        val recipe = closed proof
    in {target=target,recipe=recipe,proof=proof} end
  (* The reuse of both owners: the old closed proof is published under
     THIS occurrence by the owner's [publish]; the recipe and proof are
     the old ones. *)
  fun reuse_with publish (old:('f,'p) outcome_of) =
    {target=publish (#proof old),recipe= #recipe old,proof= #proof old}
  exception Inapplicable
  fun outcome_target (result:('f,'p) outcome_of) = #target result
  fun outcome_proof (result:('f,'p) outcome_of) = #proof result
  (* The result of one owner's execute: a normalization that changed
     the source keeps its proof; an unchanged one yields the sealed
     identity proof only when [require_proof]. *)
  fun converted_with require_proof normalized identity_proof make =
    case normalized () of
      SOME result => SOME (make (outcome_proof result))
    | NONE => if require_proof then SOME (make (identity_proof ()))
      else NONE
  (* The condition-discharge tail of both owners' one-focus rewrite, from
     the capture of the instance's conditions to the sealed leaf. The
     owner supplies the operations that differ: [condition] captures
     condition [index] from its own initial-condition admission,
     [conditional] runs its prepare/execute/convert pipeline over the
     evidence proofs and [leaf] builds the leaf recipe from the resulting
     conversion. [retry] continues with the next candidate clause, as
     the owner's [attempt] does, both for a looping stack and after an
     [Inapplicable] condition. *)
  fun discharge_with {count,condition,same,stack,simplify,seal,identity,
      is_true,conditional,leaf,seal_focus,retry} =
    let val conditions = List.tabulate (count,condition)
        val looping = List.exists (fn ant =>
          List.exists (same ant) stack) conditions
    in if looping then retry () else
      let val stack' = conditions @ stack
          fun prove condition =
            let val normalized = case simplify stack' condition of
                  NONE => seal condition (identity condition)
                | SOME result => result
            in if is_true (outcome_target normalized) then
                 outcome_proof normalized else raise Inapplicable end
          val evidence = List.map prove conditions
          val conversion = conditional evidence
          val recipe = leaf conversion
      in SOME (seal_focus recipe) end
      handle Inapplicable => retry ()
    end
  (* The opened-view half of both owners' discover, run inside the
     owner's action after its own prelude (the policy owner's native
     preflight and envelope). The owner supplies [discover] (the
     selected-partial discovery receipt, paying through its own
     observer), [view_of] (the receipt's opened view), [count_for] (the
     opened target's raw / binder-inclusive size under its output cap;
     the policy owner prepares its profiled metric first), [spend],
     [plan_identity], [check_type] and [record] (the typed conversion
     recorder). Returns the recorded conversion, or NONE when the scan
     selected nothing. *)
  fun opened_conversion_with graph scope {node,discover,view_of,count_for,
      cap,output,ceiling,spend,plan_identity,check_type,record} =
    case view_of (discover ()) of NONE => NONE
    | SOME view =>
      let val target = #node view
          (* The genuine private alpha recipe preserves every raw,
             binder-variable and type incidence. Its cached rich
             profile bounds the old raw term before inspection. *)
          val count = count_for target
          val {types,proof,target_child} = opened_projection graph
            scope {node=node,view=view,target=target,
              raw=count G.RawNodes,inc=count G.BinderInclusiveNodes,
              output=output,cap=cap,ceiling=ceiling,spend=spend}
          (* The raw opaque original is not an identity recipe. *)
          val identity = plan_identity target_child
          val _ = List.app check_type (List.rev (!types))
          val target_view = G.execute_identity_closure_view identity
      in SOME (record
          {source=node,source_view=view,target=target,
           target_view=target_view,theorem=proof,check_type=check_type})
      end
  (* The tail of both owners' discover: the leaf recipe for the recorded
     conversion, then sealed into the outcome. *)
  fun discovered_with converted leaf seal =
    case converted of NONE => NONE | SOME conversion =>
      let val recipe = leaf conversion in SOME (seal recipe) end
  datatype owner = Owner of
    {work:W.portfolio,graph:G.graph,sources:S.sources,traversal:T.owner,
     matcher:M.owner,net:(M.schema * bool) Ho_Net.net,
     heads:(string * string) list,discovery_heads:G.discovery_heads,
     conditional:Conditional.owner,check_type:Type.hol_type -> unit,
     stack_limit:int,running:bool ref}
  type description = (A.focus,int) described
  datatype focus = Focus of
    {admission:A.focus,frame:F.receipt,scope:G.scope}
  datatype plan = Plan of {owner:owner,source:focus,used:bool ref}
  datatype result = Result of Core.result
  type outcome = (focus,Core.result) outcome_of
  fun close (Owner {work,...}) = W.close work
  fun protect owner action = protect_with close owner action
  fun expected (Owner {graph,sources,work,...}) =
    expected_with graph sources work
  fun describe owner (Focus {admission,frame,scope}) : description =
    let val lower = A.describe_for (expected owner scope) admission
    in {node= #node lower,child= #child lower,scope=scope,frame=frame,
        admission=admission,source_limit= #source_limit lower,
        category= #category lower} end
  fun capture frame admission =
    Focus {admission=admission,frame=frame,
      scope= #scope (F.description_for frame)}
  (* Publish a closed Core proof as the generated target of the described
     focus. *)
  fun publish owner (d:description) proof =
    capture (#frame d)
      (A.generated_compact (expected owner (#scope d)) (#admission d) proof)
  fun action (Owner {work,...}) operation =
    action_with work (fn () => W.spend work 1) operation
  (* The graph leaf of [conversion] under a charged action; [limit] is
     evaluated inside the action, as the template limit of the caller. *)
  fun leaf (owner as Owner {graph,...}) limit (d:description) conversion =
    action owner (fn observe =>
      C.graph_leaf graph (#scope d)
        {conversion=conversion,template_limit=limit (),observe=observe})
  fun ordinal (Owner {traversal,...}) = T.normalization_ordinal traversal
  fun policy (Owner {check_type,...}) = check_type
  fun identity (owner as Owner {graph,...}) focus =
    identity_with graph (describe owner focus) (action owner)
  fun seal (owner as Owner {work,...}) focus recipe =
    seal_with (describe owner focus)
      (fn d => Core.prepare_in_scope work
        {frame= #frame d,conversion=recipe,ordinal=ordinal owner,
         check_type=policy owner})
      (fn plan => Core.execute work plan)
      (publish owner)
      (fn proof => action owner (fn observe =>
        C.graph_realized_leaf work
          {realization=Core.realization_for proof,observe=observe}))
    : outcome
  fun joined (owner as Owner {work,...}) source
      (left:outcome) (right:outcome) =
    let val recipe = action owner (fn observe =>
          C.graph_realized_sequence work
            {first= #recipe left,second= #recipe right,observe=observe})
    in seal owner source recipe end
  (* Exact public PURE_ss discrimination net: foldr insertion and its
     lookup order, never a reordered head bucket or a caller rule table. *)
  fun candidates (owner as Owner {work,graph,net,heads,...}) focus =
    let val d = describe owner focus
    in candidates_with graph (action owner) d heads net (fn () =>
        let val _ = List.app (fn metric =>
              case G.unfolded_nodes graph metric (#source_limit d)
                  (#node d) of SOME n => if n<= #source_limit d then () else
                    raise ERR "candidates" "relevant source exceeds its role"
              | NONE => raise ERR "candidates" "missing numeric source syntax")
              [G.RawNodes,G.BinderInclusiveNodes]
        in
          (* Actual lookup is constructor-only, with no callbacks. Debit
             the full admitted source visits before that public net walk.
             Internal balanced-map/kernel costs remain a separate gate. *)
          case G.unfolded_nodes graph G.RawNodes
              (#source_limit d) (#node d) of SOME n => W.spend work n
          | NONE => raise ERR "candidates" "missing admitted source" end)
    end
  fun same owner first second =
    let val Owner {graph,work,...} = owner
        val l = describe owner first val r = describe owner second
    in action owner (fn observe =>
      if #scope l<> #scope r then
        (* Only condition stack comparison crosses actual frames; every
           condition was fully admitted by its opaque numeric instance. *)
        (observe ();List.app (fn (data:description) => List.app (fn metric =>
           case G.unfolded_nodes graph metric (#source_limit data) (#node data) of
             SOME n => if n<= #source_limit data then () else
               raise ERR "same" "condition comparison exceeds its output role"
           | NONE => raise ERR "same" "missing complete condition syntax")
           [G.RawNodes,G.BinderInclusiveNodes]) [l,r];
         Term.aconv (G.representative graph (#node l))
           (G.representative graph (#node r)))
      else let val scope = #scope l
               (* A raw opaque child can already have a genuine retained
                  alpha opening. Compare that annotation, never an invented
                  no-op metric or a newly opened comparison operand. *)
               fun comparison_child child =
                 let val _ = observe ()
                     val original = G.closure_child_node graph scope child
                     fun known metric = Option.isSome
                       (G.unfolded_nodes graph metric
                         (#output_limit (W.semantic_limits work)) original)
                 in case G.view graph original of G.OpaqueRetained =>
                      if known G.RawNodes andalso
                          known G.BinderInclusiveNodes then child else
                        let val _ = observe ()
                            val source = G.cached_opened_view
                              graph scope original
                            val _ = observe ()
                            val receipt = G.carrier_alpha_for graph scope
                              (W.work_limit work)
                              {original=original,source=source}
                            val _ = observe ()
                            val data = G.carrier_alpha_data
                              graph scope receipt
                            val _ = W.spend work (#visits data)
                        in #annotation data end
                    | _ => child
                 end
           in same_tree observe graph scope
                (fn left => fn right =>
                  SmtReplayOwnedAlpha.same_inside work {caller=scope,
                    traversal=scope,left=comparison_child left,
                    right=comparison_child right}) (#child l) (#child r)
           end)
    end
  fun ac_order owner pair = action owner (fn observe =>
    let val Owner {work,...} = owner
    in ac_order_with observe (fn value => W.spend work (String.size value))
      {one=1,add=fn (a:int,b) => a+b,compare=Int.compare} pair end)
  (* The root, condition and descendant routines run in normalize_with, so
     the fixed PURE context never receives an enclosing antecedent or
     Source. *)
  (* Preserve THIS occurrence/path even when the semantic node and
     already-paid closed proof have a genuine DAG alias. *)
  fun reuse owner (d:description) (old:outcome) =
    reuse_with (publish owner d) old : outcome
  fun is_true (owner as Owner {graph,...}) focus =
    is_true_with graph (describe owner focus) (action owner)
  fun rewrite (owner as Owner
      {work,matcher,conditional,stack_limit,...}) simplify memo stack focus =
    let val d = describe owner focus
        fun attempt [] = NONE
          | attempt ((schema,isperm)::rest) =
            (case M.prepare matcher
                {schema=schema,caller= #scope d,traversal= #scope d,
                 target= #child d} of M.NoMatch => attempt rest
             | M.NeedsHigherOrder => raise ERR "rewrite"
                 "fixed scalar clause unexpectedly needs higher-order matching"
             | M.Matched matched =>
               let val metadata = M.describe_for matched
                   val count = length (#conditions metadata)
               in if length stack+count>stack_limit then attempt rest else
                 let val instance = M.instantiate matched
                       {check_type=policy owner}
                     fun instance_eq observe =
                       (observe ();boolSyntax.dest_eq (#2
                         (boolSyntax.strip_imp (Thm.concl
                           (P.closed_original
                             (M.instance_fact_for instance))))))
                     val applicable = action owner (fn observe =>
                       let val (l,r) = instance_eq observe
                       in not (Term.aconv l r) end)
                     val applicable = applicable andalso (not isperm orelse
                       ac_order owner (action owner instance_eq)=GREATER)
                 in if not applicable then attempt rest else
                   discharge_with {count=count,
                     condition=fn index => capture (#frame d)
                       (A.initial_condition work
                         {instance=instance,index=index}),
                     same=same owner,stack=stack,simplify=simplify memo,
                     seal=seal owner,identity=identity owner,
                     is_true=is_true owner,
                     conditional=fn evidence =>
                       Conditional.conversion_for (Conditional.execute
                         (Conditional.prepare_owned conditional
                           {frame= #frame d,instance=instance,
                            conditions=evidence})),
                     leaf=leaf owner (fn () =>
                       #template_limit (W.semantic_limits work)) d,
                     seal_focus=seal owner focus,
                     retry=fn () => attempt rest}
                 end
               end)
    in attempt (candidates owner focus) end
  (* Selection is derived from ALL fixed canonical rows in begin, not
     supplied by a caller. A complete negative scan needs no opening. A
     positive scan retains the exact private alpha recipe. *)
  fun discover (owner as Owner {work,graph,discovery_heads,...}) focus =
    let val d = describe owner focus val scope = #scope d
        val cap = #template_limit (W.semantic_limits work)
        val output = #output_limit (W.semantic_limits work)
        val ceiling = IntInf.fromInt (W.work_limit work)
        val converted = action owner (fn observe =>
          opened_conversion_with graph scope
            {node= #node d,
             discover=fn () => G.discover_compact_selected_partial graph scope
               {original= #node d,heads=discovery_heads,
                maximum= #source_limit d,scan_limit=W.work_limit work,
                step=observe},
             view_of=fn receipt => #view (G.selected_partial_data graph scope
               discovery_heads receipt),
             count_for=fn target => fn metric =>
               case G.unfolded_nodes graph metric output target of
                 SOME n => if n<=output then IntInf.fromInt n else
                   raise ERR "discover" "opened target exceeds output"
               | NONE => raise ERR "discover" "missing opened profile",
             cap=cap,output=output,ceiling=ceiling,
             spend=fn n => W.spend work (IntInf.toInt n),
             plan_identity=fn target_child =>
               G.plan_identity_closure_view graph scope cap
                 {target=target_child,retain=[]},
             check_type=policy owner,
             record=fn {source,source_view,target,target_view,theorem,
                 check_type} =>
               P.record_typed_conversion graph scope
                 {source=source,source_view=source_view,target=target,
                  target_view=target_view,theorem=theorem,
                  template_limit=cap,check_type=check_type}})
    in discovered_with converted (leaf owner (fn () => cap) d)
      (seal owner focus) end
  fun lift owner focus (result:outcome) =
    let val Owner {work,conditional,...} = owner
    in lift_with (describe owner focus)
      (fn d => Lambda.execute work (Lambda.prepare_admitted work
        {frame= #frame d,admission= #admission d,body= #proof result,
         ordinal=ordinal owner,check_type=policy owner}))
      (fn d => fn value => Conditional.lambda_conversion_for conditional
        {frame= #frame d,result=value})
      (leaf owner (fn () => #template_limit (W.semantic_limits work)))
      (seal owner focus) end
  fun normalize owner source =
    let val Owner {work,graph,...} = owner
    in normalize_with {work=work,graph=graph,spend=fn () => W.spend work 1,
        describe=describe owner,capture=capture,
        identity=identity owner,same=same owner,seal=seal owner,
        joined=joined owner,reuse=reuse owner,
        application_children=fn scope => fn admission =>
          A.application_children (expected owner scope) admission,
        body_frame=F.body work,
        binder_body=fn scope => fn admission =>
          A.binder_body (expected owner scope) admission,
        discover=discover owner,lift=lift owner}
      (rewrite owner) source end
  fun begin work {catalogue,traversal,check_type} =
    let val sources = W.original_sources work
        val graph = S.owning_graph sources val root = S.owning_scope sources
        val matcher = M.begin_canonical work catalogue
        val schemas = M.compile matcher
        (* The COMPLETE actual fixed catalogue is checked, not a whitelist.
           Scalar domains and no pattern lambda make HO_PART_MATCH's literal
           match_terml branch exact. Native all-row comparison is separate. *)
        val (net,heads,discovery_heads) = W.with_step work (fn () =>
          fixed_net graph root
            {label="begin",lambda="fixed left pattern contains a lambda",
             schematic="fixed catalogue has a non-scalar schematic",
             free_var="fixed rule contains non-scalar free var",
             step=fn () => W.spend work 1,pattern=M.pattern_for work,
             original=M.original,maximum=W.work_limit work} schemas)
        val conditional = Conditional.begin work {check_type=check_type}
    in Owner {work=work,graph=graph,sources=sources,traversal=traversal,
      matcher=matcher,net=net,heads=heads,discovery_heads=discovery_heads,
      conditional=conditional,check_type=check_type,
      stack_limit= !Cond_rewr.stack_limit,running=ref false} end
    handle primary => (W.close work;raise primary)
  fun prepare (owner as Owner {running,...}) {frame,admission} =
    prepare_with "prepare" (protect owner) running
      (fn () => Plan {owner=owner,source=capture frame admission,
        used=ref false})
  fun execute_internal require_proof
      (Plan {owner=owner as Owner {running,...},source,used}) =
    execute_with "execute" (protect owner) running used (fn () =>
      converted_with require_proof (fn () => normalize owner source)
        (fn () => #proof (seal owner source (identity owner source)))
        Result)
  fun execute plan = valOf (execute_internal true plan)
  fun execute_changed plan = execute_internal false plan
  fun core_for (Result proof) = proof
  fun normalize_aux (owner as Owner {check_type,...}) target =
    protect owner (fn () => aux_normalization (T.aux_target_for target)
      {conversion=fn held => #conversion held,
       changed=fn held => execute_changed (prepare owner
         {frame= #frame held,admission= #admission held}),
       core=core_for,
       adopt=fn held => fn proof => D.adopt_compact (#dynamic held) proof,
       compose=fn held => fn local_result =>
         D.compose {first= #conversion held,second=local_result,
           ordinal=ordinal owner,check_type=check_type}})

  (* Actual implementation dependency anchors. Structure aliases alone do
     not force Holmake to load these implementation objects. No call runs. *)
  val _=SmtReplayGraph.discover_selected_partial_with_policy
  val _=SmtReplaySource.goal_source
  val _=SmtReplayInvocationWork.begin_with_policy
  val _=SmtReplayProof.policy_source_realization_generated_equality_for
  val _=SmtReplayProof.record_typed_conversion_with_policy_scoped_profiles
  val _=SmtReplayFocusAdmission.generated_scoped_with_policy
  val _=SmtReplayOwnedScopeReceipt.description_with_policy_for
  val _=SmtLib_GraphNumericCanonical.checked_rules_with_policy
  val _=SmtLib_GraphNumericRuleMatch.begin_canonical_with_policy
  val _=SmtLib_GraphNumericConditional.prepare_owned_with_policy
  val _=SmtLib_GraphNumericConditional.lambda_conversion_with_policy_for
  val _=SmtLib_CompactCarrierScheduler.native_contract_carrier_with_policy_for
  val _=SmtReplayCanonGraph.graph_leaf_with_policy
  val _=SmtReplayOwnedTransport.adopt_core_with_policy_for
  val _=SmtReplayOwnedLargeProofCore.prepare_in_scope_with_policy
  val _=SmtReplayOwnedRealizedLambda.prepare_admitted_with_policy
  val _=SmtReplayResourcePolicy.allows

  (* Private base for the complete fixed-context policy programme. Its
     constructors are not public entry points or caller rule authorities. *)
  structure PolicySimpleBase =
  struct
    structure RP=SmtReplayResourcePolicy
    structure NC=SmtReplayNativeContract
    datatype owner=Owner of
      {work:W.portfolio,graph:G.graph,sources:S.sources,
       traversal:T.policy_carrier_owner,
       native_contract:NC.contract,profiles:G.policy_opaque_profile list,
       matcher:M.policy_owner,
       net:(M.policy_schema * bool) Ho_Net.net,heads:(string * string) list,
       discovery_heads:G.discovery_heads,
       conditional:Conditional.policy_owner,
       check_type:Type.hol_type -> unit,stack_limit:int,running:bool ref}
    type description=(A.policy_focus,RP.limit)described
    datatype focus=Focus of
      {admission:A.policy_focus,frame:F.receipt,scope:G.scope}
    datatype plan=Plan of {owner:owner,source:focus,used:bool ref}
    datatype result=Result of Core.policy_result
    type outcome=(focus,Core.policy_result)outcome_of
    fun close(Owner{work,...})=W.close work
    fun protect owner action=protect_with close owner action
    fun expected(Owner{graph,sources,work,...})=
      expected_with graph sources work
    fun describe owner(Focus{admission,frame,scope}):description=
      let val lower=A.describe_with_policy_for(expected owner scope)admission
      in{node= #node lower,child= #child lower,scope=scope,
         frame=frame,admission=admission,
         source_limit= #source_limit lower,category= #category lower}end
    fun capture(Owner{work,...})frame admission=
      Focus{admission=admission,frame=frame,
        scope= #scope(F.description_with_policy_for work frame)}
    fun action(Owner{work,...})operation=
      action_with work(fn()=>W.spend_policy work 1)operation
    fun ordinal(Owner{traversal,...})=
      T.carrier_normalization_ordinal_with_policy_for traversal
    fun policy(Owner{check_type,...})=check_type
    fun identity(owner as Owner{graph,...})focus=
      identity_with graph(describe owner focus)(action owner)
    fun metric(owner as Owner{graph,profiles,...})focus=
      let val d=describe owner focus
          val held=G.prepare_scoped_profiled_metric graph(#scope d)
            {node= #node d,profiles=profiles}
          val data=G.profiled_metric_data graph(#scope d)held
          val _=if RP.allows(#source_limit d)(#raw data)andalso
              RP.allows(#source_limit d)(#inc data)then ()else
            raise ERR "policy_simple" "actual source exceeds its role"
      in data end
  end

  (* Publication always starts with an actual closed Core result. The
     generated wrapper producer derives its own fact/frame/RHS metric. *)
  structure PolicySimpleProof =
  struct
    open PolicySimpleBase
    (* Publish a closed Core proof as the generated target of the
       described focus: the generated wrapper producer derives its own
       fact/frame/RHS metric under a charged action. *)
    fun publish(owner as Owner{work,profiles,...})(d:description)proof=
      let val wrapper=action owner(fn observe=>
            let val _=observe()
                val receipt=Core.realization_with_policy_for proof
            in P.policy_source_realization_generated_equality_for work
              receipt{profiles=profiles}end)
      in capture owner(#frame d)
        (A.generated_scoped_with_policy(expected owner(#scope d))
          (#admission d)wrapper)end
    fun seal(owner as Owner{work,native_contract,profiles,...})focus recipe=
      seal_with(describe owner focus)
        (fn d=>Core.prepare_in_scope_with_policy work
          {frame= #frame d,conversion=recipe,ordinal=ordinal owner,
           native_contract=native_contract,profiles=profiles,
           check_type=policy owner})
        (fn plan=>Core.execute_with_policy work plan)
        (publish owner)
        (fn proof=>action owner(fn observe=>
          C.graph_realized_leaf_with_policy work
            {realization=Core.realization_with_policy_for proof,
             observe=observe}))
      :outcome
    fun leaf(owner as Owner{work,...})(d:description)conversion=
      action owner(fn observe=>
        C.graph_leaf_with_policy work
          {frame= #frame d,conversion=conversion,observe=observe})
    fun joined(owner as Owner{work,...})source(left:outcome)(right:outcome)=
      let val recipe=action owner(fn observe=>
            C.graph_realized_sequence_with_policy work
              {first= #recipe left,second= #recipe right,observe=observe})
      in seal owner source recipe end
    fun core_for(Result proof)=proof
  end

  (* Exact fixed PURE_ss rule order. All native syntax/type inspection here
     concerns genuine fixed catalogue clauses, never a borrowed goal term. *)
  structure PolicySimpleFixedNet =
  struct
    structure RP=SmtReplayResourcePolicy
    structure NC=SmtReplayNativeContract
    fun build work catalogue native_contract profiles=
      (let val sources=W.original_sources work
           val graph=S.owning_graph sources val root=S.owning_scope sources
           val native=NC.for_work native_contract
           val matcher=M.begin_canonical_with_policy work catalogue
           val schemas=M.compile_with_policy matcher
           val facts=K.checked_rules_with_policy catalogue
       in W.with_step work(fn()=>
         let
           val ceiling=IntInf.fromInt(#type_work_limit native)
           val used=ref(0:IntInf.int)
           fun charge amount=
             if amount>=0 andalso amount<=ceiling- !used then
               (used:= !used+amount;W.spend_policy work amount)
             else raise ERR "policy_simple_net" "fixed native scan limit"
           fun step()=charge 1
           val type_memo=ref([]:(Type.hol_type*IntInf.int)list)
           fun type_weight ty=
             let val _=step()
             in case List.find(fn(held,_)=>Portable.pointer_eq(held,ty))
                 (!type_memo)of SOME(_,amount)=>amount
               | NONE=>
                 let val amount=if Type.is_vartype ty then
                       (charge(IntInf.fromInt
                          (String.size(Type.dest_vartype ty)));
                        1:IntInf.int)
                       else let val{Thy,Tyop,Args}=Type.dest_thy_type ty
                            in charge(IntInf.fromInt(String.size Thy)+
                                 IntInf.fromInt(String.size Tyop));
                               List.foldl(fn(arg,n)=>n+type_weight arg)1 Args
                            end
                     val _=if amount<=ceiling then ()else
                       raise ERR "policy_simple_net" "fixed native Type size"
                     val _=type_memo:=(ty,amount):: !type_memo
                 in amount end
             end
           fun annotation term=
             let val _=step()val own=type_weight(Term.type_of term)
             in if Term.is_comb term then
                  let val(f,x)=Term.dest_comb term
                  in own+annotation f+annotation x end
                else if Term.is_abs term then
                  let val(v,b)=Term.dest_abs term
                  in own+type_weight(Term.type_of v)+annotation b end
                else own end
           fun preflight(schema,fact)=
             let val _=step()
                 val theorem=M.original_with_policy schema
                 val capture=G.prepare_scoped_profiled_metric graph root
                   {node=P.closed_node fact,profiles=profiles}
                 val data=G.profiled_metric_data graph root capture
                 val limit=IntInf.fromInt
                   (#template_limit(#semantic_limits native))
                 val _=if #raw data<=limit andalso #inc data<=limit then ()else
                   raise ERR "policy_simple_net" "fixed native schema size"
             in charge(annotation(Thm.concl theorem))end
           (* Complete geometry/Type discovery precedes the public FVL/net
              operations. It invokes no external policy and no native rule. *)
           val _=List.app preflight(ListPair.zip(schemas,facts))
           val(net,names,heads)=fixed_net graph root
             {label="policy_simple_net",
              lambda="fixed left pattern contains a lambda",
              schematic="non-scalar schematic",
              free_var="non-scalar free variable",step=step,
              pattern=M.pattern_with_policy_for work,
              original=M.original_with_policy,
              (* This is a finite bound for this fixed native catalogue scan,
                 taken from its actual caller, not a projection of Work
                 policy. *)
              maximum= #type_work_limit native}schemas
         in{matcher=matcher,net=net,heads=names,discovery_heads=heads}end)
       end)handle primary=>(W.close work;raise primary)
  end

  (* A finite native operation has a separate caller contract. Metadata
     limits never supply this allowance. The bounded discovery below is
     itself charged and may refuse; it is not a pre-admitted native walk. *)
  structure PolicySimpleInspection =
  struct
    open PolicySimpleBase
    fun native_nodes(Owner{work,graph,native_contract,profiles,...})operands=
      let
        val native=NC.for_work native_contract
        val ceiling=IntInf.fromInt(#type_work_limit native)
        val used=ref(0:IntInf.int)
        fun charge amount=
          if amount>=0 andalso amount<=ceiling- !used then
            (used:= !used+amount;W.spend_policy work amount)
          else raise ERR "policy_native" "native inspection allowance"
        fun tick()=charge 1
        val type_memo=ref([]:(Type.hol_type*IntInf.int)list)
        fun type_size ty=
          let val _=tick()
              fun find []=NONE
                | find((old,n)::rest)=
                    (tick();if Portable.pointer_eq(old,ty)then SOME n
                     else find rest)
          in case find(!type_memo)of SOME n=>n | NONE=>
            let val n=if Type.is_vartype ty then
                  (charge(IntInf.fromInt
                     (String.size(Type.dest_vartype ty)));1:IntInf.int)
                  else let val{Thy,Tyop,Args}=Type.dest_thy_type ty
                       in charge(IntInf.fromInt(String.size Thy)+
                            IntInf.fromInt(String.size Tyop));
                         List.foldl(fn(arg,n)=>n+type_size arg)1 Args end
                val _=if n<=ceiling then ()else raise ERR "policy_native"
                  "native Type incidence limit"
                val _=type_memo:=(ty,n):: !type_memo
            in n end
          end
        val term_memo=ref([]:(Term.term*IntInf.int)list)
        fun annotation term=
          let val _=tick()
              fun find []=NONE
                | find((old,n)::rest)=
                    (tick();if Portable.pointer_eq(old,term)then SOME n
                     else find rest)
          in case find(!term_memo)of SOME n=>n | NONE=>
            let val own=type_size(Term.type_of term)
                val n=case Term.dest_term term of
                    Term.COMB(f,x)=>
                      let val a=annotation f
                      in own+a+annotation x end
                  | Term.LAMB(v,b)=>
                      let val a=annotation b
                      in own+type_size(Term.type_of v)+a end
                  | _=>own
                val _=if n<=ceiling then ()else
                  raise ERR "policy_native" "repeated annotation limit"
                val _=term_memo:=(term,n):: !term_memo
            in n end
          end
        fun operand(scope,node,maximum,cap)=
          let val capture=G.prepare_scoped_profiled_metric graph scope
                {node=node,profiles=profiles}
              val data=G.profiled_metric_data graph scope capture
              val finite=IntInf.fromInt cap
              val _=if cap>0 andalso #raw data<=finite andalso
                  #inc data<=finite andalso
                  RP.allows maximum(#raw data)andalso
                  RP.allows maximum(#inc data)then ()else
                raise ERR "policy_native" "actual native operand role cap"
          in charge(annotation(G.representative graph node))end
      in List.app operand operands end
    fun native_preflight owner operands=
      native_nodes owner(List.map(fn(other,cap)=>
        let val d=describe owner other
        in(#scope d,#node d,#source_limit d,cap)end)operands)
    (* The only non-focus operand here is the genuine instance fact. It
       never accepts an independent theorem or an arbitrary caller node. *)
    fun native_instance(owner as Owner{work,native_contract,...})
        focus instance=
      let val d=describe owner focus
          val fact=M.instance_fact_with_policy_for instance
          val maximum= #template_limit(W.semantic_policy work)
          val cap= #template_limit
            (#semantic_limits(NC.for_work native_contract))
          val _=native_nodes owner
            [(#scope d,P.closed_node fact,maximum,cap)]
      in P.closed_original fact end
    fun native_source_cap(owner as Owner{native_contract,...})focus=
      let val limits= #semantic_limits(NC.for_work native_contract)
      in case #category(describe owner focus)of
          A.Original=> #input_limit limits
        | A.Generated=> #output_limit limits
        | A.Auxiliary=> #template_limit limits
      end
    fun native_output_cap(Owner{native_contract,...})=
      #output_limit(#semantic_limits(NC.for_work native_contract))
    (* Reject only a constructor mismatch in the actual fixed head Type.
       Pattern Type variables remain unknown here, including repetitions.
       This avoids demanding an opaque argument tree for a schema which
       cannot have that head instance. It grants no native admission. *)
    fun head_types_compatible(owner as Owner{work,graph,...})focus schema=
      let val d=describe owner focus
          val {left,...}=M.pattern_with_policy_for work schema
      in action owner(fn observe=>
        let
          fun pattern_head term=
            (observe();if Term.is_comb term then
               pattern_head(#1(Term.dest_comb term))else term)
          fun actual_head child=
            let val _=observe()
                val node=G.closure_child_node graph(#scope d)child
            in case G.view graph node of G.Application _=>
                actual_head(#1(G.closure_application_children
                  graph(#scope d)child))
              | G.Constant _=>SOME(G.type_of graph node)
              | _=>NONE
            end
          val memo=ref([]:(Type.hol_type*Type.hol_type*bool)list)
          fun compatible pattern actual=
            let val _=observe()
                fun find []=NONE
                  | find((p,a,result)::rest)=
                      (observe();if Portable.pointer_eq(p,pattern)andalso
                          Portable.pointer_eq(a,actual)then SOME result
                       else find rest)
            in case find(!memo)of SOME result=>result | NONE=>
              let val answer=if Type.is_vartype pattern then true
                    else if Type.is_vartype actual then false else
                      let val p=Type.dest_thy_typeid pattern
                          val a=Type.dest_thy_typeid actual
                          fun children [] []=true
                            | children(x::xs)(y::ys)=
                                compatible x y andalso children xs ys
                            | children _ _=false
                      in KernelSig.id_compare(#Tyop p,#Tyop a)=EQUAL andalso
                        children(#Args p)(#Args a)end
                  val _=observe()
                  val _=memo:=(pattern,actual,answer):: !memo
              in answer end
            end
          val head=pattern_head left
          val answer=if Term.is_const head then
              case actual_head(#child d)of NONE=>true
                | SOME actual=>compatible(Term.type_of head)actual
            else true
          val _=observe()
        in answer end)
      end
    (* Exact public PURE_ss lookup order. The whole metadata geometry is
       charged IntInf work; it is not projected onto a finite sentinel. *)
    fun candidates(owner as Owner{graph,work,net,heads,...})focus=
      let val d=describe owner focus
      in candidates_with graph(action owner)d heads net(fn()=>
          let val data=metric owner focus
          in W.spend_policy work(#raw data)end)
      end
    (* Native equality is reached only after both actual role envelopes
       and repeated annotation incidences have passed the finite contract. *)
    fun same owner first second=
      let val Owner{graph,work,native_contract,profiles,...}=owner
          val left=describe owner first val right=describe owner second
      in action owner(fn observe=>
        if #scope left<> #scope right then
          (observe();native_preflight owner
             [(first,native_source_cap owner first),
              (second,native_output_cap owner)];
           observe();let val answer=Term.aconv
             (G.representative graph(#node left))
             (G.representative graph(#node right))
           in observe();answer end)
        else
          let val scope= #scope left
          in same_tree observe graph scope
               (fn l=>fn r=>
                 SmtReplayOwnedAlpha.same_inside_with_policy
                   work {caller=scope,traversal=scope,left=l,right=r,
                     native_contract=native_contract,profiles=profiles})
               (#child left)(#child right)
          end)
      end
  end

  (* Same Cond_rewr order after a fresh finite native instance gate.
     IntInf removes only the accumulator representation barrier. *)
  structure PolicySimpleOrder =
  struct
    open PolicySimpleInspection
    fun ac_order owner focus instance = action owner (fn observe =>
    let val Owner {work,...} = owner
        val proof=native_instance owner focus instance
        val pair=boolSyntax.dest_eq(#2(boolSyntax.strip_imp(Thm.concl proof)))
    in ac_order_with observe
      (fn value => W.spend_policy work (IntInf.fromInt(String.size value)))
      {one=1:IntInf.int,add=IntInf.+,compare=IntInf.compare} pair end)
  end

  (* The complete fixed net rejects nonconstant/wildcard heads before
     this screen. Generic no-op plus actual absence of ALL those heads is
     the only negative shortcut. Missing genuine profile means unknown. *)
  structure PolicySimpleSelected =
  struct
    open PolicySimpleInspection
    open PolicySimpleProof
    fun selected(owner as Owner{graph,work,profiles,heads,...})focus=
      let val d=describe owner focus
          fun seek []=raise ERR "policy_discover"
                "missing actual selected-source no-op profile"
            | seek(p::rest)=case G.opaque_profile_for_node_with_policy
                graph(#scope d)(#node d)p of NONE=>seek rest
              | SOME _=>p
          val data=G.opaque_profile_heads_with_policy graph(#scope d)
            (seek profiles)
          fun member term=
            let val _=W.spend_policy work 1
                val{Thy,Name,...}=Term.dest_thy_const term
                fun walk []=false
                  | walk(key::rest)=
                      (W.spend_policy work 1;
                       key=(Thy,Name)orelse walk rest)
            in walk heads end
      in List.exists member(#heads data)end
    fun discover(owner as Owner{work,graph,discovery_heads,native_contract,
        profiles,...})focus=
    let val d = describe owner focus val scope = #scope d
        val native=NC.for_work native_contract
        val cap= #template_limit(#semantic_limits native)
        val output= #output_limit(#semantic_limits native)
        val ceiling=IntInf.fromInt(#type_work_limit native)
        val interested=selected owner focus
        val converted=if not interested then NONE else
          action owner(fn observe=>
          let val _=native_preflight owner
                [(focus,native_source_cap owner focus)]
              val source_metric=metric owner focus
              val raw= #raw source_metric val inc= #inc source_metric
              val _=if 3+2*raw<=IntInf.fromInt output andalso
                  3+2*inc<=IntInf.fromInt output andalso
                  3+2*raw<=IntInf.fromInt cap andalso
                  3+2*inc<=IntInf.fromInt cap andalso
                  raw<=IntInf.fromInt(#import_limit native)andalso
                  inc<=IntInf.fromInt(#import_limit native)then ()else
                raise ERR "policy_discover" "native alpha equality envelope"
              val actual_cap=Int.min(#import_limit native,
                Int.min(cap,Int.min(output,native_source_cap owner focus)))
          in opened_conversion_with graph scope
            {node= #node d,
             discover=fn()=>G.discover_selected_partial_with_policy graph scope
               {original= #node d,heads=discovery_heads,
                maximum=RP.AtMost(IntInf.fromInt actual_cap),
                scan_limit=RP.AtMost ceiling,step=observe},
             view_of=fn receipt=> #view(G.selected_partial_data_with_policy
               graph scope discovery_heads receipt),
             count_for=fn target=>
               let val opened_metric=G.prepare_scoped_profiled_metric
                     graph scope {node=target,profiles=profiles}
               in fn metric=>
                 let val data=G.profiled_metric_data
                       graph scope opened_metric
                     val n=case metric of G.RawNodes=> #raw data
                       | G.BinderInclusiveNodes=> #inc data
                 in if n<=IntInf.fromInt output then n else
                   raise ERR "policy_discover" "native opened output cap"
                 end end,
             cap=cap,output=output,ceiling=ceiling,
             spend=fn n=>W.spend_policy work n,
             plan_identity=fn target_child=>
               G.plan_scoped_identity_closure_view_with_policy graph scope
                 (#template_limit(W.semantic_policy work))
                 {target=target_child,retain=[],profiles=profiles},
             check_type=policy owner,
             record=fn{source,source_view,target,target_view,theorem,
                 check_type}=>
               P.record_typed_conversion_with_policy_scoped_profiles
                 graph scope {source=source,source_view=source_view,
                   target=target,target_view=target_view,theorem=theorem,
                   template_limit= #template_limit(W.semantic_policy work),
                   profiles=profiles,check_type=check_type}}
          end)
    in discovered_with converted (leaf owner d)
      (seal owner focus)
    end
  end

  (* Closed internal recursion. The two function arguments are wired only
     to the genuine selected-discovery and owned-Lambda adapters; they are
     not part of a public rule, callback or proof-input interface. *)
  structure PolicySimpleNormalize =
  struct
    open PolicySimpleOrder
    open PolicySimpleProof
    fun is_true(owner as Owner{graph,...})focus=
      is_true_with graph(describe owner focus)(action owner)
    fun reuse owner(d:description)(old:outcome)=
      reuse_with(publish owner d)old:outcome
    fun rewrite owner simplify memo stack focus=
      let val Owner{work,matcher,conditional,stack_limit,...}=owner
          val d=describe owner focus
          fun attempt []=NONE
            | attempt((schema,isperm)::rest)=
              if not(head_types_compatible owner focus schema)then
                attempt rest else
              (case M.prepare_with_policy matcher
                  {policy_schema=schema,caller= #scope d,
                   traversal= #scope d,target= #child d}of
                  M.PolicyNoMatch=>attempt rest
                | M.PolicyNeedsHigherOrder=>raise ERR "policy_simple"
                    "fixed scalar clause needs higher-order matching"
                | M.PolicyMatched matched=>
                  let val metadata=M.describe_with_policy_for matched
                      val count=length(#conditions metadata)
                  in if length stack+count>stack_limit then attempt rest
                    else
                    let val instance=M.instantiate_with_policy matched
                          {check_type=policy owner}
                        val applicable=action owner(fn observe=>
                          let val _=observe()
                              val proof=native_instance
                                owner focus instance
                              val(_,body)=boolSyntax.strip_imp
                                (Thm.concl proof)
                              val(l,r)=boolSyntax.dest_eq body
                              val answer=not(Term.aconv l r)
                          in observe();answer end)
                        val applicable=applicable andalso
                          (not isperm orelse
                           ac_order owner focus instance=GREATER)
                    in if not applicable then attempt rest else
                      discharge_with{count=count,
                        condition=fn index=>capture owner(#frame d)
                          (A.initial_condition_with_policy work
                            {instance=instance,index=index}),
                        same=same owner,stack=stack,simplify=simplify memo,
                        seal=seal owner,identity=identity owner,
                        is_true=is_true owner,
                        conditional=fn evidence=>
                          let val prepared=
                                Conditional.prepare_owned_with_policy
                                  conditional {frame= #frame d,
                                    instance=instance,conditions=evidence,
                                    ordinal=ordinal owner}
                              val result=Conditional.execute_with_policy
                                prepared
                          in Conditional.conversion_with_policy_for result
                          end,
                        leaf=leaf owner d,
                        seal_focus=seal owner focus,
                        retry=fn()=>attempt rest}
                    end
                  end)
      in attempt(candidates owner focus)end
    fun normalize (discover:owner->focus->outcome option)
        (lift:owner->focus->outcome->outcome) owner source=
      let val Owner{work,graph,...}=owner
      in normalize_with{work=work,graph=graph,
          spend=fn()=>W.spend_policy work 1,
          describe=describe owner,capture=capture owner,
          identity=identity owner,same=same owner,seal=seal owner,
          joined=joined owner,reuse=reuse owner,
          application_children=fn scope=>fn admission=>
            A.application_children_with_policy(expected owner scope)admission,
          body_frame=F.body_with_policy work,
          binder_body=fn scope=>fn admission=>
            A.binder_body_with_policy(expected owner scope)admission,
          discover=discover owner,lift=lift owner}
        (rewrite owner)source end
  end

  structure PolicySimpleLifecycle =
  struct
    open PolicySimpleBase
    fun begin_policy work
        {catalogue,traversal,native_contract,profiles,check_type} =
      (let val sources=W.original_sources work
           val net=PolicySimpleFixedNet.build work catalogue
             native_contract profiles
           val conditional=Conditional.begin_with_policy work catalogue
             {profiles=profiles,check_type=check_type}
       in Owner{work=work,graph=S.owning_graph sources,sources=sources,
            traversal=traversal,native_contract=native_contract,
            profiles=profiles,matcher= #matcher net,net= #net net,
            heads= #heads net,discovery_heads= #discovery_heads net,
            conditional=conditional,check_type=check_type,
            stack_limit= !Cond_rewr.stack_limit,running=ref false}
       end)
      handle primary=>(W.close work;raise primary)
    fun prepare_policy(owner as Owner{running,...}){frame,admission}=
      prepare_with "policy_simple" (protect owner)running
        (fn()=>Plan{owner=owner,source=capture owner frame admission,
          used=ref false})
    (* These internal adapter arguments are fixed in the eventual module
       exports, never supplied by a user of the policy API. *)
    fun execute_internal require_proof discover lift
        (Plan{owner=owner as Owner{running,...},source,used})=
      execute_with "policy_simple" (protect owner)running used(fn()=>
        converted_with require_proof
          (fn()=>PolicySimpleNormalize.normalize discover lift owner source)
          (fn()=> #proof(PolicySimpleProof.seal owner source
            (identity owner source)))
          Result)
  end

  structure PolicySimpleLambda =
  struct
    open PolicySimpleBase
    open PolicySimpleProof
    fun lift(owner as Owner
        {work,conditional,native_contract,profiles,...})focus(result:outcome)=
      lift_with(describe owner focus)
        (fn d=>Lambda.execute_with_policy work
          (Lambda.prepare_admitted_with_policy work
            {frame= #frame d,admission= #admission d,body= #proof result,
             ordinal=ordinal owner,native_contract=native_contract,
             profiles=profiles,check_type=policy owner}))
        (fn d=>fn value=>Conditional.lambda_conversion_with_policy_for
          conditional {frame= #frame d,result=value})
        (leaf owner)
        (seal owner focus)
  end

  type policy_owner=PolicySimpleBase.owner
  type policy_plan=PolicySimpleBase.plan
  type policy_result=PolicySimpleBase.result
  val begin_with_policy=PolicySimpleLifecycle.begin_policy
  val prepare_with_policy=PolicySimpleLifecycle.prepare_policy
  val core_with_policy_for=PolicySimpleProof.core_for
  fun execute_changed_with_policy plan=
    PolicySimpleLifecycle.execute_internal false
      PolicySimpleSelected.discover PolicySimpleLambda.lift plan
  fun execute_with_policy plan=valOf
    (PolicySimpleLifecycle.execute_internal true
      PolicySimpleSelected.discover PolicySimpleLambda.lift plan)
  fun normalize_aux_with_policy
      (owner as PolicySimpleBase.Owner{check_type,...})target=
    PolicySimpleBase.protect owner(fn()=>aux_normalization
      (T.carrier_aux_target_with_policy_for target)
      {conversion=fn held=> #conversion held,
       changed=fn held=>execute_changed_with_policy(prepare_with_policy owner
         {frame= #frame held,admission= #admission held}),
       core=core_with_policy_for,
       adopt=fn held=>fn proof=>D.adopt_core_with_policy_for
         (#dynamic held)proof,
       compose=fn held=>fn local_result=>
         D.compose_with_policy
           {first= #conversion held,second=local_result,
            ordinal=PolicySimpleBase.ordinal owner,check_type=check_type}})

end
