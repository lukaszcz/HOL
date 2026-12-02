(* SAME Work primitive quotient of a genuine fixed numeric instance. *)
structure SmtLib_GraphNumericConditional :> SmtLib_GraphNumericConditional =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure P = SmtReplayProof
  structure K = SmtLib_GraphNumericCanonical
  structure M = SmtLib_GraphNumericRuleMatch
  structure F = SmtReplayOwnedScopeReceipt
  structure Core = SmtReplayOwnedLargeProofCore
  structure Lambda = SmtReplayOwnedRealizedLambda
  val _ = SmtLib_GraphNumericRuleMatch.instance_fact_for
  val _ = SmtReplayProof.record_closed_from_import
  val _ = SmtReplayOwnedLargeProofCore.realization_for
  val _ = SmtReplayOwnedRealizedLambda.theorem_for
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphNumericConditional"
  type profile = {raw:IntInf.int,inc:IntInf.int,ann:IntInf.int}
  datatype owner = Owner of
    {work:W.portfolio,graph:G.graph,check_type:Type.hol_type -> unit}
  datatype evidence = Recorded of P.closed_fact | Owned of Core.result
  datatype plan = Plan of
    {owner:owner,frame:F.receipt,scope:G.scope,instance:M.instance,
     seed:P.closed_fact,conditions:evidence list,used:bool ref}
  datatype result = Result of
    {owner:owner,frame:F.receipt,instance:M.instance,fact:P.closed_fact}
  fun protect (Owner {work,...}) action = action () handle primary =>
    (W.close work;raise primary)
  fun begin work {check_type} =
    Owner {work=work,graph=S.owning_graph (W.original_sources work),
      check_type=check_type}
  fun add (p:profile) (q:profile) : profile =
    {raw= #raw p + #raw q,inc= #inc p + #inc q,ann= #ann p + #ann q}
  fun equality (p:profile) : profile =
    {raw=3+2 * #raw p,inc=3+2 * #inc p,ann=9+2 * #ann p}
  fun evidence_node work value =
    case value of Recorded fact => P.closed_node fact
    | Owned receipt =>
        #equality (P.realization_data_for work (Core.realization_for receipt))
  fun evidence_theorem work value = case value of
      Recorded fact => P.closed_original fact
    | Owned receipt => Core.theorem_for work receipt
  fun prepare_internal (owner as Owner {work,graph,check_type})
      {frame,instance,conditions} = protect owner (fn () =>
    W.with_step work (fn () =>
    let val scope = #scope (F.description_for frame)
        val seed = M.instance_fact_for instance
        val cap = #template_limit (W.semantic_limits work)
        val ceiling = IntInf.fromInt (W.work_limit work)
        val output = IntInf.fromInt (#output_limit (W.semantic_limits work))
        val types = ref ([] : Type.hol_type list)
        val quotes = ref ([] : profile list)
        fun step () = W.spend work 1
        fun weight ty =
          (step ();if Type.is_vartype ty then
             (W.spend work (String.size (Type.dest_vartype ty));1)
           else let val {Thy,Tyop,Args} = Type.dest_thy_type ty
                    val _ = W.spend work (String.size Thy+String.size Tyop)
                in List.foldl (fn (t,n) => n+weight t)
                  (1:IntInf.int) Args end)
        fun bound (p:profile) =
          if #raw p <= output andalso #inc p <= output andalso
              #ann p <= ceiling then () else
            raise ERR "prepare" "primitive conditional result exceeds quota"
        fun quote p = (bound p;quotes := p:: !quotes)
        (* Full actual annotation occurrences, including each binder VAR.
           Cached complete syntax admission precedes the first type getter. *)
        fun profile node =
          let val _ = List.app (fn metric =>
                case G.unfolded_nodes graph metric
                    (#output_limit (W.semantic_limits work)) node of
                  SOME n => if IntInf.fromInt n <= output then () else
                    raise ERR "profile" "leaf exceeds original output"
                | NONE => raise ERR "profile" "missing complete leaf syntax")
                [G.RawNodes,G.BinderInclusiveNodes]
              fun walk child =
                let val _ = step ()
                    val n = G.closure_child_node graph scope child
                    val ty = G.type_of graph n
                    val ann = weight ty
                    val _ = types := ty:: !types
                in case G.view graph n of
                    G.Application _ =>
                      let val (f,x) =
                            G.closure_application_children graph scope child
                      in add {raw=1,inc=1,ann=ann} (add (walk f) (walk x)) end
                  | G.AdmittedBinder _ =>
                      let val closure =
                            G.closure_child_binder graph scope child
                          val info = G.binder_closure_data graph scope closure
                          val bt = G.type_of graph (#binder info)
                          val bw = weight bt val _ = types := bt:: !types
                      in add {raw=1,inc=2,ann=ann+bw}
                        (walk (G.binder_closure_body graph scope closure)) end
                  | G.OpaqueRetained => raise ERR "profile"
                      "closed conditional leaf needs genuine complete view"
                  | _ => {raw=1,inc=1,ann=ann}
                end
              val p = walk (G.closure_root graph scope node)
              val _ = bound p
          in p end
        fun binary thy name node =
          let fun view n = (step ();G.view graph n)
          in case view node of G.Application (partial,right) =>
             (case view partial of G.Application (head,left) =>
                (case view head of G.Constant id =>
                   let val {Thy,Name} = KernelSig.name_of_id id
                   in if Thy=thy andalso Name=name then SOME (left,right)
                      else NONE end
                 | _ => NONE)
              | _ => NONE)
           | _ => NONE end
        fun is_truth node =
          let val _ = step ()
          in case G.view graph node of G.Constant id =>
               let val expected = #Name (Term.dest_thy_constid boolSyntax.T)
               in KernelSig.id_compare (id,expected)=EQUAL end
           | _ => false end
        val start = P.closed_node seed val _ = quote (profile start)
        fun arrange current [] = (current,[])
          | arrange current (fact::rest) =
              let val (condition,next) = case binary "min" "==>" current of
                    SOME pair => pair
                  | NONE => raise ERR "prepare" "extra condition evidence"
                  val evidence = evidence_node work fact
                  val (left,right) = case binary "min" "=" evidence of
                    SOME pair => pair
                  | NONE => raise ERR "prepare" "condition is not equality"
                  val _ = if is_truth right then () else
                    raise ERR "prepare" "condition did not normalize to T"
                  val _ = quote (profile evidence) (* input and SYM *)
                  val _ = quote (profile evidence)
                  val _ = quote (profile left) (* EQ_MP with fixed TRUTH *)
                  val _ = quote (profile next) (* MP result *)
                  val (final,more) = arrange next rest
              in (final,(condition,left)::more) end
        val (final,pairs) = arrange start conditions
        val _ = if Option.isSome (binary "min" "==>" final) then
          raise ERR "prepare" "missing condition evidence" else ()
        val final_profile = profile final
        val _ = if #raw final_profile <= IntInf.fromInt cap andalso
            #inc final_profile <= IntInf.fromInt cap then () else
          raise ERR "prepare" "closed result exceeds original template"
        val _ = List.app quote [equality final_profile,
          equality final_profile,equality final_profile,final_profile]
        val _ = types := Type.bool:: !types
        val _ = quote {raw=1,inc=1,ann=1} (* fixed TRUTH *)
        val total = List.foldl (fn (p,n) =>
          n+ #raw p + #inc p + #ann p) (0:IntInf.int) (!quotes)
        val _ = if total <= ceiling then W.spend work (IntInf.toInt total)
          else raise ERR "prepare" "conditional portfolio exceeds Work"
        val _ = List.app check_type (List.rev (!types))
        (* Semantic alpha check follows full syntax/type admission. These
           P facts grant neither original Source incidence nor past work. *)
        val _ = List.app (fn (wanted,actual) =>
          if Term.aconv (G.representative graph wanted)
              (G.representative graph actual) then () else
            raise ERR "prepare" "condition belongs to a different premise")
          pairs
    in Plan {owner=owner,frame=frame,scope=scope,instance=instance,seed=seed,
      conditions=conditions,used=ref false}
    end))
  fun prepare owner {frame,instance,conditions} =
    prepare_internal owner
      {frame=frame,instance=instance,conditions=List.map Recorded conditions}
  (* Only opaque SAME-Work completed proofs; no theorem/target pair or
     externally supplied normalizer. The recursive producer fixes context. *)
  fun prepare_owned owner {frame,instance,conditions} =
    prepare_internal owner
      {frame=frame,instance=instance,conditions=List.map Owned conditions}
  fun execute (Plan {owner=owner as Owner {work,graph,check_type},
      frame,scope,instance,seed,conditions,used}) =
    protect owner (fn () => W.with_step work (fn () =>
    let val _ = if !used then raise ERR "execute" "conditional plan consumed"
          else used := true
        val cap = #template_limit (W.semantic_limits work)
        fun discharge (fact,theorem) =
          let val equality = evidence_theorem work fact
              val condition = Thm.EQ_MP (Thm.SYM equality) boolTheory.TRUTH
          in Thm.MP theorem condition end
        val theorem = List.foldl discharge (P.closed_original seed) conditions
        val _ = if null (Thm.hyp theorem) then () else
          raise ERR "execute" "conditional proof acquired Source hypotheses"
        val imported = G.import graph scope cap (Thm.concl theorem)
        val opened = G.record_opened_view graph scope cap (#node imported)
        val fact = P.record_closed_from_import graph scope
          {node= #node opened,theorem=theorem,template_limit=cap,
           check_type=check_type}
    in Result {owner=owner,frame=frame,instance=instance,fact=fact} end))
  fun fact_for (Result {fact,...}) = fact
  fun aligned_conversion (owner as Owner {work,graph,check_type}) frame
      source right theorem_of = protect owner (fn () =>
    W.with_step work (fn () =>
      let val scope = #scope (F.description_for frame)
          val cap = #template_limit (W.semantic_limits work)
          val output = #output_limit (W.semantic_limits work)
          val ceiling = IntInf.fromInt (W.work_limit work)
          val types = ref ([] : Type.hol_type list)
          val amount = ref (0:IntInf.int)
          fun step () = W.spend work 1
          fun weight ty =
            (step ();if Type.is_vartype ty then
               (W.spend work (String.size (Type.dest_vartype ty));1)
             else let val {Thy,Tyop,Args} = Type.dest_thy_type ty
                      val _ = W.spend work (String.size Thy+String.size Tyop)
                  in List.foldl (fn (t,n) => n+weight t)
                    (1:IntInf.int) Args end)
          (* Genuine admitted graph profiles bound the raw ALPHA-corresponding
             terms BEFORE any original destructor/reconstruction. *)
          val _ = List.app (fn n => List.app (fn metric =>
            case G.unfolded_nodes graph metric output n of SOME count =>
              if count<=output then () else
                raise ERR "conversion_for" "local endpoint exceeds output"
            | NONE => raise ERR "conversion_for" "missing endpoint profile")
            [G.RawNodes,G.BinderInclusiveNodes]) [source,right]
          fun measure term =
            let val _ = step () val ty = Term.type_of term
                val annotation = weight ty val _ = types := ty:: !types
            in if Term.is_comb term then
                 let val (f,x) = Term.dest_comb term
                 in add {raw=1,inc=1,ann=annotation}
                   (add (measure f) (measure x)) end
               else if Term.is_abs term then
                 let val (v,b) = Term.dest_abs term
                     val bt = Term.type_of v
                     val bw = weight bt val _ = types := bt:: !types
                 in add {raw=1,inc=2,ann=annotation+bw} (measure b) end
               else {raw=1,inc=1,ann=annotation}
            end
          val theorem = theorem_of ()
          val (old_left,old_right) = boolSyntax.dest_eq (Thm.concl theorem)
          val source_term = G.representative graph source
          val right_term = G.representative graph right
          val actual_eq = measure (Thm.concl theorem)
          val l = measure source_term val a = measure old_left
          val b = measure old_right val r = measure right_term
          val tw = weight (Term.type_of source_term)
          val header : profile = {raw=3,inc=3,ann=6+3*tw}
          fun eq p q = add header (add p q)
          fun quote (p:profile) =
            if #raw p <= IntInf.fromInt output andalso
                #inc p <= IntInf.fromInt output andalso #ann p <= ceiling
              then amount := !amount + #raw p + #inc p + #ann p
            else raise ERR "conversion_for" "local ALPHA portfolio exceeds quota"
          val _ = List.app quote [actual_eq,eq l a,eq b r,eq l b,eq l r,
            eq l l,eq r r] (* two ALPHA, two TRANS, two genuine identities *)
          val _ = if #raw (eq l r) <= IntInf.fromInt cap andalso
              #inc (eq l r) <= IntInf.fromInt cap then () else
            raise ERR "conversion_for" "closed conversion exceeds template"
          val _ = if !amount <= ceiling then
              W.spend work (IntInf.toInt (!amount)) else
            raise ERR "conversion_for" "ALPHA portfolio exceeds original Work"
          (* Header annotation types already exist on the admitted actual
             equality. Queue them for EVERY prospective equality occurrence. *)
          val (eq_partial,_) = Term.dest_comb (Thm.concl theorem)
          val (eq_head,_) = Term.dest_comb eq_partial
          val header_types =
            List.map Term.type_of [Thm.concl theorem,eq_partial,eq_head]
          val _ = List.app (fn _ => types := header_types @ !types)
            [1,2,3,4,5,6]
          val _ = List.app check_type (List.rev (!types))
          val source_child = G.closure_root graph scope source
          val right_child = G.closure_root graph scope right
          val source_plan = G.plan_identity_closure_view
            graph scope cap {target=source_child,retain=[right_child]}
          val right_plan = G.plan_identity_closure_view
            graph scope cap {target=right_child,retain=[source_child]}
          val source_view = G.execute_identity_closure_view source_plan
          val right_view = G.execute_identity_closure_view right_plan
          val first = Thm.ALPHA source_term old_left
          val last = Thm.ALPHA old_right right_term
          val aligned = Thm.TRANS (Thm.TRANS first theorem) last
      in P.record_typed_conversion graph scope
           {source=source,source_view=source_view,target=right,
            target_view=right_view,theorem=aligned,template_limit=cap,
            check_type=check_type}
      end))

  fun conversion_for (Result {owner=owner as Owner {graph,...},frame,
      instance,fact}) =
    protect owner (fn () =>
    let val right = case G.view graph (P.closed_node fact) of
            G.Application (partial,right) =>
              (case G.view graph partial of G.Application (head,left) =>
                (case G.view graph head of G.Constant id =>
                  if KernelSig.id_compare
                    (id,#Name (Term.dest_thy_constid boolSyntax.equality))=EQUAL
                  then right else raise ERR "conversion_for" "not equality"
                | _ => raise ERR "conversion_for" "not equality")
              | _ => raise ERR "conversion_for" "not equality")
          | _ => raise ERR "conversion_for" "not equality"
    in aligned_conversion owner frame (#node (M.instance_target_for instance))
      right (fn () => P.closed_original fact) end)
  fun lambda_conversion_for (owner as Owner {work,...}) {frame,result} =
    protect owner (fn () =>
      let val data = Lambda.conversion_description_for work result
      in aligned_conversion owner frame (#source data) (#target data)
        (fn () => Lambda.theorem_for work result) end)

  (* The policy route uses genuine closed Core results as conditions and
     performs the fixed discharge on compact names. Borrowed residues are
     never re-admitted by an invented finite whole-term ceiling. *)
  structure ConditionalPolicy =
  struct
    structure NC=SmtReplayNativeContract
    datatype owner=Owner of
      {work:W.portfolio,graph:G.graph,native_contract:NC.contract,
       profiles:G.policy_opaque_profile list,
       check_type:Type.hol_type->unit}
    datatype condition=Condition of
      {conversion:P.closed_conversion,truth:G.node}
    datatype plan=Plan of
      {owner:owner,seed:P.closed_fact,conditions:condition list,
       final:G.node,freeze:P.policy_native_freeze_plan,used:bool ref}
    datatype result=Result of
      {owner:owner,receipt:P.policy_source_realization}
    fun protect(Owner{work,...}) action=action() handle primary=>
      (W.close work;raise primary)
    fun begin work catalogue {profiles,check_type}=
      Owner{work=work,graph=S.owning_graph(W.original_sources work),
        native_contract=K.native_contract_for catalogue,profiles=profiles,
        check_type=check_type}
    fun frame_data(Owner{work,...}) frame=
      F.description_with_policy_for work frame
    fun view(Owner{work,graph,...}) node=
      (W.spend_policy work 1;G.view graph node)
    fun binary owner thy name node=
      case view owner node of G.Application(partial,right)=>
        (case view owner partial of G.Application(head,left)=>
          (case view owner head of G.Constant id=>
            let val actual=KernelSig.name_of_id id
            in if #Thy actual=thy andalso #Name actual=name
                 then SOME(left,right) else NONE end
           | _=>NONE)
         | _=>NONE)
      | _=>NONE
    fun truth owner node=case view owner node of G.Constant id=>
        KernelSig.id_compare(id,
          #Name(Term.dest_thy_constid boolSyntax.T))=EQUAL
      | _=>false
    (* These are actual owner-bearing results, never theorem/node tuples. *)
    fun condition_data(Owner{work,...}) proof=
      (Core.conversion_description_with_policy_for work proof,
       P.conversion_from_policy_source_realization_for work
         (Core.realization_with_policy_for proof))
    fun prepare(owner as Owner{work,native_contract,profiles,check_type,...})
        {frame,instance,conditions,ordinal}=protect owner (fn()=>
      W.with_step work (fn()=>
      let val _=if ordinal>=0 then () else
            raise ERR "conditional_policy" "negative caller ordinal"
          val seed=M.instance_fact_with_policy_for instance
          val start=P.closed_node seed
          fun arrange current []=(current,[],[current])
            | arrange current(proof::rest)=
                let val(wanted,next)=case binary owner "min" "==>" current of
                      SOME pair=>pair | NONE=>
                        raise ERR "conditional_policy" "extra conditions"
                    val(header,conversion)=condition_data owner proof
                    val _=if #source header=wanted andalso
                        truth owner (#target header) then () else
                      raise ERR "conditional_policy"
                        "condition is not this actual antecedent to T"
                    val(final,more,roots)=arrange next rest
                    val condition=Condition{conversion=conversion,
                      truth= #target header}
                in (final,condition::more,
                    current:: #target header::roots) end
          val(final,held,roots)=arrange start conditions
          val _=if Option.isSome(binary owner "min" "==>" final) then
              raise ERR "conditional_policy" "missing conditions" else ()
          val conversions=List.map
            (fn Condition{conversion,...}=>conversion) held
          val frontier=P.prepare_realization_frontier_with_policy work
            {frame=frame,roots=roots,closed_facts=[seed],
             conversions=conversions}
          val tables=P.prepare_owned_realization_tables_with_policy
            work frontier
          val freeze=P.prepare_native_realization_freeze_with_policy work
            {tables=tables,contract=native_contract,profiles=profiles,
             ordinal=ordinal,check_type=check_type}
      in Plan{owner=owner,seed=seed,conditions=held,final=final,
        freeze=freeze,used=ref false} end))
    fun execute(Plan{owner=owner as Owner{work,...},seed,conditions,final,
        freeze,used})=protect owner (fn()=>
      W.with_step work (fn()=>
      let val _=if !used then raise ERR "conditional_policy" "plan consumed"
            else used:=true
          val block=P.freeze_owned_realization_tables_with_policy work freeze
          fun primitive opcode operands=
            P.execute_primitive_with_policy work
              (P.prepare_primitive_with_policy work block opcode operands)
          fun boolean opcode operands=
            P.execute_boolean_primitive_with_policy work
              (P.prepare_boolean_primitive_with_policy work block
                opcode operands)
          fun named_truth node=
            let val original=P.execute_closed_named_inst_with_policy work
                  (P.prepare_closed_named_inst_with_policy work block
                    {substitution=[],theorem=boolTheory.TRUTH})
                val definition=P.definition block node
            in primitive P.EqualityMP
              [primitive P.Symmetry [definition],original] end
          fun discharge(Condition{conversion,truth},(current,edge))=
            let val(_,next)=case binary owner "min" "==>" current of
                      SOME pair=>pair | NONE=>raise ERR "conditional_policy"
                        "retained implication spine changed"
                val equality=P.conversion block conversion
                val condition=primitive P.EqualityMP
                  [primitive P.Symmetry [equality],named_truth truth]
                val implication=primitive P.EqualityMP
                  [P.constructor_with_policy work block current,edge]
                val result=boolean P.PolicyImplicationMP
                  [implication,condition]
            in (next,result) end
          val(_,edge)=List.foldl discharge
            (P.closed_node seed,P.closed block seed) conditions
          val receipt=P.execute_realization_with_policy work
            (P.prepare_realization_with_policy work block final edge)
      in Result{owner=owner,receipt=receipt} end))
    fun conversion_for(Result{owner=owner as Owner{work,...},receipt})=
      protect owner (fn()=>
        P.conversion_from_policy_source_realization_for work receipt)
  end
  type policy_owner=ConditionalPolicy.owner
  type policy_plan=ConditionalPolicy.plan
  type policy_result=ConditionalPolicy.result
  val begin_with_policy=ConditionalPolicy.begin
  val prepare_owned_with_policy=ConditionalPolicy.prepare
  val execute_with_policy=ConditionalPolicy.execute
  val conversion_with_policy_for=ConditionalPolicy.conversion_for

  (* Implementation anchors, not calls. Alias RHSs alone are insufficient
     implementation dependencies for Holmake's source scanner. *)
  val _=SmtReplayOwnedRealizedLambda.theorem_with_policy_for
  val _=SmtReplayProof.record_typed_conversion_with_policy_scoped_profiles
  val _=SmtReplayGraph.plan_scoped_identity_closure_view_with_policy
  val _=SmtReplayNativeContract.for_work
  structure ConditionalLambdaPolicy =
  struct
    structure RP=SmtReplayResourcePolicy
    structure NC=SmtReplayNativeContract
    fun convert
        (owner as ConditionalPolicy.Owner
          {work,graph,native_contract,profiles,check_type})
        {frame,result}=
      ConditionalPolicy.protect owner (fn()=>W.with_step work(fn()=>
        let
          val scope= #scope(ConditionalPolicy.frame_data owner frame)
          val original=Lambda.conversion_description_with_policy_for
            work result
          val native=NC.for_work native_contract
          val finite= #semantic_limits native
          val maximum= #template_limit(W.semantic_policy work)
          val ceiling=IntInf.fromInt(#type_work_limit native)
          val used=ref(0:IntInf.int)
          fun debit amount=
            if amount>=0 andalso amount<=ceiling- !used then
              (used:= !used+amount;W.spend_policy work amount)
            else raise ERR "policy_lambda_conversion"
              "native identity planning allowance exhausted"
          fun tick()=debit 1
          fun inspect operation=(tick();operation())
          fun capture node=
            inspect(fn()=>G.prepare_scoped_profiled_metric graph scope
              {node=node,profiles=profiles})
          val source= #source original val target= #target original
          val left_capture=capture source
          val right_capture=if source=target then left_capture
            else capture target
          fun geometry capture=
            let val d=inspect(fn()=>
                  G.profiled_metric_data graph scope capture)
                val output=IntInf.fromInt(#output_limit finite)
            in if #raw d<=output andalso #inc d<=output then d else
              raise ERR "policy_lambda_conversion"
                "actual identity operand exceeds native output"end
          val left=geometry left_capture
          val right=geometry right_capture
          val theorem=inspect(fn()=>Lambda.theorem_with_policy_for
            work result)
          val _=if inspect(fn()=>HOLset.numItems(Thm.hypset theorem))=0
            then ()else raise ERR "policy_lambda_conversion"
              "actual Lambda theorem has surviving hypotheses"
          val(l,r)=inspect(fn()=>boolSyntax.dest_eq(Thm.concl theorem))
          val type_memo=ref([]:(Type.hol_type*IntInf.int)list)
          fun weight ty=
            let fun seek []=NONE
                  | seek((held,n)::rest)=
                      (tick();if Portable.pointer_eq(held,ty)then SOME n
                       else seek rest)
            in case seek(!type_memo)of SOME n=>n | NONE=>
              let val _=tick()
                  val n=if inspect(fn()=>Type.is_vartype ty)then
                    (debit(IntInf.fromInt(String.size
                       (inspect(fn()=>Type.dest_vartype ty))));1:IntInf.int)
                    else let val{Thy,Tyop,Args}=inspect
                               (fn()=>Type.dest_thy_type ty)
                         in debit(IntInf.fromInt(String.size Thy)+
                              IntInf.fromInt(String.size Tyop));
                            List.foldl(fn(t,n)=>n+weight t)1 Args end
                  val _=if n<=ceiling then ()else
                    raise ERR "policy_lambda_conversion"
                      "native Type incidence exceeds caller"
                  val _=type_memo:=(ty,n):: !type_memo
              in n end
            end
          val native_types=ref([]:Type.hol_type list)
          fun measure term:profile=
            let val ty=inspect(fn()=>Term.type_of term)
                val own=weight ty
                val _=native_types:=ty:: !native_types
            in case inspect(fn()=>Term.dest_term term)of
                Term.COMB(f,x)=>
                  let val a=measure f val b=measure x
                  in {raw=1+ #raw a+ #raw b,inc=1+ #inc a+ #inc b,
                    ann=own+ #ann a+ #ann b}:profile end
              | Term.LAMB(v,b)=>
                  let val bt=inspect(fn()=>Term.type_of v)
                      val binder=weight bt
                      val _=native_types:=bt:: !native_types
                      val a=measure b
                  in {raw=1+ #raw a,inc=2+ #inc a,
                    ann=own+binder+ #ann a}:profile end
              | _=>{raw=1,inc=1,ann=own}:profile
            end
          (* Only this actual binder-sensitive native route is measured.
             It does not impose a whole-source cap on a Core cut getter. *)
          val a=measure l
          val left_types=List.rev(!native_types)
          val _=native_types:=[]
          val b=measure r
          val right_types=List.rev(!native_types)
          val equation=inspect(fn()=>Thm.concl theorem)
          val(partial,_)=inspect(fn()=>Term.dest_comb equation)
          val(head,_)=inspect(fn()=>Term.dest_comb partial)
          val header_types=List.map(fn t=>inspect(fn()=>Term.type_of t))
            [equation,partial,head]
          val header=List.foldl(fn(ty,n)=>n+weight ty)0 header_types
          fun reflexive(value:profile):profile=
            {raw=3+2* #raw value,inc=3+2* #inc value,
             ann=header+2* #ann value}
          val lhs=reflexive a val rhs=reflexive b
          fun quote(value:profile)=
            if #raw value<=IntInf.fromInt(#output_limit finite)andalso
                #inc value<=IntInf.fromInt(#output_limit finite)andalso
                #raw value<=IntInf.fromInt(#template_limit finite)andalso
                #inc value<=IntInf.fromInt(#template_limit finite)andalso
                #ann value<=ceiling then
              #raw value+ #inc value+ #ann value else
              raise ERR "policy_lambda_conversion"
                "future native REFL exceeds actual caller envelope"
          val recorder_types=List.map(fn node=>inspect
              (fn()=>G.type_of graph node))
            (inspect(fn()=>G.reachable graph[source,target]))@
            #types left@(if source=target then []else #types right)
          val recorder_amount=List.foldl(fn(ty,n)=>n+weight ty)0
            recorder_types
          val _=debit(quote lhs+quote rhs+recorder_amount)
          val _=if RP.allows maximum(3+ #raw a+ #raw b)andalso
              RP.allows maximum(3+ #inc a+ #inc b)then ()else
            raise ERR "policy_lambda_conversion" "metadata template cap"
          (* All prospective native/recorder Type roots are admitted before
             the first external policy. The recorder repeats its own real
             callbacks later; no earlier call grants future permission. *)
          val callbacks=header_types@left_types@left_types@
            header_types@right_types@right_types
          val _=List.app check_type callbacks
          val left_child=inspect(fn()=>G.closure_root graph scope source)
          val right_child=inspect(fn()=>G.closure_root graph scope target)
          fun plan child other=inspect(fn()=>
            G.plan_scoped_identity_closure_view_with_policy graph scope
              maximum {target=child,retain=[other],profiles=profiles})
          val first=plan left_child right_child
          val second=plan right_child left_child
          val source_view=inspect(fn()=>G.execute_identity_closure_view first)
          val target_view=inspect(fn()=>G.execute_identity_closure_view second)
          val converted=inspect(fn()=>
            P.record_typed_conversion_with_policy_scoped_profiles graph scope
              {source=source,source_view=source_view,target=target,
               target_view=target_view,theorem=theorem,template_limit=maximum,
               profiles=profiles,check_type=check_type})
        in converted end))
  end
  val lambda_conversion_with_policy_for=ConditionalLambdaPolicy.convert

end
