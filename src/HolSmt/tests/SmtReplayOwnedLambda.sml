(* Genuine closure metadata plus an opaque checked equality, no raw pairing. *)
structure SmtReplayOwnedLambda :> SmtReplayOwnedLambda =
struct
  structure G = SmtReplayGraph
  structure P = SmtReplayProof
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure F = SmtReplayLambdaPreflight
  structure A = SmtReplayFocusAdmission
  val _ = SmtReplayFocusAdmission.describe_for
  val _ = SmtReplayLambdaPreflight.prepare
  val ERR = Feedback.mk_HOL_ERR "SmtReplayOwnedLambda"
  type request =
    {graph : G.graph,caller : G.scope,scope : G.scope,sources : S.sources,
     work : W.portfolio,ordinal : int,binder : G.binder_closure,
     body_fact : P.closed_fact,check_type : Type.hol_type -> unit}
  type admitted_request =
    {graph : G.graph,scope : G.scope,sources : S.sources,
     work : W.portfolio,ordinal : int,admission : A.focus,
     body_fact : P.closed_fact,check_type : Type.hol_type -> unit}
  type captured =
    {node : G.node,node_frame : G.scope,creation_node : G.node,
     declaring_scope : G.scope,binder : G.node,binder_term : Term.term,
     binder_frame : G.scope,body : G.node,body_frame : G.scope,rehomed : bool}
  type size = {raw : IntInf.int,inc : IntInf.int,ann : IntInf.int,
               ty : IntInf.int}
  datatype plan = Plan of
    {request : request,captured : captured,equality : G.node,
     target : G.node,block : P.block}
  datatype conversion = Conversion of
    {source : G.node,target : G.node,theorem : Thm.thm}

  fun clean_closed label th=if null (Thm.hyp th) andalso
      null (Tag.axioms_of (Thm.tag th)) andalso
      List.all (fn name=>name="DISK_THM")
        (#1 (Tag.dest_tag (Thm.tag th))) then () else
    raise ERR label "lambda theorem is not clean closed"
  fun prepare_internal admission
      (request as {graph,caller,scope,sources,work,ordinal,binder,
                   body_fact,check_type}) =
    W.with_step work (fn () =>
    let
      val owner = S.owning_scope sources
      val limits = W.semantic_limits work
      val _ = if ordinal >= 0 then () else
        raise ERR "prepare" "negative lambda ordinal"
      val source_cap = case admission of NONE => #input_limit limits
        | SOME focus => #source_limit (A.describe_for
            {graph = graph,scope = scope,sources = sources,work = work} focus)
      val captured = G.binder_closure_data graph caller binder
      fun charge amount = W.spend work amount
      val body_scope = #body_frame captured
      val equality = P.closed_node body_fact
      fun cached label cap node =
        List.app (fn metric =>
          (charge 1;
           case G.unfolded_nodes graph metric cap node of
               SOME n => if n <= cap then () else
                 raise ERR "prepare" (label ^ " exceeds original cap")
             | NONE => raise ERR "prepare" (label ^ " unknown metric")))
          [G.RawNodes,G.BinderInclusiveNodes]
      val _ = cached "source lambda" source_cap (#node captured)
      val _ = cached "body equality" (#template_limit limits) equality
      val (partial,right) = case G.view graph equality of
          G.Application pair => pair
        | _ => raise ERR "prepare" "body evidence is not equality"
      val (head,left) = case G.view graph partial of
          G.Application pair => pair
        | _ => raise ERR "prepare" "body equality has no operator"
      val _ = if left = #body captured then () else
        raise ERR "prepare" "body evidence is not about the lambda body"
      val _ = case G.view graph head of G.Constant id =>
          if KernelSig.id_compare (id,#Name (Term.dest_thy_constid
              boolSyntax.equality)) = EQUAL then () else
            raise ERR "prepare" "different equality declaration"
        | _ => raise ERR "prepare" "nonconstant equality head"
      (* F inventories the whole fixed local P context, closed law, sole
         final INST and lifted lambda equality BEFORE policies and freeze.
         Its owner scope is original S, not a renewed body-frame owner. *)
      val pre_request : F.request =
        {graph = graph,scope = owner,sources = sources,work = work,
         ordinal = ordinal,body_scope = body_scope,
         declaring_scope = #node_frame captured,old_lambda = #node captured,
         binder = #binder captured,equality = equality,left = left,
         right = right}
      val preflight = case admission of
          NONE => F.prepare pre_request
        | SOME focus => F.prepare_admitted
            {request = pre_request,admission = focus}
      val ceiling = IntInf.fromInt (W.work_limit work)
      fun plus a b = IntInf.min (ceiling+1,a+b)
      fun times a b = IntInf.min (ceiling+1,a*b)
      val memo = ref ([] : (G.node * size) list)
      fun lookup node [] = NONE
        | lookup node ((old,value)::rest) =
            (charge 1;if node = old then SOME value
             else lookup node rest)
      fun type_weight ty =
        let
          fun walk [] total = total
            | walk (pending::more) total =
              (charge 1;case pending of [] => walk more total
               | current::rest =>
                 let val next = plus total 1
                     val _ = if next <= ceiling then () else
                       raise ERR "prepare" "type annotation exceeds Work"
                 in if Type.is_vartype current then walk (rest::more) next
                    else walk (#2 (Type.dest_type current)::rest::more) next
                 end)
        in walk [[ty]] 0 end
      fun visit fixed child =
        let
          val _ = charge 1
          val node = G.closure_child_node graph fixed child
        in case lookup node (!memo) of SOME value => value
         | NONE =>
          let
            val ty = type_weight (G.type_of graph node)
            val value = case G.view graph node of
                G.Application _ =>
                  let val (f,x) =
                        G.closure_application_children graph fixed child
                      val a = visit fixed f val b = visit fixed x
                  in {raw = plus 1 (plus (#raw a) (#raw b)),
                      inc = plus 1 (plus (#inc a) (#inc b)),
                      ann = plus ty (plus (#ann a) (#ann b)),ty = ty}
                  end
              | G.AdmittedBinder _ =>
                  let val nested = G.closure_child_binder graph fixed child
                      val d = G.binder_closure_data graph fixed nested
                      val bt = type_weight (G.type_of graph (#binder d))
                      val b = visit fixed
                        (G.binder_closure_body graph fixed nested)
                  in {raw = plus 1 (#raw b),inc = plus 2 (#inc b),
                      ann = plus ty (plus bt (#ann b)),ty = ty} end
              | G.OpaqueRetained => raise ERR "prepare"
                  "unrecorded opaque body annotations"
              | _ => {raw = 1,inc = 1,ann = ty,ty = ty}
            val _ = charge 1
            val _ = memo := (node,value) :: !memo
          in value end
        end
      val old = visit (#node_frame captured)
        (G.closure_root graph (#node_frame captured) (#node captured))
      val rhs = visit body_scope (G.closure_root graph body_scope right)
      val bt = type_weight (G.type_of graph (#binder captured))
      val new : size =
        {raw = plus 1 (#raw rhs),inc = plus 2 (#inc rhs),
         ann = plus (#ty old) (plus bt (#ann rhs)),ty = #ty old}
      (* ALPHA(old,ABS-left) may be LARGER than the final equation when the
         body shrinks. Likewise ALPHA(ABS-right,target) uses two outputs.
         Repeated raw/binder/type incidences are admitted separately. *)
      fun equation (a : size) (b : size) =
        {raw = plus 3 (plus (#raw a) (#raw b)),
         inc = plus 3 (plus (#inc a) (#inc b)),
         ann = plus 6 (plus (times 3 (#ty a))
           (plus (#ann a) (#ann b))),ty = 1} : size
      val equations = [equation old old,equation new new,
                       equation old new,equation old new]
      fun check (value : size) =
        if #raw value <= IntInf.fromInt (#template_limit limits) andalso
            #inc value <= IntInf.fromInt (#template_limit limits) then () else
          raise ERR "prepare" "ALPHA/TRANS footprint exceeds template cap"
      val _ = List.app check equations
      val amount = List.foldl (fn (value : size,total) =>
        plus total (plus (#raw value)
          (plus (#inc value) (#ann value)))) 0 equations
      val _ = if amount > 0 andalso amount <= ceiling then () else
        raise ERR "prepare" "lift footprint exceeds original Work"
      val token = W.reserve work
        {role = W.ClosedRecord,ordinal = ordinal,amount = IntInf.toInt amount}
      val _ = W.consume work token (IntInf.toInt amount)
      val _ = List.app check_type (F.policy_types pre_request preflight)
      (* Construct ONLY from the actual retained binder/body frames. A
         rehomed closure creates its result in the genuine declaring frame
         and uses G's checked rehome, never a fabricated Raw origin. *)
      val first = G.recorded_abstraction graph
        (#declaring_scope captured) (#output_limit limits)
        {binder = #binder captured,body = right,body_frame = body_scope}
      val target = if #node_frame captured = #declaring_scope captured
        then first else #node (G.rehome graph (#node_frame captured) first)
      val block = P.freeze_with_closed graph
        {scope = body_scope,roots = [equality],sources = [],
         closed_facts = [body_fact],template_limit = #template_limit limits}
    in Plan {request = request,captured = captured,equality = equality,
       target = target,block = block} end)

  fun prepare request = prepare_internal NONE request
  fun prepare_admitted {graph,scope,sources,work,ordinal,admission,
                         body_fact,check_type} =
    let val d = A.describe_for
          {graph = graph,scope = scope,sources = sources,work = work} admission
        val binder = G.closure_child_binder graph scope (#child d)
    in prepare_internal (SOME admission)
      {graph = graph,caller = scope,scope = scope,sources = sources,
       work = work,ordinal = ordinal,binder = binder,body_fact = body_fact,
       check_type = check_type} end
    handle primary => (W.close work;raise primary)

  fun execute (Plan {request = {graph,work,body_fact,...},captured,
                     equality,target,block}) =
    W.with_step work (fn () =>
      let
        val edge = P.closed block body_fact
        (* Exactly one local final INST outside the captured binder.
           The actual body equality has NO Source assumptions. *)
        val body = P.realize block equality edge
        val _ = clean_closed "execute" body
        val abstraction = Thm.ABS (#binder_term captured) body
        val (a,b) = Term.dest_eq (Thm.concl abstraction)
        val left = Thm.ALPHA (G.representative graph (#node captured)) a
        val right = Thm.ALPHA b (G.representative graph target)
        val tail = Thm.TRANS abstraction right
        val theorem = Thm.TRANS left tail
        val _ = clean_closed "execute" theorem
      in Conversion {source = #node captured,target = target,
        theorem = theorem} end)

  fun endpoints (Conversion conversion) = conversion
  structure RP=SmtReplayResourcePolicy
  structure NC=SmtReplayNativeContract
  structure I=SmtReplayImport
  type policy_request=
    {graph:G.graph,scope:G.scope,sources:S.sources,work:W.portfolio,
     ordinal:int,admission:A.policy_focus,body_fact:P.closed_fact,
     native_contract:NC.contract,profiles:G.policy_opaque_profile list,
     check_type:Type.hol_type->unit}
  type policy_common={request:policy_request,captured:captured}
  datatype policy_plan=PolicyPlan of
    {common:policy_common,original:Thm.thm,imported:G.source,
     opened:G.source,target:G.node}
  datatype policy_conversion=PolicyConversion of
    {plan:policy_plan,theorem:Thm.thm}
  fun prepare_admitted_with_policy (request as
      {graph,scope,sources,work,ordinal,admission,body_fact,native_contract,
       profiles,check_type}:policy_request)=
    W.with_step work (fn()=>
      let
        val limits=W.semantic_policy work
        val native=NC.for_work native_contract
        val finite= #semantic_limits native
        val type_cap=IntInf.fromInt (#type_work_limit native)
        val used=ref (0:IntInf.int)
        fun debit amount=
          if amount>=0 andalso !used+amount<=type_cap then
            (W.spend_policy work amount;used:= !used+amount)
          else raise ERR "policy_prepare" "native planning allowance exhausted"
        val _=if ordinal>=0 then () else
          raise ERR "policy_prepare" "negative lambda ordinal"
        val d=A.describe_with_policy_for
          {graph=graph,scope=scope,sources=sources,work=work} admission
        val source_cap=case #category d of A.Original=> #input_limit finite
          | A.Generated=> #output_limit finite
          | A.Auxiliary=> #template_limit finite
        val binder=G.closure_child_binder graph scope (#child d)
        val captured=G.binder_closure_data graph scope binder
        val common:policy_common={request=request,captured=captured}
        fun tick ()=debit 1
        val body_scope= #body_frame captured
        val equality=P.closed_node body_fact
        val original=P.closed_original body_fact
        val (partial,right)=case G.view graph equality of
            G.Application p=>p
          | _=>raise ERR "policy_prepare" "body fact is not equality"
        val (head,left)=case G.view graph partial of
            G.Application p=>p
          | _=>raise ERR "policy_prepare" "body equality has no head"
        val _=if left= #body captured then () else
          raise ERR "policy_prepare" "body fact is not about the lambda body"
        val _=case G.view graph head of G.Constant id=>
            if KernelSig.id_compare (id,#Name (Term.dest_thy_constid
                boolSyntax.equality))=EQUAL then () else
              raise ERR "policy_prepare" "different equality declaration"
          | _=>raise ERR "policy_prepare" "nonconstant equality head"
        val (imported,opened)=G.imported_opened_source graph
          body_scope (Thm.concl original) equality
        fun plus a b=
          if a>=0 andalso b>=0 andalso a+b<=type_cap then a+b else
            raise ERR "policy_prepare" "native repeated Type/portfolio ceiling"
        val types=ref ([]:Type.hol_type list)
        val type_memo=ref ([]:(Type.hol_type*IntInf.int) list)
        fun lookup same key []=NONE
          | lookup same key ((old,value)::rest)=
              (tick ();if same (key,old) then SOME value
               else lookup same key rest)
        fun weight ty=case lookup Portable.pointer_eq ty (!type_memo) of
            SOME n=>n
          | NONE=>
              let fun walk [] total=total
                    | walk (pending::more) total=
                        (tick ();case pending of []=>walk more total
                         | current::rest=>
                             let val next=plus total 1
                             in if Type.is_vartype current
                               then walk (rest::more) next else
                               walk (#2 (Type.dest_type current)::rest::more)
                                 next
                             end)
                  val n=walk [[ty]] 0
                  val _=types:=ty:: !types
                  val _=type_memo:=(ty,n):: !type_memo
              in n end
        val memo=ref ([]:(G.node*size) list)
        fun inspect fixed child=
          let val _=tick ()
              val node=G.closure_child_node graph fixed child
          in case lookup (op =) node (!memo) of SOME value=>value
           | NONE=>
              let val ty=weight (G.type_of graph node)
                  fun opaque []=raise ERR "policy_prepare"
                        "opaque syntax lacks a genuine policy profile"
                    | opaque (profile::rest)=
                        let val _=tick ()
                            val p=G.opaque_profile_data_with_policy graph
                              fixed profile
                        in if #node p=node then
                          (List.app (fn t=>ignore (weight t)) (#types p);
                           {raw= #raw p,inc= #inc p,ann= #ann p,ty= #ty p})
                          else opaque rest end
                  val value:size=case G.view graph node of
                      G.Application _=>
                        let val (f,x)=
                              G.closure_application_children graph fixed child
                            val a=inspect fixed f val b=inspect fixed x
                        in {raw=1+ #raw a+ #raw b,inc=1+ #inc a+ #inc b,
                            ann=plus ty (plus (#ann a) (#ann b)),ty=ty} end
                    | G.AdmittedBinder _=>
                        let val closure=
                              G.closure_child_binder graph fixed child
                            val b=G.binder_closure_data graph fixed closure
                            val bt=weight (G.type_of graph (#binder b))
                            val subtree=inspect fixed
                              (G.binder_closure_body graph fixed closure)
                        in {raw=1+ #raw subtree,inc=2+ #inc subtree,
                            ann=plus ty (plus bt (#ann subtree)),ty=ty} end
                    | G.OpaqueRetained=>opaque profiles
                    | _=>{raw=1,inc=1,ann=ty,ty=ty}
                  val _=if #ann value<=type_cap then () else
                    raise ERR "policy_prepare" "annotation ceiling exceeded"
                  val _=memo:=(node,value):: !memo
              in value end
          end
        fun metric fixed node=inspect fixed
          (G.closure_root graph fixed node)
        fun check label native_cap metadata (value:size)=
          if #raw value<=IntInf.fromInt native_cap andalso
              #inc value<=IntInf.fromInt native_cap andalso
              RP.allows metadata (#raw value) andalso
              RP.allows metadata (#inc value) then () else
            raise ERR "policy_prepare" (label^" exceeds native/metadata cap")
        val old=metric (#node_frame captured) (#node captured)
        val lhs=metric body_scope left val rhs=metric body_scope right
        val eq=metric body_scope equality
        val _=check "source lambda" source_cap (#source_limit d) old
        val _=check "source body" source_cap (#source_limit d) lhs
        val _=check "body right" (#output_limit finite)
          (#output_limit limits) rhs
        val _=check "body equality" (#template_limit finite)
          (#template_limit limits) eq
        val bt=weight (G.type_of graph (#binder captured))
        val result:size={raw=1+ #raw rhs,inc=2+ #inc rhs,
          ann=plus (#ty old) (plus bt (#ann rhs)),ty= #ty old}
        val _=check "lifted lambda" (#output_limit finite)
          (#output_limit limits) result
        fun equation (a:size) (b:size):size=
          {raw=3+ #raw a+ #raw b,inc=3+ #inc a+ #inc b,
           ann=plus 6 (plus (3* #ty a) (plus (#ann a) (#ann b))),ty=1}
        val lifted=[equation old old,equation result result,
                    equation old result,equation old result]
        val _=List.app (check "lift equation" (#template_limit finite)
          (#template_limit limits)) lifted
        (* Actual retained proof operands are admitted too. These public
           count-only traversals grant no binding or endpoint authority. *)
        fun original_input theorem=
          let val _=tick () val term=Thm.concl theorem
              val cap=IntInf.fromInt (#template_limit finite)
              val _=if null (Thm.hyp theorem) then () else
                raise ERR "policy_prepare" "surviving local hypotheses"
              fun walk [] raw inc ann=
                    {raw=raw,inc=inc,ann=ann,ty=1}:size
                | walk (current::rest) raw inc ann=
                    let val _=tick ()
                        val raw=raw+1 val inc=inc+1
                        val _=if raw<=cap andalso inc<=cap then () else
                          raise ERR "policy_prepare"
                            "actual proof input syntax ceiling"
                        val ty=Term.type_of current
                        val annotation=weight ty
                        val ann=plus ann annotation
                    in if Term.is_comb current then
                        let val (f,x)=Term.dest_comb current
                        in walk (f::x::rest) raw inc ann end
                      else if Term.is_abs current then
                        let val (domain,_)=Type.dom_rng ty
                            val bt=weight domain
                            val _=if inc+1<=cap then () else
                              raise ERR "policy_prepare"
                                "actual proof binder slot ceiling"
                            val body=I.count_body current
                        in walk (body::rest) raw (inc+1) (plus ann bt) end
                      else walk rest raw inc ann end
          in walk [term] 0 0 0 end
        val actual_inputs=List.map original_input
          [original,#bridge imported,#bridge opened]
        val bridges=[equation eq eq,equation eq eq,equation eq eq,eq]
        val _=List.app (check "body bridge" (#template_limit finite)
          (#template_limit limits)) bridges
        val portfolio=old::lhs::rhs::eq::result::lifted@bridges@actual_inputs
        val amount=List.foldl (fn (v:size,n)=>
          plus n (plus (#raw v) (plus (#inc v) (#ann v)))) 0 portfolio
        val _=if amount>0 andalso !used+amount<=type_cap then () else
          raise ERR "policy_prepare" "native lift portfolio exceeds allowance"
        val token=W.reserve_policy work
          {role=W.ClosedRecord,ordinal=ordinal,amount=amount}
        val _=W.consume_policy work token amount
        val _=used:= !used+amount
        val _=List.app check_type (List.rev (!types))
        val first=G.recorded_abstraction_with_policy graph
          (#declaring_scope captured)
          (RP.AtMost (IntInf.fromInt (#output_limit finite)))
          {binder= #binder captured,body=right,body_frame=body_scope}
        val target=if #node_frame captured= #declaring_scope captured then
            first else #node (G.rehome graph
              (#node_frame captured) first)
      in PolicyPlan {common=common,original=original,imported=imported,
        opened=opened,target=target} end)
  fun execute_with_policy (plan as PolicyPlan
      {common,original,imported,opened,target,...})=
    let val {request={graph,work,...},captured}=common
    in W.with_step work (fn()=>
      let val bridge=Thm.TRANS (#bridge imported) (#bridge opened)
          val body=Thm.EQ_MP bridge original
          val _=clean_closed "policy_execute" body
          val abstraction=Thm.ABS (#binder_term captured) body
          val (a,b)=Term.dest_eq (Thm.concl abstraction)
          val left=Thm.ALPHA (G.representative graph (#node captured)) a
          val right=Thm.ALPHA b (G.representative graph target)
          val tail=Thm.TRANS abstraction right
          val theorem=Thm.TRANS left tail
          val _=clean_closed "policy_execute" theorem
      in PolicyConversion {plan=plan,theorem=theorem} end) end
  fun endpoints_with_policy_for _
      (PolicyConversion {plan=PolicyPlan {common,target,...},theorem})=
    {source= #node (#captured common),target=target,theorem=theorem}

  datatype canonical_policy_plan=CanonicalPolicyPlan of
    {common:policy_common,original:Thm.thm,target:G.node,
     condition:G.node option}
  datatype canonical_policy_conversion=CanonicalPolicyConversion of
    {plan:canonical_policy_plan,theorem:Thm.thm}
  datatype conditional_policy_plan=ConditionalPolicyPlan of
    canonical_policy_plan
  datatype conditional_policy_conversion=ConditionalPolicyConversion of
    canonical_policy_conversion
  fun prepare_canonical_policy conditional (request as
      {graph,scope,sources,work,ordinal,admission,body_fact,native_contract,
       profiles,check_type}:policy_request)=
    W.with_step work (fn()=>
      let
        val limits=W.semantic_policy work
        val native=NC.for_work native_contract
        val finite= #semantic_limits native
        val type_cap=IntInf.fromInt (#type_work_limit native)
        val used=ref (0:IntInf.int)
        fun debit amount=
          if amount>=0 andalso !used+amount<=type_cap then
            (W.spend_policy work amount;used:= !used+amount)
          else raise ERR "policy_prepare" "native planning allowance exhausted"
        val _=if ordinal>=0 then () else
          raise ERR "policy_prepare" "negative lambda ordinal"
        val d=A.describe_with_policy_for
          {graph=graph,scope=scope,sources=sources,work=work} admission
        val source_cap=case #category d of A.Original=> #input_limit finite
          | A.Generated=> #output_limit finite
          | A.Auxiliary=> #template_limit finite
        val binder=G.closure_child_binder graph scope (#child d)
        val captured=G.binder_closure_data graph scope binder
        val common:policy_common={request=request,captured=captured}
        fun tick ()=debit 1
        val body_scope= #body_frame captured
        val statement=P.closed_node body_fact
        val (condition,equality)=if conditional then
            let
              val (partial,equality)=case G.view graph statement of
                  G.Application pair=>pair
                | _=>raise ERR "conditional_prepare"
                    "body fact is not a conditional equality"
              val (head,condition)=case G.view graph partial of
                  G.Application pair=>pair
                | _=>raise ERR "conditional_prepare"
                    "body fact has no implication head"
              val _=case G.view graph head of G.Constant id=>
                  if KernelSig.id_compare
                      (id,#Name (Term.dest_thy_constid
                        boolSyntax.implication))=EQUAL then () else
                    raise ERR "conditional_prepare"
                      "different implication declaration"
                | _=>raise ERR "conditional_prepare"
                    "nonconstant implication head"
            in (SOME condition,equality) end
          else (NONE,statement)
        val original=P.closed_original body_fact
        val (partial,right)=case G.view graph equality of
            G.Application p=>p
          | _=>raise ERR "policy_prepare" "body fact is not equality"
        val (head,left)=case G.view graph partial of
            G.Application p=>p
          | _=>raise ERR "policy_prepare" "body equality has no head"
        val _=if left= #body captured then () else
          raise ERR "policy_prepare" "body fact is not about the lambda body"
        val _=case G.view graph head of G.Constant id=>
            if KernelSig.id_compare (id,#Name (Term.dest_thy_constid
                boolSyntax.equality))=EQUAL then () else
              raise ERR "policy_prepare" "different equality declaration"
          | _=>raise ERR "policy_prepare" "nonconstant equality head"
        fun plus a b=
          if a>=0 andalso b>=0 andalso a+b<=type_cap then a+b else
            raise ERR "policy_prepare" "native repeated Type/portfolio ceiling"
        val types=ref ([]:Type.hol_type list)
        val type_memo=ref ([]:(Type.hol_type*IntInf.int) list)
        fun lookup same key []=NONE
          | lookup same key ((old,value)::rest)=
              (tick ();if same (key,old) then SOME value
               else lookup same key rest)
        fun weight ty=case lookup Portable.pointer_eq ty (!type_memo) of
            SOME n=>n
          | NONE=>
              let fun walk [] total=total
                    | walk (pending::more) total=
                        (tick ();case pending of []=>walk more total
                         | current::rest=>
                             let val next=plus total 1
                             in if Type.is_vartype current
                               then walk (rest::more) next else
                               walk (#2 (Type.dest_type current)::rest::more)
                                 next
                             end)
                  val n=walk [[ty]] 0
                  val _=types:=ty:: !types
                  val _=type_memo:=(ty,n):: !type_memo
              in n end
        val opaque_used=ref false
        val memo=ref ([]:((G.node*G.scope)*size) list)
        fun inspect fixed child=
          let val _=tick ()
              val node=G.closure_child_node graph fixed child
              val effective=G.closure_child_scope graph fixed child
          in case lookup (op =) (node,effective) (!memo) of SOME value=>value
           | NONE=>
              let val ty=weight (G.type_of graph node)
                  fun opaque []=raise ERR "policy_prepare"
                        "opaque syntax lacks a genuine policy profile"
                    | opaque (profile::rest)=
                        let val _=tick ()
                        in case G.opaque_profile_for_node_with_policy
                            graph effective node profile of
                            NONE=>opaque rest
                          | SOME p=>
                            (opaque_used:=true;
                             List.app (fn t=>ignore (weight t)) (#types p);
                             {raw= #raw p,inc= #inc p,ann= #ann p,ty= #ty p})
                        end
                  val value:size=case G.view graph node of
                      G.Application _=>
                        let val (f,x)=
                              G.closure_application_children graph fixed child
                            val a=inspect fixed f val b=inspect fixed x
                        in {raw=1+ #raw a+ #raw b,inc=1+ #inc a+ #inc b,
                            ann=plus ty (plus (#ann a) (#ann b)),ty=ty} end
                    | G.AdmittedBinder _=>
                        let val closure=
                              G.closure_child_binder graph fixed child
                            val b=G.binder_closure_data graph fixed closure
                            val bt=weight (G.type_of graph (#binder b))
                            val subtree=inspect fixed
                              (G.binder_closure_body graph fixed closure)
                        in {raw=1+ #raw subtree,inc=2+ #inc subtree,
                            ann=plus ty (plus bt (#ann subtree)),ty=ty} end
                    | G.OpaqueRetained=>opaque profiles
                    | _=>{raw=1,inc=1,ann=ty,ty=ty}
                  val _=if #ann value<=type_cap then () else
                    raise ERR "policy_prepare" "annotation ceiling exceeded"
                  val _=memo:=((node,effective),value):: !memo
              in value end
          end
        fun metric fixed node=inspect fixed
          (G.closure_root graph fixed node)
        fun check label native_cap metadata (value:size)=
          if #raw value<=IntInf.fromInt native_cap andalso
              #inc value<=IntInf.fromInt native_cap andalso
              RP.allows metadata (#raw value) andalso
              RP.allows metadata (#inc value) then () else
            raise ERR "policy_prepare" (label^" exceeds native/metadata cap")
        val old=metric (#node_frame captured) (#node captured)
        val lhs=metric body_scope left val rhs=metric body_scope right
        val eq=metric body_scope equality
        val _=check "source lambda" source_cap (#source_limit d) old
        val _=check "source body" source_cap (#source_limit d) lhs
        val _=check "body right" (#output_limit finite)
          (#output_limit limits) rhs
        val _=check "body equality" (#template_limit finite)
          (#template_limit limits) eq
        val bt=weight (G.type_of graph (#binder captured))
        val result:size={raw=1+ #raw rhs,inc=2+ #inc rhs,
          ann=plus (#ty old) (plus bt (#ann rhs)),ty= #ty old}
        val _=check "lifted lambda" (#output_limit finite)
          (#output_limit limits) result
        fun equation (a:size) (b:size):size=
          {raw=3+ #raw a+ #raw b,inc=3+ #inc a+ #inc b,
           ann=plus 6 (plus (3* #ty a) (plus (#ann a) (#ann b))),ty=1}
        val lifted=[equation old old,equation result result,
                    equation old result,equation old result]
        val _=List.app (check "lift equation" (#template_limit finite)
          (#template_limit limits)) lifted
        (* This variant accepts only an already exact graph FV inventory.
           Opening an opaque condition needs its own pre-effect bridge
           portfolio; record_opened_view is not a metadata observation. *)
        val condition_portfolio=case condition of NONE=>[]
          | SOME antecedent=>
            let
              val value=metric body_scope antecedent
              val _=check "lambda condition" (#template_limit finite)
                (#template_limit limits) value
              val variables=case G.free_variable_nodes graph antecedent of
                  SOME variables=>variables
                | NONE=>raise ERR "conditional_prepare"
                    "condition needs an admitted exact free-variable view"
              val _=List.app (fn variable=>
                (tick ();if variable= #binder captured then
                   raise ERR "conditional_prepare"
                     "condition depends on the actual bound variable"
                 else ())) variables
              val native=G.representative graph antecedent
              val _=if Term.free_in
                  (#binder_term captured) native then
                  raise ERR "conditional_prepare"
                    "condition captures the native binder atom"
                else ()
              (* UNDISCH's ASSUME input contributes E twice. UNDISCH,
                 ABS and both TRANS results retain exactly E. DISCH
                 creates the final closed implication. Boolean
                 implication has the same annotation profile as Boolean
                 equality, including its two application nodes. *)
              val final=equation old result
              val discharged=equation value final
              val _=check "conditional lift statement"
                (#template_limit finite) (#template_limit limits) discharged
            in [value,value,value,value,value,value,discharged] end
        (* Actual retained proof operands are admitted too. These public
           count-only traversals grant no binding or endpoint authority. *)
        fun original_input theorem=
          let val _=tick () val term=Thm.concl theorem
              val cap=IntInf.fromInt (#template_limit finite)
              val _=if null (Thm.hyp theorem) then () else
                raise ERR "policy_prepare" "surviving local hypotheses"
              fun walk [] raw inc ann=
                    {raw=raw,inc=inc,ann=ann,ty=1}:size
                | walk (current::rest) raw inc ann=
                    let val _=tick ()
                        val raw=raw+1 val inc=inc+1
                        val _=if raw<=cap andalso inc<=cap then () else
                          raise ERR "policy_prepare"
                            "actual proof input syntax ceiling"
                        val ty=Term.type_of current
                        val annotation=weight ty
                        val ann=plus ann annotation
                    in if Term.is_comb current then
                        let val (f,x)=Term.dest_comb current
                        in walk (f::x::rest) raw inc ann end
                      else if Term.is_abs current then
                        let val (domain,_)=Type.dom_rng ty
                            val bt=weight domain
                            val _=if inc+1<=cap then () else
                              raise ERR "policy_prepare"
                                "actual proof binder slot ceiling"
                            val body=I.count_body current
                        in walk (body::rest) raw (inc+1) (plus ann bt) end
                      else walk rest raw inc ann end
          in walk [term] 0 0 0 end
        val actual_inputs=List.map original_input [original]
        (* Direct canonical proof needs no import bridge, TRANS of import
           receipts, or EQ_MP. The remaining actual ABS/ALPHA/TRANS portfolio
           and full surviving-Hyp/Type input gates are retained. *)
        val portfolio=old::lhs::rhs::eq::result::
          lifted@actual_inputs@condition_portfolio
        val amount=List.foldl (fn (v:size,n)=>
          plus n (plus (#raw v) (plus (#inc v) (#ann v)))) 0 portfolio
        val _=if amount>0 andalso !used+amount<=type_cap then () else
          raise ERR "policy_prepare" "native lift portfolio exceeds allowance"
        val token=W.reserve_policy work
          {role=W.ClosedRecord,ordinal=ordinal,amount=amount}
        val _=W.consume_policy work token amount
        val _=used:= !used+amount
        val _=List.app check_type (List.rev (!types))
        val first=if !opaque_used then
          G.recorded_abstraction_with_profile_policy graph
            (#declaring_scope captured)
            {maximum= #output_limit limits,native_limit= #output_limit finite,
             type_work_limit= #type_work_limit native,
             binder= #binder captured,body=right,body_frame=body_scope,
             profiles=profiles,step=tick}
          else G.recorded_abstraction_with_policy graph
            (#declaring_scope captured)
            (RP.AtMost (IntInf.fromInt (#output_limit finite)))
            {binder= #binder captured,body=right,body_frame=body_scope}
        val target=if #node_frame captured= #declaring_scope captured then
            first else #node (G.rehome graph
              (#node_frame captured) first)
      in CanonicalPolicyPlan {common=common,original=original,
           target=target,condition=condition} end)
  fun prepare_canonical_admitted_with_policy request=
    prepare_canonical_policy false request
  fun prepare_conditional_admitted_with_policy request=
    ConditionalPolicyPlan (prepare_canonical_policy true request)
  fun execute_canonical_with_policy (plan as CanonicalPolicyPlan
      {common,original,target,condition,...})=
    let val {request={graph,work,...},captured}=common
    in W.with_step work (fn()=>
      let val _=clean_closed "policy_execute" original
          val body=case condition of NONE=>original
            | SOME _=>Drule.UNDISCH original
          val abstraction=Thm.ABS (#binder_term captured) body
          val (a,b)=Term.dest_eq (Thm.concl abstraction)
          val left=Thm.ALPHA (G.representative graph (#node captured)) a
          val right=Thm.ALPHA b (G.representative graph target)
          val tail=Thm.TRANS abstraction right
          val lifted=Thm.TRANS left tail
          val theorem=case condition of NONE=>lifted
            | SOME antecedent=>
                Thm.DISCH (G.representative graph antecedent) lifted
          val _=clean_closed "policy_execute" theorem
      in CanonicalPolicyConversion {plan=plan,theorem=theorem} end) end
  fun endpoints_canonical_with_policy_for _ (CanonicalPolicyConversion
      {plan=CanonicalPolicyPlan {common,target,...},theorem})=
    {source= #node (#captured common),target=target,theorem=theorem}

  fun execute_conditional_with_policy (ConditionalPolicyPlan plan)=
    ConditionalPolicyConversion (execute_canonical_with_policy plan)
  fun endpoints_conditional_with_policy_for expected
      (ConditionalPolicyConversion converted)=
     let
       val {source,target,theorem}=
         endpoints_canonical_with_policy_for expected converted
       val CanonicalPolicyConversion
         {plan=CanonicalPolicyPlan {condition,...},...}=converted
       val antecedent=case condition of SOME node=>node
         | NONE=>raise ERR "conditional_endpoints"
             "missing condition"
     in {condition=antecedent,source=source,target=target,theorem=theorem} end

  fun conditional_native_contract_with_policy_for _
      (ConditionalPolicyConversion (CanonicalPolicyConversion
        {plan=CanonicalPolicyPlan {common,...},...})) =
    #native_contract (#request common)
end
