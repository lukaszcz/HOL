(* Canonical syntax only; no raw body provenance or proof authority issuance. *)
structure SmtReplayLambdaPreflight :> SmtReplayLambdaPreflight =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure A = SmtReplayFocusAdmission
  val _ = SmtReplayFocusAdmission.describe_for
  val ERR = Feedback.mk_HOL_ERR "SmtReplayLambdaPreflight"
  type request =
    {graph : G.graph,scope : G.scope,sources : S.sources,
     work : W.portfolio,ordinal : int,body_scope : G.scope,
     declaring_scope : G.scope,old_lambda : G.node,binder : G.node,
     equality : G.node,left : G.node,right : G.node}
  type admitted_request = {request : request,admission : A.focus}
  type size = {raw : IntInf.int,inclusive : IntInf.int,
               annotations : IntInf.int,ty : IntInf.int}
  datatype shape = Actual of Type.hol_type | Boolean | Arrow of shape * shape
  type summary =
    {compact_context : IntInf.int * IntInf.int,
     compact_law : IntInf.int * IntInf.int,
     actual_context : IntInf.int * IntInf.int * IntInf.int,
     actual_law : IntInf.int * IntInf.int * IntInf.int,
     body : IntInf.int * IntInf.int * IntInf.int,
     lambda_result : IntInf.int * IntInf.int * IntInf.int,
     reserved_annotations : IntInf.int,reserved_render_work : IntInf.int,
     surviving_hypotheses : int}
  datatype plan = Plan of
    {types : Type.hol_type list,generated : shape list,summary : summary}

  fun source_limit (request : request) admission limits =
    case admission of NONE => #input_limit (limits : W.limits)
    | SOME focus =>
      let val {graph,scope,sources,work,...} = request
      in #source_limit (A.describe_for
           {graph = graph,scope = scope,sources = sources,work = work} focus)
      end
  fun report (Plan {summary,...}) = summary

  fun prepare_internal admission (request as
      {graph,work,ordinal,body_scope,declaring_scope,old_lambda,binder,
       equality,left,right,...}) =
    let
      val limits = W.semantic_limits work
      val source_cap = source_limit request admission limits
      val _ = if ordinal >= 0 then () else
        raise ERR "prepare" "negative original closure ordinal"
      val ceiling = IntInf.fromInt (W.work_limit work)
      val node_ceiling = IntInf.fromInt (Int.max (#template_limit limits,
        Int.max (#input_limit limits,#output_limit limits)))
      (* Saturation is limit+1 in IntInf, never machine-int wraparound. *)
      fun sum cap a b = IntInf.min (cap+1,a+b)
      fun plus a b = sum ceiling a b
      fun times a b = IntInf.min (ceiling+1,a*b)
      fun raw_plus a b = sum node_ceiling a b
      fun charge n = W.spend work n
      (* Cached original graph admission precedes even the annotation walk.
         A saturated SOME(limit+1) is a refusal, not successful metadata. *)
      fun cached label cap node metric =
        (charge 1;case G.unfolded_nodes graph metric cap node of
           SOME count => if count <= cap then () else
             raise ERR "prepare" (label ^ " exceeds original metric cap")
         | NONE => raise ERR "prepare" (label ^ " has unknown metadata"))
      fun admit label cap node =
        (cached label cap node G.RawNodes;
         cached label cap node G.BinderInclusiveNodes)
      val _ = admit "source lambda" source_cap old_lambda
      val _ = admit "closed body equality" (#template_limit limits) equality
      val _ = admit "body left" source_cap left
      val _ = admit "body right" (#output_limit limits) right
      val types = ref ([] : Type.hol_type list)
      val type_memo = ref ([] : (Type.hol_type * IntInf.int) list)
      fun type_lookup ty [] = NONE
        | type_lookup ty ((old,count)::rest) =
            (charge 1;if Portable.pointer_eq (ty,old) then SOME count
             else type_lookup ty rest)
      fun type_size ty = case type_lookup ty (!type_memo) of
          SOME count => count
        | NONE =>
          let
            (* Borrow each argument spine, charging BEFORE its inspection.
               No Args@rest, whole list length or type constructor here. *)
            fun walk [] total = total
              | walk (pending::more) total =
                (charge 1;case pending of [] => walk more total
                 | current::rest =>
                   let val _ = charge 1
                       val total = plus total 1
                       val _ = if total <= ceiling then () else
                         raise ERR "prepare" "type shape exceeds Work"
                   in if Type.is_vartype current then walk (rest::more) total
                      else walk (#2 (Type.dest_type current)::rest::more)
                        total end)
            val count = walk [[ty]] 0
            val _ = charge 1
            val _ = type_memo := (ty,count) :: !type_memo
          in count end
      fun annotate node =
        let val _ = charge 1
            val ty = G.type_of graph node
            val count = type_size ty
            val _ = charge 1
            val _ = types := ty :: !types
        in count end
      val memo = ref ([] : (G.node * size) list)
      fun lookup node [] = NONE
        | lookup node ((old,value)::rest) =
            (charge 1;if old = node then SOME value else lookup node rest)
      fun visit caller child =
        let val _ = charge 1
            val node = G.closure_child_node graph caller child in
          case lookup node (!memo) of SOME value => value
          | NONE =>
            let
              val ty = annotate node
              val value = case G.view graph node of
                  G.Application _ =>
                    let val _ = charge 1
                        val (a,b) =
                          G.closure_application_children graph caller child
                        val l = visit caller a val r = visit caller b
                    in {raw = raw_plus 1 (raw_plus (#raw l) (#raw r)),
                        inclusive = raw_plus 1
                          (raw_plus (#inclusive l) (#inclusive r)),
                        annotations = plus ty
                          (plus (#annotations l) (#annotations r)),ty = ty}
                        : size end
                | G.AdmittedBinder _ =>
                    let
                      val _ = charge 1
                      val origin = G.closure_child_binder graph caller child
                      val d = G.binder_closure_data graph caller origin
                      val variable_ty = annotate (#binder d)
                      val _ = charge 1
                      val body = visit caller
                        (G.binder_closure_body graph caller origin)
                    in {raw = raw_plus 1 (#raw body),
                        inclusive = raw_plus 2 (#inclusive body),
                        annotations = plus ty
                          (plus variable_ty (#annotations body)),ty = ty}
                        : size end
                | G.OpaqueRetained => raise ERR "prepare"
                    "unknown body closure/type annotations"
                | _ => {raw = 1,inclusive = 1,annotations = ty,ty = ty}
                    : size
              val _ = charge 1
              val _ = memo := (node,value) :: !memo
            in value end
        end
      fun root caller node =
        (charge 1;visit caller (G.closure_root graph caller node))
      val old = root declaring_scope old_lambda
      val body = root body_scope equality
      fun saved node = case lookup node (!memo) of SOME value => value
        | NONE => raise ERR "prepare" "endpoint outside exact equality DAG"
      val rhs = saved right
      val binder_ty = annotate binder
      val lambda_ty = #ty old
      fun require label cap count =
        if count <= IntInf.fromInt cap then () else
          raise ERR "prepare" (label ^ " exceeds original contract")
      val _ = require "source raw" source_cap (#raw old)
      val _ = require "source binder" source_cap (#inclusive old)
      (* Exact P reachable grammar: applications recurse; binders are atoms.
         Each actual walk/spine/seen comparison is billed before inspection. *)
      fun seen node [] = false
        | seen node (old::rest) =
            (charge 1;old = node orelse seen node rest)
      val definitions = ref ([] : G.node list)
      fun walk [] _ = ()
        | walk (pending::more) visited =
          (charge 1;case pending of [] => walk more visited
           | node::rest =>
             (charge 1;
              if seen node visited then walk (rest::more) visited
              else case G.view graph node of
                  G.Application (a,b) =>
                    (charge 3;definitions := node :: !definitions;
                     walk ([a,b]::rest::more) (node::visited))
                | G.Constant _ =>
                    (charge 1;definitions := node :: !definitions;
                     walk (rest::more) (node::visited))
                | _ => walk (rest::more) (node::visited)))
      val _ = walk [[equality]] []
      (* One ClosedWitness name is the first leaf. Each new definition
         adds one conjunction join: raw3, exact type annotations9. *)
      val c_raw = ref (1 : IntInf.int) and c_ann = ref (1 : IntInf.int)
      val a_raw = ref (#raw body) and a_inc = ref (#inclusive body)
      val a_ann = ref (#annotations body)
      val generated = ref ([] : shape list)
      fun equality_types ty =
        [Arrow (Actual ty,Arrow (Actual ty,Boolean)),
         Arrow (Actual ty,Boolean)]
      fun definition node =
        let
          val _ = charge 1 val n = saved node
          val ty = G.type_of graph node val t = #ty n
          val (r,ann) = case G.view graph node of G.Constant _ =>
              (5,plus 6 (times 5 t))
            | G.Application (f,x) =>
                (7,plus 6 (plus (times 5 t)
                  (plus (#ty (saved f)) (#ty (saved x)))))
            | _ => raise ERR "prepare" "different P definition grammar"
          val _ = charge 2
          val _ = generated := equality_types ty @ !generated
          val _ = c_raw := raw_plus (!c_raw) (raw_plus r 3)
          val _ = c_ann := plus (!c_ann) (plus ann 9)
          val _ = a_raw := raw_plus (!a_raw)
            (raw_plus 6 (raw_plus (#raw n) (#raw n)))
          val _ = a_inc := raw_plus (!a_inc)
            (raw_plus 6 (raw_plus (#inclusive n) (#inclusive n)))
          (* Equality shell: (3+2t)+(2+t)+1 = 6+3t.
             Both actual definition endpoints have annotation A(n). *)
          val _ = a_ann := plus (!a_ann)
            (plus 15 (plus (times 3 t) (times 2 (#annotations n))))
        in () end
      val _ = List.app definition (!definitions)
      val compact_law_raw = raw_plus 4 (!c_raw)
      val compact_law_ann = plus 10 (!c_ann)
      val actual_law_raw = raw_plus 3 (raw_plus (!a_raw) (#raw body))
      val actual_law_inc = raw_plus 3
        (raw_plus (!a_inc) (#inclusive body))
      val actual_law_ann = plus 9 (plus (!a_ann) (#annotations body))
      val new_raw = raw_plus 1 (#raw rhs)
      val new_inc = raw_plus 2 (#inclusive rhs)
      val new_ann = plus lambda_ty
        (plus binder_ty (#annotations rhs))
      val result_raw = raw_plus 3 (raw_plus (#raw old) new_raw)
      val result_inc = raw_plus 3 (raw_plus (#inclusive old) new_inc)
      val result_ann = plus 6
        (plus (times 3 lambda_ty) (plus (#annotations old) new_ann))
      val _ = List.app (require "compact context/law"
        (#template_limit limits)) [!c_raw,compact_law_raw]
      (* P context, discharged law, body evidence and final equality are
         operational proof syntax, not the converted lambda result. *)
      val _ = List.app (require "realized proof raw/binder portfolio"
        (#template_limit limits))
        [!a_raw,!a_inc,actual_law_raw,actual_law_inc,
         #raw body,#inclusive body,result_raw,result_inc]
      val _ = List.app (require "converted lambda raw/binder result"
        (#output_limit limits)) [new_raw,new_inc]
      (* This exact sum is annotation inventory, NOT an estimated bound on
         private kernel/graph operations or a new symbol-byte allowance. *)
      val annotations = List.foldl (fn (n,total) => plus total n) 0
        [!c_ann,compact_law_ann,!a_ann,actual_law_ann,
         #annotations body,#annotations old,new_ann,result_ann]
      val _ = if annotations <= ceiling then () else
        raise ERR "prepare" "annotation inventory exceeds original Work"
      (* These exact Boolean operators occur in P's context/implication and
         final lambda equality; no types are constructed before reservation. *)
      val _ = charge 8
      val generated = equality_types (G.type_of graph old_lambda) @
        [Arrow (Boolean,Arrow (Boolean,Boolean)),Arrow (Boolean,Boolean),
         Boolean] @ !generated
      (* Reserve the actual future renderer/list work separately from term
         annotation multiplicity. Each Arrow visits two children, constructs
         an exact two-element argument spine, and one fun Type. Internal
         declaration lookup/symbol work is not certified by this inventory. *)
      fun render_work (Actual _) = (charge 1;1)
        | render_work Boolean = (charge 1;1)
        | render_work (Arrow (a,b)) =
            (charge 1;plus 4 (plus (render_work a) (render_work b)))
      fun pending_work [] total = total
        | pending_work (item::rest) total =
            (charge 1;pending_work rest (plus total
              (plus 2 (render_work item))))
      fun original_list_work [] total = total
        | original_list_work (_::rest) total =
            (charge 1;original_list_work rest (plus total 1))
      val render_cost = original_list_work (!types)
        (pending_work generated 0)
      val total = plus annotations render_cost
      val _ = if total <= ceiling then () else
        raise ERR "prepare" "syntax and renderer exceed original Work"
      val token = W.reserve work
        {role = W.LocalCarrier,ordinal = ordinal,amount = IntInf.toInt total}
      val _ = W.consume work token (IntInf.toInt total)
      val summary =
        {compact_context = (!c_raw,!c_ann),
         compact_law = (compact_law_raw,compact_law_ann),
         actual_context = (!a_raw,!a_inc,!a_ann),
         actual_law = (actual_law_raw,actual_law_inc,actual_law_ann),
         body = (#raw body,#inclusive body,#annotations body),
         lambda_result = (result_raw,result_inc,result_ann),
         reserved_annotations = annotations,reserved_render_work = render_cost,
         surviving_hypotheses = 0}
    in Plan {types = !types,generated = generated,summary = summary} end
    handle primary => (W.close work;raise primary)

  fun prepare request = prepare_internal NONE request
  fun prepare_admitted {request,admission} =
    prepare_internal (SOME admission) request

  fun policy_types (request : request) (Plan {types,generated,...}) =
    let
      fun render (Actual ty) = ty
        | render Boolean = Type.bool
        | render (Arrow (a,b)) =
            Type.mk_type ("fun",[render a,render b])
    in List.map render generated @ types end
    handle primary => (W.close (#work request);raise primary)
end
