(* Reuse the genuine alpha-leaf and named congruence proof programmes. *)
structure SmtLib_GraphCheckedOpening :> SmtLib_GraphCheckedOpening =
struct
  structure G = SmtReplayGraph
  structure W = SmtReplayInvocationWork
  structure Scope = SmtReplayOwnedScopeReceipt
  structure P = SmtReplayProof
  structure C = SmtReplayCanonGraph
  structure Core = SmtReplayOwnedLargeProofCore
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphCheckedOpening"
  datatype task = Visit of G.node * G.node
    | Join of {original:G.node,opened:G.node,
               left:G.node * G.node,right:G.node * G.node}
  fun compare_pair ((a,b),(c,d)) =
    case Int.compare (a,c) of EQUAL => Int.compare (b,d) | order => order

  fun bridge_internal generated finish work
      {frame,original,opened,native_contract,profiles,ordinal,check_type} =
    ((let
      val owner = Scope.description_with_policy_for work frame
      val graph = #graph owner val scope = #scope owner
      fun registered (left,right) =
        let
          val source = G.cached_opened_view graph scope left
          val _ = if #node source=right then () else
            raise ERR "bridge" "different registered opening endpoint"
        in source end
      fun action compute = W.with_step work (fn () =>
        compute (fn () => W.spend_policy work 1))
      fun cut fact =
        let
          val saved = P.closed_fact_cut_with_policy_for work
            {frame=frame,fact=fact}
        in action (fn observe =>
          C.graph_closed_fact_cut_with_policy work
            {cut=saved,observe=observe}) end
      fun close recipe =
        let
          val actual_ordinal = action (fn observe =>
            (observe ();W.unused_policy_ordinal work
              {role=W.FinalFreeze,minimum=ordinal}))
        in
          Core.execute_with_policy work
            (Core.prepare_in_scope_with_policy work
              {frame=frame,conversion=recipe,ordinal=actual_ordinal,
               native_contract=native_contract,profiles=profiles,
               check_type=check_type})
        end
      fun closed_cut recipe =
        let val result = close recipe
            val fact = P.completed_policy_source_realization_closed_fact_for
              work
              (Core.realization_with_policy_for result)
        in cut fact end
      fun binder left right source =
        let
          val alpha = action (fn observe =>
            G.carrier_alpha_for_with_policy graph scope
              {original=left,source=source,step=observe})
          val capture = action (fn observe =>
            (observe ();G.prepare_scoped_profiled_metric graph scope
              {node=right,profiles=profiles}))
          val _ = ignore
            (G.alpha_metric_data_with_policy graph scope alpha capture)
          val plan = P.prepare_alpha_leaf_with_policy work
            {frame=frame,alpha=alpha,capture=capture,
             native_contract=native_contract,check_type=check_type}
          val fact = P.execute_alpha_leaf_with_policy work plan
        in cut fact end
      val memo = ref (Redblackmap.mkDict compare_pair)
      fun key (left,right) = (G.node_id left,G.node_id right)
      fun save pair recipe = action (fn observe =>
        (observe ();memo := Redblackmap.insert (!memo,key pair,recipe)))
      fun lookup pair = action (fn observe =>
        (observe ();Redblackmap.peek (!memo,key pair)))
      fun saved pair = case lookup pair of SOME recipe => recipe
        | NONE => raise ERR "bridge" "missing completed child proof"
      fun run [] = saved (original,opened)
        | run (Visit (pair as (left,right))::rest) =
            (case lookup pair of SOME _ => run rest
             | NONE =>
               let val source = action (fn observe =>
                     (observe ();registered pair))
               in if left=right then
                   let val recipe = action (fn observe =>
                         C.graph_identity graph scope
                           {observe=observe} left)
                   in save pair recipe;run rest end
                 else case (G.view graph left,G.view graph right) of
                     (G.Application (f,x),G.Application (g,y)) =>
                       run (Visit (f,g)::Visit (x,y)::
                         Join {original=left,opened=right,
                               left=(f,g),right=(x,y)}::rest)
                   | (G.OpaqueRetained,G.AdmittedBinder _) =>
                       (save pair (binder left right source);run rest)
                   | _ => raise ERR "bridge"
                       "registered opening has unsupported changed shape"
               end)
        | run (Join {original=left,opened=right,
                     left=operator,right=operand}::rest) =
            let
              val a = saved operator val b = saved operand
              val recipe = action (fn observe =>
                C.graph_application graph scope
                  {source=left,left=a,right=b,observe=observe})
              val recipe = closed_cut recipe
              val _ = save (left,right) recipe
            in run rest end
      val recipe = run [Visit (original,opened)]
      (* A canonical alpha fact or a completed parent cut already owns the
         exact closed conversion. Export that genuine slot, not another
         compact realization of the same equality. Generated metadata still
         needs its actual realization receipt. *)
      val direct = if generated then NONE else
        action (fn observe =>
          (observe ();case C.graph_conversions_for work recipe of
             [converted] =>
               if P.conversion_source converted=original andalso
                   P.conversion_target converted=opened then
                 (W.validate_policy_ordinal_minimum work ordinal;
                  SOME converted)
               else NONE
           | _ => NONE))
      val (result,conversion) = case direct of
          SOME converted => (NONE,converted)
        | NONE => let val result = close recipe
          in (SOME result,Core.conversion_with_policy_for work result) end
    in finish result conversion end)
     handle primary => (W.close work;raise primary))

  fun bridge_with_policy work input =
    bridge_internal false (fn _ => fn conversion => conversion) work input

  fun bridge_generated_with_policy work
      (input as {profiles,...}) =
    bridge_internal true (fn held => fn conversion =>
      let val result = case held of SOME result => result
            | NONE => raise ERR "bridge" "missing generated realization"
          val generated = W.with_step work (fn () =>
            (W.spend_policy work 1;
             P.policy_source_realization_generated_equality_for work
               (Core.realization_with_policy_for result)
               {profiles=profiles}))
      in {conversion=conversion,generated=generated} end)
      work input
end
