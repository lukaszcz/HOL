structure SmtLib_GraphOwnedEmissions :> SmtLib_GraphOwnedEmissions =
struct
  structure W = SmtReplayInvocationWork
  structure GP = SmtLib_GraphPreprocess
  structure E = SmtLib_TranslationEmissions
  val _ = CPC_ProofReplay.graph_bounded_worker
  val _ = CPC_ProofReplay.graph_bounded_force_worker
  val _ = SmtLib_TranslationEmissions.emit
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphOwnedEmissions"
  datatype receipt = Receipt of
    {translation:SmtLib.translation,
     definitions:SmtLib.emitted_definition list}
  fun emit work preprocessing options =
    ((let val {receipt = emission,translation,strings} =
            E.emit options (GP.processed_goal preprocessing)
          val receipt = Receipt {translation = translation,
            definitions = #definitions (E.describe emission)}
      in {receipt = receipt,translation = translation,strings = strings} end)
     handle primary => (W.close work;raise primary))
  fun translation (Receipt {translation,...}) = translation
  fun selected (Receipt {definitions,...}) = definitions
  (* A producer failure closes the invocation Work. *)
  fun protect expected producer request =
    producer request handle primary => (W.close expected;raise primary)
  fun force_worker_for expected receipt =
    protect expected
      (CPC_ProofReplay.graph_bounded_force_worker (selected receipt))
  val _ = CPC_ProofReplay.graph_bounded_worker_with_clause
  (* The naming boundary supplies its actual per-rule cap and Work observer.
     Keep these separate from the legacy factories above: no default policy
     may replace the invocation's admission continuation. *)
  fun admitted_worker_for expected receipt admit =
    protect expected (CPC_ProofReplay.graph_bounded_worker_with_admission
      admit (selected receipt))
  fun admitted_clause_worker_for expected receipt admit =
    protect expected
      (CPC_ProofReplay.graph_bounded_worker_with_clause_admitted
        admit expected (selected receipt))
  val _ = Z3_ProofReplay.graph_bounded_local_law
  val _ = Z3_ProofReplay.graph_bounded_nnf
  fun z3_workers_for expected receipt proof =
    let val sources = W.original_sources expected
        val graph = SmtReplaySource.owning_graph sources
        val definitions = selected receipt
        val local_fixed = Z3_ProofReplay.graph_bounded_local_law_using
          (W.spend_guard_policy expected) graph definitions proof
        val nnf_fixed = Z3_ProofReplay.graph_bounded_nnf graph
        (* The caller's actual owned law becomes an ordinary extra Source
           slot, so its whole template must fit BEFORE the fixed worker.
           Arguments keep the existing fixed producer bound, not a new
           template-derived argument cap. The short quote action ends before
           any producer/policy callback. *)
        fun quote_local (request : Z3_GraphProofReplay.local_request) =
          W.with_step expected (fn () =>
            let val cap = #template_limit (W.semantic_limits expected)
                val argument_cap = SmtResource.max_bitblast_term_nodes
                val nodes = #law request :: List.map #node (#arguments request)
                val inventory = (cap,#law request) :: List.map
                  (fn argument => (argument_cap,#node argument))
                  (#arguments request)
                fun counts (limit,node) =
                  let val _ = W.spend expected 1
                      val raw = SmtReplayGraph.unfolded_nodes graph
                        SmtReplayGraph.RawNodes limit node
                      val _ = W.spend expected 1
                      val inclusive = SmtReplayGraph.unfolded_nodes graph
                        SmtReplayGraph.BinderInclusiveNodes limit node
                  in case (raw,inclusive) of (SOME a,SOME b) =>
                       if a <= limit andalso b <= limit then SOME (a,b)
                       else NONE
                   | _ => NONE end
                (* Inspect every authentic incoming node before declining. *)
                val sizes = List.map counts inventory
                fun paid [] = ()
                  | paid (SOME (raw,inclusive)::rest) =
                      (W.spend expected raw;W.spend expected inclusive;
                       paid rest)
                  | paid (NONE::_) = raise ERR "z3_local_quote"
                      "missing eligible fixed inventory"
                fun types [] = ()
                  | types (ty::rest) = (W.spend expected 1;
                      types ((if Type.is_vartype ty then [] else
                        #2 (Type.dest_type ty)) @ rest))
            in if List.all Option.isSome sizes then
                 (paid sizes;
                  types (List.map (SmtReplayGraph.type_of graph)
                    (SmtReplayGraph.block_reachable graph nodes));
                  true)
               else false end)
        fun quoted_local request =
          if quote_local request then local_fixed request else NONE
    in {local_law = protect expected quoted_local,
        nnf = protect expected nnf_fixed} end

end
