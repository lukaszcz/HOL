(* Copyright (c) 2026 The HOL4 contributors. *)
signature CPC_GraphProofReplay =
sig
  type worker = CPC_Proof.step * CPC_Proof.located_term list ->
    Thm.thm * CPC_Proof.located_term
  type clause_worker = CPC_Proof.step * CPC_Proof.located_term list ->
    {theorem:Thm.thm,located:CPC_Proof.located_term,
     clause:SmtClause.owned_witness option}
  (* Explicit continuation for declaration-generated obligations/patterns;
     no global policy or worker retry is installed. *)
  val prove_admitted_using :
    {graph:SmtReplayGraph.graph,scope:SmtReplayGraph.scope,
     sources:SmtReplaySource.sources,
     preprocessing:SmtLib_GraphPreprocess.validation option,
     work:SmtReplayInvocationWork.portfolio option,
     proof:CPC_ProofParser.graph_proof,ordinary_limit:int,template_limit:int,
     worker:(Term.term -> unit) -> worker,
     clause_worker:((Term.term -> unit) -> clause_worker) option,
     force_worker:worker option} -> Thm.thm
  val check_contradiction_admitted_using :
    {graph:SmtReplayGraph.graph,scope:SmtReplayGraph.scope,
     sources:SmtReplaySource.sources,
     preprocessing:SmtLib_GraphPreprocess.validation option,
     work:SmtReplayInvocationWork.portfolio option,
     proof:CPC_ProofParser.graph_proof,ordinary_limit:int,template_limit:int,
     worker:(Term.term -> unit) -> worker,
     clause_worker:((Term.term -> unit) -> clause_worker) option,
     force_worker:worker option} -> Thm.thm
  datatype worker_event =
      CommandBegin of {serial : int,command : CPC_ProofParser.graph_command}
    | CommandEnd of {serial : int,node : SmtReplayGraph.node,
                     provenance : CPC_Proof.term_provenance}
    | CheckedLocalLaw of {serial : int,law : Thm.thm}
    | ForcedBegin of {serial : int,step : CPC_Proof.step}
    | ForcedEnd of {serial : int,theorem : Thm.thm,
                    located : CPC_Proof.located_term}
    | ForcedAbort of {serial : int}
    | InvocationEnd
    | InvocationAbort
  type observer = worker_event -> unit
  (* A worker sees only operands admitted under the existing ordinary rule
     bound. Its result is closed over the recorded premise occurrences;
     unrelated hypotheses and unclean proof tags are rejected. *)
  val check_contradiction :
    {graph : SmtReplayGraph.graph, scope : SmtReplayGraph.scope,
     sources : SmtReplaySource.sources, proof : CPC_ProofParser.graph_proof,
     ordinary_limit : int, template_limit : int, worker : worker} -> Thm.thm
  val prove :
    {graph : SmtReplayGraph.graph, scope : SmtReplayGraph.scope,
     sources : SmtReplaySource.sources, proof : CPC_ProofParser.graph_proof,
     ordinary_limit : int, template_limit : int, worker : worker} -> Thm.thm
  (* Deferred TRUST requires an independent owned-ID fact, or a bounded
     forced checker which cannot defer the obligation a second time. *)
  val check_contradiction_using :
    {graph : SmtReplayGraph.graph, scope : SmtReplayGraph.scope,
     sources : SmtReplaySource.sources, proof : CPC_ProofParser.graph_proof,
     ordinary_limit : int, template_limit : int, worker : worker,
     force_worker : worker option} -> Thm.thm
  (* Opt-in invocation lifecycle. Node/provenance events carry ownership
     information only; only CheckedLocalLaw carries a checked compact law.
     Old entry points use a no-op observer. Observer failure fails this
     invocation; abort notification never replaces the original exception. *)
  val check_contradiction_observing :
    {graph : SmtReplayGraph.graph,scope : SmtReplayGraph.scope,
     sources : SmtReplaySource.sources,proof : CPC_ProofParser.graph_proof,
     ordinary_limit : int,template_limit : int,worker : worker,
     force_worker : worker option,observer : observer} -> Thm.thm
  (* SAME original Source object and graph as opaque preprocessing.
     Actual processed assertions are derived from original compact Sources;
     they do not extend the original permitted Hyp portfolio. *)
  val check_contradiction_preprocessed_using :
    {graph : SmtReplayGraph.graph,scope : SmtReplayGraph.scope,
     sources : SmtReplaySource.sources,
     preprocessing : SmtLib_GraphPreprocess.validation,
     proof : CPC_ProofParser.graph_proof,ordinary_limit : int,
     template_limit : int,worker : worker,
     force_worker : worker option} -> Thm.thm
  val prove_preprocessed_using :
    {graph : SmtReplayGraph.graph,scope : SmtReplayGraph.scope,
     sources : SmtReplaySource.sources,
     preprocessing : SmtLib_GraphPreprocess.validation,
     proof : CPC_ProofParser.graph_proof,ordinary_limit : int,
     template_limit : int,worker : worker,
     force_worker : worker option} -> Thm.thm
  val check_contradiction_preprocessed_with_work_using :
    SmtReplayInvocationWork.portfolio ->
    {graph : SmtReplayGraph.graph,scope : SmtReplayGraph.scope,
     sources : SmtReplaySource.sources,
     preprocessing : SmtLib_GraphPreprocess.validation,
     proof : CPC_ProofParser.graph_proof,ordinary_limit : int,
     template_limit : int,worker : worker,
     force_worker : worker option} -> Thm.thm
  val prove_preprocessed_with_work_using :
    SmtReplayInvocationWork.portfolio ->
    {graph : SmtReplayGraph.graph,scope : SmtReplayGraph.scope,
     sources : SmtReplaySource.sources,
     preprocessing : SmtLib_GraphPreprocess.validation,
     proof : CPC_ProofParser.graph_proof,ordinary_limit : int,
     template_limit : int,worker : worker,
     force_worker : worker option} -> Thm.thm
end
