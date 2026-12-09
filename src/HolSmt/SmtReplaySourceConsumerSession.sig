(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtReplaySourceConsumerSession =
sig
  val discover : SmtReplaySource.sources ->
    (SmtReplaySource.sources -> SmtLib_GraphPreprocess.validation) ->
    SmtReplayWrapperSession.session

  (* Replay closes the original scope on success and failure. *)
  val prove_cpc_using : SmtReplayWrapperSession.session ->
    {proof : CPC_ProofParser.graph_proof,ordinary_limit : int,
     template_limit : int,worker : CPC_GraphProofReplay.worker,
     force_worker : CPC_GraphProofReplay.worker option} -> Thm.thm
  val prove_z3_using : SmtReplayWrapperSession.session ->
    {proof : Z3_GraphProofParser.proof,template_limit : int,
     local_law : Z3_GraphProofReplay.local_request -> Thm.thm option,
     nnf : Z3_GraphProofReplay.nnf_request -> Thm.thm option} -> Thm.thm
  val discover_with_work : SmtReplaySource.sources ->
    (SmtReplaySource.sources ->
      {work : SmtReplayInvocationWork.portfolio,
       preprocessing : SmtLib_GraphPreprocess.validation}) ->
    SmtReplayWrapperSession.session * SmtReplayInvocationWork.portfolio
  val prove_cpc_with_work_using : SmtReplayInvocationWork.portfolio ->
    SmtReplayWrapperSession.session ->
    {proof : CPC_ProofParser.graph_proof,ordinary_limit : int,
     template_limit : int,worker : CPC_GraphProofReplay.worker,
     force_worker : CPC_GraphProofReplay.worker option} -> Thm.thm
  val prove_z3_with_work_using : SmtReplayInvocationWork.portfolio ->
    SmtReplayWrapperSession.session ->
    {proof : Z3_GraphProofParser.proof,template_limit : int,
     local_law : Z3_GraphProofReplay.local_request -> Thm.thm option,
     nnf : Z3_GraphProofReplay.nnf_request -> Thm.thm option} -> Thm.thm
  val prove_cpc_admitted_with_clauses_and_work_using :
    SmtReplayInvocationWork.portfolio -> SmtReplayWrapperSession.session ->
    {proof:CPC_ProofParser.graph_proof,ordinary_limit:int,
     template_limit:int,worker:(Term.term -> unit) ->
       CPC_GraphProofReplay.worker,
     clause_worker:(Term.term -> unit) -> CPC_GraphProofReplay.clause_worker,
     force_worker:CPC_GraphProofReplay.worker option} -> Thm.thm
  val discover_with_policy : SmtReplayInvocationWork.portfolio ->
    SmtReplaySource.sources ->
    (SmtReplaySource.sources -> SmtLib_GraphPreprocess.validation) ->
    SmtReplayWrapperSession.session

  (* The parser owns packet cleanup. Replay owns the Source scope. *)
  val prove_cpc_with_policy : SmtReplayInvocationWork.portfolio ->
    SmtReplayNativeContract.contract -> SmtReplayWrapperSession.session ->
    {packet:CPC_ProofParser.graph_proof SmtLib_GraphProof.packet,
     profiles:SmtReplayGraph.policy_opaque_profile list,
     check_type:Type.hol_type -> unit,ordinal:int} -> Thm.thm
  val prove_z3_with_policy : SmtReplayInvocationWork.portfolio ->
    SmtReplayNativeContract.contract -> SmtReplayWrapperSession.session ->
    {packet:Z3_GraphProofParser.proof SmtLib_GraphProof.packet,
     profiles:SmtReplayGraph.policy_opaque_profile list,
     check_type:Type.hol_type -> unit,ordinal:int} -> Thm.thm
end
