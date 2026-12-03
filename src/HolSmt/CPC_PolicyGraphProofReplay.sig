(* Actual owned packet replay, additive to the legacy receiver. *)
signature CPC_PolicyGraphProofReplay =
sig
  type invocation
  type request=
    {packet:CPC_ProofParser.graph_proof SmtLib_GraphProof.packet,
     preprocessing:SmtLib_GraphPreprocess.validation,
     profiles:SmtReplayGraph.policy_opaque_profile list,
     check_type:Type.hol_type -> unit,ordinal:int}
  val begin_with_policy : SmtReplayInvocationWork.portfolio ->
    SmtReplayNativeContract.contract -> request -> invocation
  val replay_next_with_policy :
    invocation -> {serial:int,id:string,node:SmtReplayGraph.node} option
  val finish_with_policy : invocation -> Thm.thm
  val prove_with_policy : SmtReplayInvocationWork.portfolio ->
    SmtReplayNativeContract.contract -> request -> Thm.thm
end
