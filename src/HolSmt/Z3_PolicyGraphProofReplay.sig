(* An actual owned Z3 packet receiver; legacy receivers remain separate. *)
signature Z3_PolicyGraphProofReplay =
sig
  type invocation
  type request=
    {packet:Z3_GraphProofParser.proof SmtLib_GraphProof.packet,
     preprocessing:SmtLib_GraphPreprocess.validation,
     profiles:SmtReplayGraph.policy_opaque_profile list,
     check_type:Type.hol_type -> unit,ordinal:int}
  val begin_with_policy : SmtReplayInvocationWork.portfolio ->
    SmtReplayNativeContract.contract -> request -> invocation
  val replay_next_with_policy : invocation ->
    {id:Z3_GraphProofParser.proof_id,node:SmtReplayGraph.node} option
  val finish_with_policy : invocation -> Thm.thm
  val prove_with_policy : SmtReplayInvocationWork.portfolio ->
    SmtReplayNativeContract.contract -> request -> Thm.thm

end
