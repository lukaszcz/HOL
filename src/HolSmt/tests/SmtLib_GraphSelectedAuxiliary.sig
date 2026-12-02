(* Genuine exact selected auxiliary, not an original Source occurrence. *)
signature SmtLib_GraphSelectedAuxiliary =
sig
  type owner
  type plan
  type receipt
  val begin : SmtReplayInvocationWork.portfolio ->
    {selection : SmtLib_GraphNumericStock.selection,ordinal : int,
     check_type : Type.hol_type -> unit} -> owner
  val prepare : owner -> plan
  val execute : plan -> receipt
  val describe_for : receipt ->
    {head : Term.term,ordinal : int,original : Thm.thm,
     imported : SmtReplayGraph.source,opened : SmtReplayGraph.source,
     law : SmtReplayProof.closed_fact,canonical_theorem : Thm.thm}
  type policy_owner
  type policy_plan
  type policy_receipt
  val begin_with_policy : SmtReplayInvocationWork.portfolio ->
    {selection:SmtLib_GraphNumericStock.selection,ordinal:int,
     check_type:Type.hol_type -> unit,
     native_contract:SmtReplayNativeContract.contract} -> policy_owner
  val prepare_with_policy : policy_owner -> policy_plan
  val execute_with_policy : policy_plan -> policy_receipt
  val describe_with_policy_for : policy_receipt ->
    {head:Term.term,ordinal:int,original:Thm.thm,
     imported:SmtReplayGraph.source,opened:SmtReplayGraph.source,
     law:SmtReplayProof.closed_fact,canonical_theorem:Thm.thm}
end
