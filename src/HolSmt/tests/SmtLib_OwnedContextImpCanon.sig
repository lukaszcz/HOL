signature SmtLib_OwnedContextImpCanon =
sig
  type owner
  type selection
  type receipt
  val begin : SmtReplayInvocationWork.portfolio ->
    {catalogue:SmtLib_OwnedNamedContextSeeds.catalogue,
     check_type:Type.hol_type -> unit} -> owner
  val selections_for : SmtReplayInvocationWork.portfolio -> owner ->
    selection list
  (* Exact stock IMP_CANON branch order for this genuine selected clause,
     including the authentic fixed restricted-forall continuation.
     IMP_EQ_CANON/QUANTIFY/solver/SIMPLE are separate later phases. *)
  val execute : SmtReplayInvocationWork.portfolio -> selection -> receipt
  val entries_for : SmtReplayInvocationWork.portfolio -> receipt ->
    {ordinal:int,assumption_slot:int,source_occurrence:int,
     entries:SmtReplayProof.source_condition_evidence list}
  (* The receipt's selected-context metadata. *)
  val receipt_context_for : receipt ->
    SmtLib_OwnedNamedContextSeeds.context_metadata

end
