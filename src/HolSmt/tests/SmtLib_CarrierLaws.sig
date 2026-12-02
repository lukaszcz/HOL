(* Root-owned exact stock law preparation; no new Source/Work/caller cap. *)
signature SmtLib_CarrierLaws =
sig
  type owner
  (* Metadata-only owner over the original Work and its caps. *)
  val begin : SmtReplayInvocationWork.portfolio ->
    {check_type : Type.hol_type -> unit} -> owner
  (* Lazy needed-law action. On a miss owns one W.with_step; call outside
     another action. Hits are metadata-only, Busy permitted.
     2x2 flags map EXACT NUM/BAG forall/exists theorem pointers. *)
  val get : owner -> {natural : bool,universal : bool} ->
    SmtReplayProof.closed_fact
  type policy_owner
  val begin_with_policy : SmtReplayInvocationWork.portfolio ->
    {check_type:Type.hol_type -> unit} -> policy_owner
  val get_with_policy : policy_owner -> {natural:bool,universal:bool} ->
    SmtReplayProof.closed_fact

  type native_policy_owner
  val begin_native_with_policy : SmtReplayInvocationWork.portfolio ->
    {native_contract:SmtReplayNativeContract.contract,
     check_type:Type.hol_type -> unit} -> native_policy_owner
  val get_native_with_policy_for : SmtReplayInvocationWork.portfolio ->
    native_policy_owner -> {natural:bool,universal:bool} ->
    SmtReplayProof.closed_fact
end
