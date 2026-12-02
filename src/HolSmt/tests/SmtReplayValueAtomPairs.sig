(* Candidate pairs are syntax DATA. Only the actual named constructor
   programme may later establish their equality as a proof. *)
signature SmtReplayValueAtomPairs =
sig
  type state
  (* SAME caller-owned action. No caller guard or meter is adopted. *)
  val create : SmtReplayInvocationWork.portfolio ->
    'proof SmtLib_GraphValueProof.packet -> state
  val demand : SmtReplayInvocationWork.portfolio -> state ->
    SmtLib_GraphParserValue.proof_term *
    SmtLib_GraphParserValue.proof_term -> bool
  val pairs_for : SmtReplayInvocationWork.portfolio -> state ->
    (SmtLib_GraphParserValue.proof_term *
     SmtLib_GraphParserValue.proof_term) list
  val demand_xor : SmtReplayInvocationWork.portfolio -> state ->
    SmtLib_GraphParserValue.proof_term -> unit
  val xors_for : SmtReplayInvocationWork.portfolio -> state ->
    SmtLib_GraphParserValue.proof_term list
end
