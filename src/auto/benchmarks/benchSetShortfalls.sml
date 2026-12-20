structure benchSetShortfalls =
struct

(* Every record here is an executable Set.thy or Set_Theory.thy goal
   the assigned tactic does not close, dated when it was classified.
   The note names the root cause and says what stands in the way. *)

(* src/HOL/Set.thy:1607 @ f7e02b7e.  Since 2026-12-20 the seeds declare
   the classical image rules as Isabelle does (Set.thy:886,896), so the safe
   existential introduction that pre-empted the cited witness is gone.
   The T5 probe of 2026-12-16 (.agent-files/evidence/parity-2026-12-16/
   T5-sets-harness, section 3) closed the goal in 37 ms with that
   introduction removed and the Blast branch's simplification after the
   set-equality step withheld, and with either alone left it open. *)
val simplified_before_the_witness : benchLib.shortfall list =
  [{id = "set_L1607_Pow_insert", cause = benchLib.EngineLimitation,
    date = "2026-12-20",
    note =
      "simplified before the witness: the search exceeds the budget " ^
      "with the cited [image_eqI] instance supplied.  The Blast " ^
      "branch simplifies the goal with the whole base simpset after " ^
      "its set-equality step, which Isabelle's [blast] never does; " ^
      "that expands the image and power-set memberships, and the " ^
      "instance, stated on an image membership, has nothing left to " ^
      "match.  The seeds declare the classical image rules as " ^
      "Isabelle does: [image_eqI] an unsafe introduction (Set.thy:886) " ^
      "and [imageE] a safe elimination (Set.thy:896)"}]

val entries : benchLib.shortfall list = simplified_before_the_witness

end
