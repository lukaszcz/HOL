structure benchSetShortfalls =
struct

(* Every record here is an executable Set.thy or Set_Theory.thy goal
   the assigned tactic does not close, dated when it was classified.
   The note names the root cause and says what stands in the way. *)

(* src/HOL/Set.thy:1607 @ f7e02b7e. *)
val safe_image_introduction : benchLib.shortfall list =
  [{id = "set_L1607_Pow_insert", cause = benchLib.EngineLimitation,
    date = "2026-12-17",
    note =
      "safe image introduction: the search exceeds the budget with the " ^
      "cited [image_eqI] instance supplied.  Measured 2026-12-16 by " ^
      "subgoal decomposition: the seed's [iff] IN_IMAGE_AUTO gives a " ^
      "safe existential introduction on image membership that fires " ^
      "before the supplied rule and leaves a witness no unification " ^
      "reaches, and with that introduction half removed each " ^
      "direction closes in at most 33ms.  Isabelle declares " ^
      "[image_eqI] [simp, intro] (Set.thy:886) and [imageE] [elim!], " ^
      "and [image_iff] is not [iff]"}]

val entries : benchLib.shortfall list = safe_image_introduction

end
