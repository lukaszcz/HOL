structure benchSetShortfalls =
struct

(* Every record here is an executable Set.thy or Set_Theory.thy goal
   the assigned tactic does not close, dated when it was classified.
   The classification names the root cause and the note says what
   stands in the way.  A goal listed in [over_budget] is still
   searching when the budget expires, so its classification is the
   family it belongs to rather than an observed residual. *)

val over_budget = ["set_L1847_is_singleton_the_elem"]

fun record date note id : benchLib.shortfall =
  {id = id, cause = benchLib.EngineLimitation, date = date,
   note =
     if List.exists (fn other => other = id) over_budget then
       note ^ " (the search exceeded the budget rather than " ^
       "reporting no proof)"
     else
       note}

fun classified_on date classification note ids =
  map (record date (classification ^ ": " ^ note)) ids

(* src/HOL/Set.thy:1847 @ f7e02b7e. *)
val a_substitutable_equation_read_as_membership =
  classified_on "2026-12-17" "a substitutable equation read as membership"
    ("Isabelle's auto substitutes [A = {b}] and closes the rest by "
     ^ "[the_elem_eq] [simp], which is ambient here.  The harness's "
     ^ "set-equality pass for auto, force and fastforce takes "
     ^ "[A = {b}] to membership first -- the blast pass stands down "
     ^ "on an equation with a variable side, this one does not -- "
     ^ "and Isabelle's auto does not finish on that membership "
     ^ "reading either (harness gap, owner decision 6 of "
     ^ "2026-12-16)")
    ["set_L1847_is_singleton_the_elem"]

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

val entries : benchLib.shortfall list =
  a_substitutable_equation_read_as_membership @
  safe_image_introduction

end
