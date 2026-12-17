structure benchSetShortfalls =
struct

(* Every record here is an executable Set.thy or Set_Theory.thy goal
   the assigned tactic does not close, dated when it was classified.
   The classification names the root cause and the note says what
   stands in the way.  A goal listed in [over_budget] is still
   searching when the budget expires, so its classification is the
   family it belongs to rather than an observed residual. *)

val over_budget = ["set_L1847_is_singleton_the_elem"]

fun record note id : benchLib.shortfall =
  {id = id, cause = benchLib.EngineLimitation, date = "2026-08-28",
   note =
     if List.exists (fn other => other = id) over_budget then
       note ^ " (the search exceeded the budget rather than " ^
       "reporting no proof)"
     else
       note}

fun classified classification note ids =
  map (record (classification ^ ": " ^ note)) ids

val translated_fact_unfolded =
  classified "translated fact unfolded"
    ("the goal withholds no ambient analogue at all, so excluding "
     ^ "the goal's own characterisation does not leave it without a "
     ^ "second route.  What comes back in 0.331s is a residual in "
     ^ "which the translation's own [source_add_image] stands "
     ^ "folded, with nothing stated on "
     ^ "it for the search to meet -- the recipe its [by auto] method "
     ^ "compiles to carries [source_image_def] and no equation for "
     ^ "[source_add_image] at all: the obstruction is the shape of "
     ^ "the translated fact and not the strength of the method")
    ["set_L994_image_add_0"]

val disjnt =
  classified "disjnt"
    ("pred_set declares the goal itself, DISJOINT_INSERT, [simp], so "
     ^ "rule A1 withholds it, and the assigned method is simp alone.  "
     ^ "What the remaining rewrites leave is the same equivalence in "
     ^ "membership form, which a rewriter cannot close -- though it is "
     ^ "not out of first-order reach: AUTO_TAC and BLAST_TAC each "
     ^ "close that residual.  The membership form is the obstacle: the "
     ^ "ambient normalisation of an equation with the empty set "
     ^ "dissolves the intersection before any rule stated on it can "
     ^ "apply.  Withholding that normalisation while supplying "
     ^ "pred_set's INSERT_INTER lets simp alone close the first of "
     ^ "these; the second inserts on the right, and pred_set states "
     ^ "no mirror of INSERT_INTER.  That route is not worth its cost: "
     ^ "restricting the normalisation to a set former, as Isabelle "
     ^ "states it, costs five goals whose left-hand side is not a "
     ^ "former, and supplying INSERT_INTER alongside the unrestricted "
     ^ "normalisation gains nothing, since the normalisation reaches "
     ^ "the term first")
    ["set_L1988_disjnt_insert1", "set_L1991_disjnt_insert2"]

val definite_description_specified =
  classified "definite description"
    ("the source method cites [the_elem_def], an equation -- "
     ^ "[the_elem A = (THE a. A = {a})] -- and its simp closes the "
     ^ "goal by unfolding it.  HOL4 introduces CHOICE by "
     ^ "new_specification, and the fact of that name, [CHOICE_DEF], "
     ^ "is the conditional membership [s <> {} ==> CHOICE s IN s]: "
     ^ "the cited fact translates by name and not by content, and "
     ^ "nothing in it reaches the goal's left-hand side.  The "
     ^ "equation that would is the goal itself, [CHOICE_SING], which "
     ^ "rule A1 withholds.  The method returns the goal unchanged in "
     ^ "0.1s rather than searching, and Isabelle's own simp fails the "
     ^ "same way where the constant is specified rather than defined "
     ^ "(checked there on an axiomatized choice constant), so what is "
     ^ "missing is the shape of the cited fact and not the strength "
     ^ "of the method")
    ["set_L1844_the_elem_eq"]

val definite_description_reading =
  classified "definite description"
    ("the assigned tactic and its rewrites close this goal as stated "
     ^ "in 0.012s.  What does not close is the reading the corpus's "
     ^ "own set-equality pass imposes before the engine sees it: each "
     ^ "of the goal's two equations has a singleton on one side, a "
     ^ "constant the simpset states a membership fact about, so the "
     ^ "pass takes both to their membership form, and the search does "
     ^ "not return on [(?b. !x. x IN A <=> x IN {b}) <=> "
     ^ "(!x. x IN A <=> x IN {CHOICE A})] -- nor does Isabelle's auto "
     ^ "on that same reading, which it has no pass to reach and which "
     ^ "does not finish within 54s.  The membership reading is what "
     ^ "brings HOL4's set facts within reach of a goal stated as an "
     ^ "equation, and on this goal it is the loss; standing the pass "
     ^ "down for the shape is a corpus decision to be measured across "
     ^ "the families, not an engine gap")
    ["set_L1847_is_singleton_the_elem"]

(* src/HOL/Set.thy:1610 and :1607 @ f7e02b7e. *)
val witness_the_method_supplies : benchLib.shortfall list =
  [{id = "set_L1610_Pow_Compl", cause = benchLib.EngineLimitation,
    date = "2026-12-17",
    note =
      "native witness: the name table resolves [exI [where ?x = \"- u\" " ^
      "for u]] as engine-native, so the search guesses the witness " ^
      "Isabelle's method supplies, and does not find it within the " ^
      "budget; resolving it at its instance changes the owner-pinned " ^
      "native set"},
   {id = "set_L1607_Pow_insert", cause = benchLib.EngineLimitation,
    date = "2026-12-17",
    note =
      "safe image introduction: the cited [image_eqI] instance is " ^
      "supplied, but the seed's [iff] IN_IMAGE_AUTO yields a safe " ^
      "existential introduction on image membership that fires before " ^
      "it and leaves a witness no unification reaches, and the Blast " ^
      "pipeline's base-simpset pass expands the image the rule needs; " ^
      "Isabelle declares image_eqI [intro] and imageE [elim!] only"}]

val entries : benchLib.shortfall list =
  translated_fact_unfolded @
  disjnt @
  definite_description_specified @
  definite_description_reading @
  witness_the_method_supplies

end
