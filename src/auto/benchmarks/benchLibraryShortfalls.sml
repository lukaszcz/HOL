structure benchLibraryShortfalls =
struct

(* Records for the list, map, option, string and product-type goals
   the assigned tactic does not close.  The classification names the
   root cause and the note says what stands in the way.  A goal listed
   in [over_budget] is cut off by the budget rather than reporting no
   proof, so its classification is the family it belongs to rather than
   an observed residual; a goal whose own note already says it runs out
   the budget is not listed there. *)

(* Isabelle's [code_unfold] lemmas at List.thy:8259 and 8273 state that
   a set-encoded relation and its predicate encoding agree:
   [(xs, ys) : lexord r <-> lexordp (%x y. (x, y) : r) xs ys], and the
   same for [listrel1].  HOL4 encodes a relation one way only, so both
   sides of each translate to the same term and the source result has
   no HOL4 statement.  They carry no goal, and the corpus accounts for
   them here instead. *)
fun encoding_gap id line : benchLib.shortfall =
  {id = id, cause = benchLib.TranslationGap, date = "2026-08-28",
   note =
     "predicate and set encodings: the source result at List.thy:" ^
     Int.toString line ^ " relates Isabelle's set encoding of a " ^
     "relation to its predicate encoding, a distinction HOL4 does " ^
     "not make, so the translated statement is not the source result"}

val translation : benchLib.shortfall list =
  [encoding_gap "list_L8259_anon_L8259" 8259,
   encoding_gap "list_L8273_anon_L8273" 8273]

val over_budget =
  ["list_L6138_map_sorted_distinct_set_unique",
   "list_L8999_set_Cons_transfer"]

fun record date note id : benchLib.shortfall =
  {id = id, cause = benchLib.EngineLimitation, date = date,
   note =
     if List.exists (fn other => other = id) over_budget then
       note ^ " (the search did not return within the budget rather " ^
       "than reporting no proof)"
     else
       note}

(* A record classified on [date]. *)
fun classified_on date classification note ids =
  map (record date (classification ^ ": " ^ note)) ids

val classified = classified_on "2026-08-28"

val transpose_column_lengths =
  classified "transpose column lengths"
    ("the residual is that the column lengths of a transpose "
     ^ "decrease; it holds because the number of rows reaching an "
     ^ "index falls as the index grows, which is an induction "
     ^ "rather than a rewrite")
    ["list_L6453_sorted_transpose"]

val emptiness_from_disjoint_membership =
  classified "emptiness from disjoint membership"
    ("the residual is [x = []] under hypotheses saying no element "
     ^ "of x occurs in either of two other lists; concluding it "
     ^ "needs induction on x, which the search does not perform")
    ["list_L1367_append_eq_append_conv_if_disj"]

(* src/HOL/List.thy:8673 @ f7e02b7e.  Isabelle's simp takes both sides
   to [x : the ` {a : set xs. EX y. a = Some y}] and closes by
   reflexivity; the step that meets them is [set_map] [simp]
   (List.thy:1375), which turns the [set (map the ...)] on the right
   into an image.  Checked 2026-12-16: supplying LIST_TO_SET_MAP or
   MEM_MAP as an ambient rewrite closes it here (0.05 s). *)
val list_set_of_a_map =
  classified_on "2026-12-17" "list set of a map"
    ("with the cited [these_eq] the left side is the image of [THE] "
     ^ "over the [SOME] members, as in Isabelle, and the residual "
     ^ "equates it pointwise with membership in [MAP THE (FILTER ...)]; "
     ^ "the step that would meet the two is Isabelle's [set_map] "
     ^ "[simp], which the ambient seeds do not carry (seed gap: "
     ^ "set_map missing, 2026-12-17)")
    ["list_L8673_these_set_code"]

(* src/HOL/List.thy:6138 @ f7e02b7e.  The recipe runs a live search
   with both of the method's citations in front of it, leaves no
   residual, and spends the budget.  The two spellings of Isabelle's
   one [inj_on] -- [source_inj_on] at this goal, [INJ _ _ UNIV] at the
   cited [source_map_inj_on] -- are not the cause: restating the goal
   leaves it where it was, and restating the fact costs
   [list_L1193_inj_on_map_eq_map] and [list_L1213_inj_on_mapI], whose
   hypotheses are written the way the ambient INJ unfolding reads. *)
val over_budget_with_no_residual =
  classified "over budget with no residual"
    ("the recipe runs a live search with both of the method's "
     ^ "citations in front of it -- expansions=256, no residual -- "
     ^ "and spends the budget; the two spellings of the cited "
     ^ "injectivity premise are not the cause, since restating either "
     ^ "one as the other leaves the goal unclosed")
    ["list_L6138_map_sorted_distinct_set_unique"]

(* src/HOL/List.thy:6761 @ f7e02b7e. *)
val a_class_parameter_only_a_condition_binds =
  classified_on "2026-12-17" "a class parameter only a condition binds"
    ("the cited [strict_sorted_equal] is stated as Isabelle states "
     ^ "it and is supplied, and the residual is that lemma itself.  "
     ^ "Its order [le] is a variable only the condition binds, where "
     ^ "Isabelle's [<] is the class constant, so the simplifier's "
     ^ "[simp_argument_can_fire] drops it, and the witness subgoaler "
     ^ "matches the condition against whole context theorems and "
     ^ "never splits the goal's conjunctive antecedent (engine gap "
     ^ "E2, 2026-12-17)")
    ["list_L6761_anon_L6761"]

(* src/HOL/List.thy:6669 @ f7e02b7e.  The method's one fact,
   [fold_insort_key.remove], is translated and the locale's simp facts
   are ambient.  Checked 2026-12-19: with the SET_EQ_EMPTY_AUTO pair
   withheld the [A = {}] direction closes, and the other is left. *)
val a_variable_only_a_condition_binds =
  classified_on "2026-12-19" "a variable only a condition binds"
    ("the cited [fold_insort_key.remove] names its element only in "
     ^ "the condition [x : A], and the residual [x : A, "
     ^ "sorted_key_list_of_set f A = [] |- F] is where Isabelle "
     ^ "instantiates it from the hypothesis and rewrites the list to an "
     ^ "insertion, which is never empty; the witness subgoaler does not "
     ^ "(engine gap E2, 2026-12-19).  The other direction is left "
     ^ "because the SET_EQ_EMPTY_AUTO seed turns [A = {}] into "
     ^ "[!x. x NOTIN A] where Isabelle substitutes it and closes with "
     ^ "[fold_insort_key.empty]")
    ["list_L6669_sorted_key_list_of_set_eq_Nil_iff"]

(* src/HOL/List.thy:6847 @ f7e02b7e.  Checked 2026-12-19 by taking the
   method's facts out one at a time: only without LT_LE does the run
   end in a residual. *)
val the_nat_instance_of_less_le =
  classified_on "2026-12-19" "the nat instance of less_le"
    ("the method's [simp: less_le] carries the nat instance LT_LE with "
     ^ "the order's, and with it the simp step's condition matching "
     ^ "spends the normalisation budget (LimitReached Normalization, "
     ^ "engine gap E2, 2026-12-19); without it the residual is "
     ^ "[le (Min A) x] at a member [x], Lattices_Big.thy:574 [Min_le], "
     ^ "declared simp with the rest of Min's facts, which the ambient "
     ^ "set does not carry for the translation's minimum")
    ["list_L6847_sorted_list_of_set_nonempty"]

val indexing_through_list_constructors =
  classified "indexing through list constructors"
    ("the goal characterises a list operation by index.  The "
     ^ "simpset pushes EL through MAP, ZIP, LUPDATE, TAKE, DROP and "
     ^ "a cons, so what is left is a side condition on one of those "
     ^ "rules that the goal does not supply, or the index "
     ^ "characterisation itself, which neither simplification nor "
     ^ "search reduces")
    ["list_L6487_nth_nth_transpose_sorted"]

(* src/HOL/Fun.thy:140-141,196-201 @ f7e02b7e.  The layer's ambient INJ
   unfolding is the owner's decision, so this goal keeps a record. *)
val the_codomain_the_source_predicate_has_not =
  classified "the codomain the source predicate has not"
    ("Isabelle's [inj_on f A] carries no codomain and HOL4's "
     ^ "[INJ f s t] does, so the translation of the method's own "
     ^ "cited [inj_on_nth] concludes [INJ f s UNIV] and does not "
     ^ "unify with a goal whose codomain is a real set.  The road "
     ^ "that would join them -- discharging the codomain obligation "
     ^ "separately and leaving the codomain-free injectivity "
     ^ "standing -- is closed by this layer's own ambient unfolding "
     ^ "of INJ, which dissolves the literal before any rule "
     ^ "concluding one is offered a redex.  Measured: the citation "
     ^ "never fires either way, and with the unfolding withheld and "
     ^ "the codomain discharged by an unsafe introduction the goal "
     ^ "closes in 0.046s.  The unfolding stays because Isabelle keeps "
     ^ "[inj_on] opaque while declaring specific facts about it "
     ^ "simp, and this layer puts one blanket rewrite where that set "
     ^ "of facts stands")
    ["list_L3919_bij_betw_nth"]


(* src/HOL/List.thy:5409 @ f7e02b7e. *)
val the_cited_facts_have_no_counterpart : benchLib.shortfall list =
  [{id = "list_L5409_nths_drop", cause = benchLib.EngineLimitation,
    date = "2026-12-17",
    note =
      "the cited facts have no counterpart: the method's simp facts " ^
      "[drop_eq_nths] and [nths_nths] are unrepresented in the name " ^
      "table, its [intro: arg_cong2 [where f=nths, OF refl]] is " ^
      "engine-native, and its [simp flip: atLeastLessThan_iff] deletes " ^
      "the ambient [atLeastLessThan_iff] row while the reversed rule " ^
      "is unrepresented too, so the recipe is the ambient context less " ^
      "that row"}]

(* src/HOL/List.thy:8999 @ f7e02b7e. *)
val a_search_per_forall_exists_hypothesis =
  classified_on "2026-12-17" "a search per forall-exists hypothesis"
    ("the cited [rel_set_def] is list's [SET_REL_THM], Isabelle's two "
     ^ "bounded forall-exists conjuncts, and the unfolded goal has four "
     ^ "such hypotheses.  Measured 2026-12-16 by FASTFORCE_TAC on the "
     ^ "unfolded goal: the forward half closes in 0.4 s given the two "
     ^ "hypotheses it needs and not in 60 s given all four, and the "
     ^ "whole goal not in 120 s.  What the search spends on the two "
     ^ "it does not need is not established")
    ["list_L8999_set_Cons_transfer"]

(* src/HOL/List.thy:3381,3385 @ f7e02b7e. *)
val list_set_of_a_mapped_list =
  classified_on "2026-12-17" "list set of a mapped list"
    ("the premise is the cited [Inf_set_fold] at [map f xs], as the "
     ^ "source's [using] gives it, and the residual is that premise "
     ^ "beside the goal: one aggregates [set (map f xs)], the other "
     ^ "[f ` set xs].  Isabelle meets the two by [set_map] [simp], "
     ^ "which the ambient seeds do not carry (seed gap: set_map "
     ^ "missing, 2026-12-17)")
    ["list_L3381_anon_L3381", "list_L3385_anon_L3385"]

val numeral_against_Suc =
  classified_on "2026-12-19" "numeral against Suc"
    ("the successor is in both spellings -- [index + 1] in the cited "
     ^ "fact and [SUC index] in the goal -- and neither is HOL4's "
     ^ "normal form for the other, where Isabelle's arithmetic simp "
     ^ "takes [1 + n] to [Suc n] and the two meet.  The fact's "
     ^ "[rotate 1] meets the goal's [rotate1] through the ambient "
     ^ "[rotate_Suc] and [rotate0], so what is left is "
     ^ "[EL ((index + 1) MOD LENGTH xs) xs = EL (SUC index MOD LENGTH "
     ^ "xs) xs] (engine gap E8, 2026-12-19)")
    ["list_L5301_nth_rotate1"]

(* src/HOL/List.thy:5441 @ f7e02b7e. *)
val distinctness_through_a_mapped_set =
  classified_on "2026-12-17" "distinctness through a mapped set"
    ("the residual is [ALL_DISTINCT (MAP set (subseqs xs))].  Isabelle "
     ^ "fires the cited [card_distinct] by simplifying its side "
     ^ "condition, and its first step there is [set_map] [simp], "
     ^ "which the ambient seeds do not carry (seed gap: set_map "
     ^ "missing, 2026-12-17)")
    ["list_L5441_distinct_set_subseqs"]


(* src/HOL/Map.thy:880 @ f7e02b7e.  [map_le_def] is Isabelle's
   [!a : dom m. m a = m' a] since 2026-12-17, and this goal closed
   before only on the earlier [SOME]-valued reading. *)
val a_value_only_a_condition_binds =
  classified_on "2026-12-17" "a value only a condition binds"
    ("with the cited [map_le_def] and [dom_def] unfolded, the "
     ^ "residual holds [m1 key = SOME x] and the two unfolded "
     ^ "hypotheses [!key. (?y. m key = SOME y) ==> m key = m' key], "
     ^ "and needs [m2 key = m3 key].  Each hypothesis is a rewrite "
     ^ "whose condition binds a value its sides do not mention, so "
     ^ "the simplifier weakens it to [<=> T] instead of instantiating "
     ^ "the condition from the context (engine gap E2, 2026-12-17)")
    ["map_L880_map_le_trans"]

(* src/HOL/Map.thy:810 @ f7e02b7e.  [map_add_comm] goes in as a fact,
   so it stands as a universal assumption with a domain-disjointness
   condition, and the simplifier the search runs before each unsafe
   step instantiates it at the redex that condition pins and commutes
   there.  That is the step the source proof needs: the membership
   branch it serves -- a value held by one map read out of the sum --
   closes once the commuted sum is in reach of the ambient
   [map_add_find_right].  What is left is the set equality the goal is
   stated as, on which the recipe runs out even a budget ten times the
   measurement's. *)
val map_sum_commuted_under_a_fact =
  classified "map sum commuted under a fact"
    ("the commuting fact reaches its redex and the membership branch "
     ^ "it serves closes; the set equality the goal is stated as runs "
     ^ "out even a budget ten times the measurement's")
    ["map_L810_graph_map_add"]

(* src/HOL/String.thy:344 @ f7e02b7e. *)
val a_paired_let_left_standing =
  classified_on "2026-12-17" "a paired let left standing"
    ("with the cited facts the left side is [Char] of the eight bits "
     ^ "[(number / 2 ** i) % 2 = 1] and the right side the same bits "
     ^ "bound by eight nested [let (q, b) = (q / 2, q % 2 = 1)]: "
     ^ "Isabelle's simp reduces a paired let on an explicit pair, and "
     ^ "HOL4's simpset leaves it standing (engine gap E8, "
     ^ "2026-12-17)")
    ["string_L344_char_of_integer_code"]

val sigma_and_times_rule_forms =
  classified "Sigma and Times rule forms"
    ("the goal equates a set written as a paired abstraction with a "
     ^ "Sigma, and nothing relates the two spellings")
    ["product_type_L1088_Collect_case_prod_Sigma"]

(* Goals whose Isabelle proof is a fact it cites, or reads from its
   simpset, that states the goal -- directly or once a cited definition
   is unfolded -- and that Isabelle2025-2 fails the same way once the
   fact is withheld (checked on 2026-12-16 by running each source
   method beside the same method with the fact deleted).  Where HOL4
   has the fact, it is withheld because it states the goal; where HOL4
   lacks it, nothing is withheld.  The goal measures no automation, so
   it is not run, and it is counted apart from the assigned tactic's
   limitations and out of the parity denominator. *)
fun restatement (id, note) : benchLib.shortfall =
  {id = id, cause = benchLib.Restatement, date = "2026-12-17",
   note = "the goal restates a fact its Isabelle proof cites, so it " ^
          "measures no automation: " ^ note}

val restatements =
  map restatement
    [("list_L6444_stable_sort_key_sort_key",
      "unfolding the cited [stable_sort_key_def] leaves exactly the "
      ^ "cited [sort_key_stable]; without it Isabelle's simp leaves "
      ^ "that lemma, the residual HOL4 leaves"),
     ("list_L8167_list_all_iff",
      "the cited [list.pred_set] is [list_all P x = Ball (set x) P], "
      ^ "the goal; Isabelle's simp and auto both fail without it"),
     ("list_L8642_image_set",
      "the proof is [by simp] through [set_map] [simp] (List.thy:1375), "
      ^ "the goal reversed; Isabelle's simp fails with [set_map] "
      ^ "deleted.  HOL4's ambient context has no [set_map], so nothing "
      ^ "is withheld"),
     ("list_L8660_card_set",
      "the cited [length_remdups_card_conv] is the goal reversed; "
      ^ "Isabelle's simp fails without it"),
     ("list_L8683_can_select_set_list_ex1",
      "the cited [list_ex1_iff] is the definition of [list_ex1], the "
      ^ "goal reversed; without it Isabelle's simp leaves the residual "
      ^ "HOL4 leaves"),
     ("option_L361_equal_None_code_unfold_1",
      "the cited [is_none_def] is [is_none x = (x = None)], the goal "
      ^ "once [equal] is inlined; without it Isabelle's auto leaves "
      ^ "[is_none x ==> x = None], the residual HOL4 leaves"),
     ("string_L728_anon_L728",
      "the proof is [by simp] through [Literal'_def] [simp] "
      ^ "(String.thy:712), the goal reversed; Isabelle's simp fails "
      ^ "with it deleted"),
     ("list_L9013_list_all_transfer",
      "the cited [list.pred_transfer] is the same transfer rule; "
      ^ "Isabelle's blast fails without it.  The name table records it "
      ^ "as unrepresented, so nothing is withheld")]

val execution : benchLib.shortfall list =
  transpose_column_lengths @
  emptiness_from_disjoint_membership @
  list_set_of_a_map @
  over_budget_with_no_residual @
  a_class_parameter_only_a_condition_binds @
  a_variable_only_a_condition_binds @
  the_nat_instance_of_less_le @
  indexing_through_list_constructors @
  the_codomain_the_source_predicate_has_not @
  the_cited_facts_have_no_counterpart @
  a_search_per_forall_exists_hypothesis @
  list_set_of_a_mapped_list @
  numeral_against_Suc @
  restatements @
  distinctness_through_a_mapped_set @
  a_value_only_a_condition_binds @
  map_sum_commuted_under_a_fact @
  a_paired_let_left_standing @
  sigma_and_times_rule_forms

end
