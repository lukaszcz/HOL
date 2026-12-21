structure benchAmbient :> benchAmbient =
struct

open HolKernel boolSyntax

(* True of a theorem that states equations, which is what a definition
   contributes to a simpset.  A translated type's [TY_DEF] predicate is
   not one; it would sit in every rewrite set matching nothing.  The
   selftest reads the translation theory through this. *)
fun equational term =
  case strip_conj (snd (strip_forall term)) of
      [single] => is_eq single
    | conjuncts => List.all equational conjuncts

(* One theorem per mined constant.  Reading [DB.definitions] instead
   would miss four: HOL4 keeps the equations of a definition made by
   well-founded recursion in the theorem class, so [source_alookup],
   [source_lexordp], [source_lexordp_eq] and [source_upto] never appear
   there.  The theory read is the check rather than the construction --
   the selftest requires every definition it records to have a mined
   row -- and a row naming nothing raises here, at load. *)
val definitions =
  map
    (fn (name, _, _) =>
      {name = name, theorem = DB.fetch "parityTranslation" name})
    benchIsabelleAmbient.introductions

(* The ambient set's one correspondence.  Isabelle's [sorted] *is*
   [sorted_wrt (<=)], so every fact its simpset carries about a sorted
   list -- [sorted_upt] and the rest -- applies to the [sorted_wrt]
   reading without anyone naming it.  HOL4 states those facts about its
   own adjacent SORTED, and the translation's [source_sorted] unfolds
   to [source_sorted_wrt], whose definition takes a nil or a cons apart
   and says nothing about a list variable; without the correspondence
   the predicate is opaque and the ambient facts cannot reach it.  The
   bridge is conditional on transitivity, which is what the source
   linorder supplies, so it hands a goal nothing that Isabelle's
   [sorted] did not already have. *)
val sorted_wrt_correspondence =
  {name = "parityTranslation$source_sorted_wrt_bridge",
   theorem = DB.fetch "parityTranslation" "source_sorted_wrt_bridge"}

(* Results Isabelle declares simp about a constant the translation
   carries.  Its ambient context is its simpset and so has them; ours
   is the translation's definitions, so a method whose simp step leans
   on one reaches a residual that is the declared result itself, stated
   and out of reach.  Every entry cites the declaration it transplants.
   An entry may be a corpus goal's statement -- two Isabelle facts can
   translate onto one HOL4 theorem -- and the measurement then
   withholds it on that one goal, exactly as it withholds a citation
   that states its goal.  The list is the source's own ambient context
   and never a goal's answer.

   src/HOL/List.thy @ f7e02b7e declares [fold_append] simp, and
   List.thy:3424 [foldl_append] is reached through it.  The same file
   declares [takeWhile_append1] and [takeWhile_append2] simp, which is
   how a source proof that pushes a takeWhile across an append never
   names them: List.thy:2545 [takeWhile_append] states the two together
   and still cites them, and List.thy:4637 [extract_Some_iff] reaches
   one after unfolding [extract].

   Relation.thy:1572 declares [Image_singleton_iff] [iff]: the simpset
   takes a relational image of a singleton apart, though [Image] itself
   is a plain definition and stays folded.  String.thy:64 [char_of_char]
   and String.thy:91 [of_char_of] are the roundtrip pair Isabelle
   declares simp about [char_of], whose own definition it withholds;
   neither line was mined into the corpus, so transplanting them hands
   no goal its own statement.

   List.thy:2826 declares [nth_zip] simp, which is how a source proof
   that indexes into a zip never names it; HOL4's [EL_ZIP] asks for
   equal lengths instead of the two bounds the truncating ZIP needs,
   so the translation states Isabelle's form.

   List.thy declares simp the results about [upt] that a source proof
   about an interval never names: what its set, length, elements, head,
   tail, last element, prefixes and suffixes are, when it is empty,
   that it is distinct and sorted, and that removing duplicates from it
   or sorting it changes nothing (:1381, :3463-3522, :3837, :4294,
   :5989, :6208, :6412), and that the sorted list of a half-open
   interval of numbers is the interval (:6831).  [upt] is a constant of
   the translation, so none of them comes from HOL4's library.  The
   sites below are the lines at the corpus commit f7e02b7e, where the
   goals' own lines are counted.

   Map.thy:91-92 states [map_of]'s clauses as equations between
   functions, and Map.thy declares [map_add_empty] (:346),
   [map_add_upd] (:369) and [map_of_append] (:378) simp.  That is the
   whole context a source proof about a list update runs in: it splits
   the association list at the append, reads the last pair as an
   update, and drops the empty map, naming none of them.  HOL4's
   recursion takes the key as well, so the translation's own clauses
   are the pointwise reading and the unapplied map the three rewrites
   need is never exposed; the two clauses are restated here in the
   source's form.

   Map.thy declares [map_add_find_right], [map_add_assoc],
   [map_le_refl] and [map_le_map_add] simp and [map_add_None] iff,
   about [map_add] and [map_le], whose definitions it withholds: a
   method that never names [map_add_def] still reads a value out of the
   right-hand map, reassociates two of them, and settles the order
   between a map and a sum it is part of.

   Fun.thy declares [fun_upd_apply] (:881) and [fun_upd_upd] (:892)
   simp and [fun_upd_triv] (:878) iff, about [fun_upd], whose
   definition it withholds.  They are what a source proof about an
   update runs on: the first takes the constant apart wherever the
   proof reaches a point, and the other two are the only two shapes
   Isabelle collapses without one.

   The facts about [inj_on] that Isabelle declares simp or iff reach a
   source proof about an injective function without being named:
   Fun.thy:196 [inj_on_id], :199 [inj_on_id2] and :248
   [inj_singleton] simp and :251 [inj_on_empty] and :257
   [inj_on_insert] iff, Option.thy:46 [inj_Some] simp,
   Product_Type.thy:1223 [inj_on_apfst], :1226 [inj_apfst], :1229
   [inj_on_apsnd] and :1232 [inj_apsnd] simp, List.thy:852
   [inj_on_Cons1] and :1201 [inj_map_eq_map] simp, List.thy:1210
   [inj_map] and :1292 [inj_on_rev] iff, and Map.thy:394
   [inj_on_map_add_dom] iff.

   List.thy introduces [lists] as an inductive set (:6913) and leaves
   its definition folded, declaring instead [lists.Nil] (:6917) and
   [lists_Int_eq] (:6946), [lists_empty] (:6978) and [lists_UNIV]
   (:6981) simp.  Reading the definition as ambient instead -- which is
   what a set whose introduction rules carry simp otherwise means -- is
   generous in one direction and disarming in the other: Isabelle's simp
   takes a nil or a cons apart and never touches a [lists] at a list
   variable, while unfolding the definition rewrites every occurrence
   and leaves the classical rules below, all stated about the constant,
   matching nothing.  [list_L6972] is the goal that separates them --
   [lists A SUBSET lists B] from [A SUBSET B] is settled by the three
   declarations and not by any rewrite.

   List.thy:7769 introduces [measures] by a plain definition and
   declares its two recursion clauses, :7775 [in_measures], simp.  The
   translation introduces it the same way, so the clauses are a
   consequence here too, and that transplant is the whole simpset a
   source proof about a list of measure functions runs in.  It unfolds
   to Isabelle's equal-length [lex], whose own ambient facts -- :7283
   and :7286 [iff], :7289 and :7351 [simp] -- have no HOL4 constant to
   sit on: LLEX is the prefix order and SHORTLEX compares lengths
   first, so neither one's declarations reach two lists already known
   to be the same length.

   List.thy:7120 introduces [lenlex] by a plain definition of the same
   shape -- an [inv_image] of the pair product of [less_than] and that
   same [lex] -- and declares :7300 [Nil_lenlex_iff1] and :7301
   [Nil_lenlex_iff2] simp.  The pair product carries an ambient fact
   of its own, Wellfounded.thy:1318 [asym_lex_prod], which is what
   takes the asymmetry of the two components across it.  HOL4 has the
   product as [LEX] and the inverse image as [inv_image], so the rules
   about those two are seeded; [asym] is Isabelle's abbreviation over
   a set the translation writes out, and has no HOL4 constant to sit
   on.

   List.thy:6618-6777 is the locale [folding_insort_key], whose
   assumption [inj_on f S] fixes the key of [sorted_key_list_of_set],
   and inside it Isabelle declares simp the fold's [empty], [infinite]
   and [insert] (:6631, from Finite_Set.thy:1604-1610) and :6663
   [sorted_key_list_of_set_insert_remove], :6669 [..._eq_Nil_iff],
   :6674 [set_...], :6680 [sorted_...], :6693 [distinct_...], :6703
   [length_...] and :6727 [strict_sorted_...].  The translation states
   each with the locale's assumption as a premise, and they are in
   scope only up to the locale's [end] at :6777.  The [sorted_list_of_set]
   interpretation at :6788 declares the same facts at the identity key
   and the whole type for every linorder.  Those that need the order
   carry the linorder premise and are class facts, declared at the
   goal's sort; the others are stated without it.

   Lattices_Big.thy interprets [Min] at :460 and declares simp what a
   source proof about the least element of a finite set never names:
   the locale's [singleton] (:41), [Min_in] (:530), [Min_const]
   (:571), [Min_le] (:574), [Min_ge_iff] (:629) and [Min_gr_iff]
   (:637), the last three class facts in the same way.  The locale's
   [insert] (:67) is simp too, and is not carried: its right side is
   [min], which the translation does not render over a premise.

   Set_Interval.thy:1467 declares [card_atLeastLessThan] simp at nat.
   The interval's own simp rule at :198 unfolds it to its membership
   condition, so the fact reaches only a proof that takes that rule
   out, as List.thy:5409 does.

   Option.thy declares [these_empty] (:288), [these_insert_None]
   (:291), [these_insert_Some] (:294) and [these_image_Some_eq] (:311)
   simp, about [these], whose definition it withholds, and Set.thy:1844
   declares [the_elem_eq] simp about [the_elem].

   Set.thy:1251 [insert_disjoint] and :1256 [disjoint_insert] are simp
   about a constant HOL4 has, the intersection, and pred_set states
   them only through DISJOINT; the translation of [disjnt] unfolds to
   an intersection, and the facts are what Isabelle's simp reads it
   with.

   String.thy:141 declares [inj_on_char_of_nat] simp, which is how
   [card_image]'s premise is discharged where a source proof counts
   the characters.

   String.thy:24 [datatype char] gives its simpset [char.inject] and
   [char.sel] and no equation for the constructor [Char]: a source
   proof reads a character's digits off the constructor and never
   unfolds it.

   [zip_Cons] is the second equation of List.thy:174 [primrec zip],
   which the source takes back out of its simpset at :2743; HOL4's own
   simpset has the other one.

   The [shuffles_nil_right] row is not a declaration but an equation:
   List.thy:315 states [shuffles xs [] = {xs}] at a list variable, and
   HOL4 takes the definition's rows apart to make them disjoint, so the
   equation its ambient definition keeps is the cons case.  A goal
   spelling the variable case is one the source's simpset rewrites and
   the translation's would not, and the row puts it back. *)
val declared_results =
  let
    fun named name =
      {name = "parityTranslation$" ^ name,
       theorem = DB.fetch "parityTranslation" name}
  in
    map named
      ["source_fun_upd_apply",
       "source_fun_upd_upd",
       "source_fun_upd_triv",
       "source_fold_append",
       "source_takeWhile_append1",
       "source_takeWhile_append2",
       "source_nth_zip",
       "source_set_upt",
       "source_upt_conv_Nil",
       "source_upt_eq_Nil_conv",
       "source_upt_rec_numeral",
       "source_length_upt",
       "source_nth_upt",
       "source_hd_upt",
       "source_tl_upt",
       "source_last_upt",
       "source_take_upt",
       "source_drop_upt",
       "source_distinct_upt",
       "source_remdups_upt",
       "source_sorted_wrt_upt",
       "source_sorted_upt",
       "source_sort_upt",
       "source_sorted_list_of_set_range",
       "source_partition_filter_conv",
       "source_upto_rec_numeral",
       "source_upto_empty",
       "source_upto_single",
       "source_upto_nil",
       "source_upto_nil2",
       "source_set_upto_interval",
       "source_length_upto",
       "source_nth_upto",
       "source_sorted_wrt_upto",
       "source_distinct_upto",
       "source_sorted_upto",
       "source_sort_upto",
       "source_sorted_lift_of_set_eq_upto",
       "source_rotate0",
       "source_rotate_Suc",
       "source_map_of_Nil",
       "source_map_add_empty",
       "source_map_of_Cons",
       "source_map_of_append",
       "source_map_add_upd",
       "source_map_add_find_right",
       "source_map_add_assoc",
       "source_map_add_None",
       "source_map_le_refl",
       "source_map_le_map_add",
       "source_mem_Sigma_iff",
       "source_inj_swap",
       "source_surj_swap",
       "source_UNIV_Times_UNIV",
       "source_inj_on_id",
       "source_inj_on_id2",
       "source_inj_singleton",
       "source_inj_on_empty",
       "source_inj_on_insert",
       "source_inj_Some",
       "source_inj_on_apfst",
       "source_inj_apfst",
       "source_inj_on_apsnd",
       "source_inj_apsnd",
       "source_inj_on_Cons1",
       "source_inj_map_eq_map",
       "source_inj_map",
       "source_inj_on_rev",
       "source_inj_on_map_add_dom",
       "source_rel_image_singleton",
       "source_char_roundtrip",
       "source_code_roundtrip",
       "source_lists_Nil",
       "source_lists_Int_eq",
       "source_lists_empty",
       "source_lists_UNIV",
       "source_Nil_notin_lex",
       "source_Nil_lenlex_iff1",
       "source_Nil_lenlex_iff2",
       "source_Nil2_notin_lex",
       "source_Cons_in_lex",
       "source_lexl_not_refl",
       "source_asym_lex_prod",
       "source_not_Nil_listrel1",
       "source_not_listrel1_Nil",
       "source_Cons_listrel1_Cons",
       "source_in_measures",
       "source_shuffles_nil_right",
       "source_zip_Cons",
       "source_these_empty",
       "source_these_insert_None",
       "source_these_insert_Some",
       "source_these_image_Some_eq",
       "source_the_elem_eq",
       "source_insert_disjoint",
       "source_disjoint_insert",
       "source_inj_on_char_of_nat",
       "source_char_inject",
       "source_char_sel",
       "source_insort_key_not_nil",
       "source_fold_insort_key_empty",
       "source_fold_insort_key_infinite",
       "source_fold_insort_key_insert",
       "source_sorted_key_list_of_set_insert_remove",
       "source_sorted_key_list_of_set_eq_Nil_iff",
       "source_set_sorted_key_list_of_set_in_locale",
       "source_sorted_sorted_key_list_of_set_in_locale",
       "source_distinct_sorted_key_list_of_set",
       "source_length_sorted_key_list_of_set_in_locale",
       "source_strict_sorted_key_list_of_set",
       "source_sorted_list_of_set_empty",
       "source_sorted_list_of_set_infinite",
       "source_sorted_list_of_set_insert",
       "source_sorted_list_of_set_insert_remove",
       "source_sorted_list_of_set_eq_Nil_iff",
       "source_set_sorted_list_of_set",
       "source_sorted_sorted_list_of_set",
       "source_all_distinct_sorted_list_of_set",
       "source_length_sorted_list_of_set",
       "source_strict_sorted_list_of_set",
       "source_Min_singleton",
       "source_Min_in",
       "source_Min_const",
       "source_Min_le",
       "source_Min_ge_iff",
       "source_Min_gr_iff",
       "source_card_lessThan",
       "source_card_atMost",
       "source_card_atLeastLessThan",
       "source_empty_bind",
       "source_uminus_apply"]
  end

(* The declared results above that hold only of an order, stated on
   the linorder premise and declared at the goal's sort. *)
val class_results =
  ["parityTranslation$source_fold_insort_key_insert",
   "parityTranslation$source_sorted_key_list_of_set_insert_remove",
   "parityTranslation$source_sorted_sorted_key_list_of_set_in_locale",
   "parityTranslation$source_strict_sorted_key_list_of_set",
   "parityTranslation$source_sorted_list_of_set_insert",
   "parityTranslation$source_sorted_list_of_set_insert_remove",
   "parityTranslation$source_sorted_sorted_list_of_set",
   "parityTranslation$source_strict_sorted_list_of_set",
   "parityTranslation$source_Min_le",
   "parityTranslation$source_Min_ge_iff",
   "parityTranslation$source_Min_gr_iff"]

(* Class facts.  The translation renders an Isabelle type class as an
   explicit HOL4 structure, and a goal about a class operator as a goal
   with the structure as a premise: [sorted] over a [linorder] is
   [WeakLinearOrder le ==> ...].  What Isabelle's simpset and claset
   hold about a class are then facts about the premise, and they are
   carried stated on it, each dated at the class declaration, in scope
   by theory order like any other ambient result, and reaching only
   the methods that read a simpset or a claset.  Two kinds occur:

   - A subclass inclusion.  A rule stated for [monoid_add] applies to
     every [comm_monoid_add], because Groups.thy:293 declares the one a
     subclass of the other.  HOL4's library states its facts about the
     weakest structure that has them -- [monoidTheory.monoid_lid], the
     neutral law Isabelle declares simp for [monoid_add], is about
     [Monoid] -- so the inclusion is the implication between the two
     structures, a rewrite with which a simp step discharges the rule's
     condition as Isabelle's class reasoning does.

   - A class fact Isabelle declares [simp], [iff] or [intro].  It is
     stated on the premise, [!r. C r ==> P r], and declared under
     Isabelle's attribute at the goal's sort: at each premise [C t] the
     goal states, with [t] fixed ([benchLib.set_class_facts]).  The
     instance's head is the goal's own relation, as Isabelle's is the
     operator at the fixed type, so it neither matches an unrelated
     application nor leaves a side condition: Isabelle's [iff] on
     [~(x < x)] is a rewrite to False and a safe elimination, on
     [x <= x] a rewrite to True and a safe introduction, and so is the
     instance's.

   Every such fact of the classes the premises render is carried, and
   none is chosen by what a goal needs.  For the order classes
   ([preorder], [order], [linorder]: WeakLinearOrder le renders a
   [linorder]'s <=, StrongLinearOrder lt its <) Orderings.thy declares
   two:

   - Orderings.thy:208 [order_refl] [iff], x <= x, carried as
     [WeakLinearOrder le ==> !x. le x x];
   - Orderings.thy:228 [less_irrefl] [iff], ~(x < x), carried as
     [StrongLinearOrder lt ==> !x. ~lt x x];

   both [iff], as Isabelle declares them.

   Its other [simp] facts are not class facts the premises cover:
   [extremum] and [extremum_strict] (:151, :162) and :1109-1158 are
   about the bottom and top of [order_bot] and [order_top], which no
   premise has; [max_min_same] (:1075) is about [max] and [min], which
   the translation does not render over a premise; :1348-1357 are the
   bool instance.  For [comm_monoid_add] the class's [simp] facts are
   the neutral laws of [sublocale add: monoid] (Groups.thy:72-73,
   :281), which HOL4's [monoid_lid] and [monoid_rid] state for [Monoid]
   and the inclusion above reaches.

   The kind was approved by the owner on 2026-12-18 ("Ambient class
   facts"); declaring the facts at the goal's sort, rather than as
   destruction rules on the premise, is the coordinator decision of
   the same day, which supersedes that form. *)
val class_inclusions =
  [{name = "parityTranslation$source_abelian_monoid_is_monoid",
    theorem =
      DB.fetch "parityTranslation" "source_abelian_monoid_is_monoid"}]

val class_facts =
  map
    (fn name =>
      {name = "parityTranslation$" ^ name,
       theorem = DB.fetch "parityTranslation" name})
    ["source_weak_linear_refl", "source_strong_linear_irrefl"]


(* An alias definition is ambient, so by the time one of the lemmas
   above is tried the goal no longer spells the alias: [source_of_char]
   is gone and ORD stands where it was.  A lemma still stated on the
   alias then matches nothing -- [source_code_roundtrip] is the ambient
   reading of Isabelle's [of_char_of], and the residual it has to close
   spells the same term with ORD.  A Notation definition is ambient
   too, and stands for what the source spells inline -- an Isabelle
   abbreviation the parser expands, or, for [source_strict_sorted], the
   [sorted_wrt (<)] the source writes, there being no [strict_sorted]
   at f7e02b7e: [strict_sorted_list_of_set] is a [sorted_wrt (<)]
   statement, which is what a strict sortedness reached by unfolding a
   cons is left as.
   Reading the lemmas through the aliases and the notations states
   them in the vocabulary the ambient set leaves, and makes which of
   the two rules reaches a term first stop mattering.  Only these two
   kinds are unfolded: an alias renames a constant argument for
   argument and a notation is the source's own spelling, so the
   reading is the same statement. *)
fun introduced_as kind =
  List.filter
    (fn {name, ...} : benchLib.named_thm =>
      List.exists
        (fn (entry, introduction, _) =>
          entry = name andalso introduction = kind)
        benchIsabelleAmbient.introductions)
    definitions

val alias_definitions = introduced_as benchIsabelleAmbient.Alias
val notation_definitions = introduced_as benchIsabelleAmbient.Notation

fun through_abbreviations ({name, theorem} : benchLib.named_thm) =
  {name = name,
   theorem =
     Rewrite.PURE_REWRITE_RULE
       (map #theorem (alias_definitions @ notation_definitions)) theorem}

(* Class instances.  Isabelle's unification discharges a sort
   constraint at a type the class has an instance for, in every method;
   the translation makes the constraint a premise, so an instance is the
   premise at that type, carried as a rewrite that settles it.  The
   order classes' instances at the types the corpus orders are [nat]
   (Nat.thy:388) and [int] (Int.thy:84), whose <= and < render the two
   premises.  An [iff] would hand the claset the same four facts too:
   no goal's outcome differs, and the heaviest goals took 2-3% longer
   preparing the extra rules. *)
val class_instances =
  map
    (fn name =>
      {name = "parityTranslation$" ^ name,
       theorem = DB.fetch "parityTranslation" name})
    ["source_num_weak_linear_order", "source_num_strong_linear_order",
     "source_int_weak_linear_order", "source_int_strong_linear_order"]

val ambient_lemmas =
  map through_abbreviations
    (sorted_wrt_correspondence :: class_inclusions @ class_instances @
     declared_results)

val _ =
  benchLib.set_class_facts
    (map #theorem class_facts @
     List.mapPartial
       (fn {name, theorem} : benchLib.named_thm =>
         if Lib.mem name class_results then SOME theorem else NONE)
       ambient_lemmas)

(* Isabelle's simpset carries a [fun]'s equations and not a plain
   [definition]'s, so the ambient set is the translation's definitions
   cut to that line.  [benchIsabelleAmbient] draws it one constant at a
   time against the Isabelle source, and raises on a definition it does
   not cover: a definition added to the translation is measured only
   once someone has read how Isabelle introduces it. *)
val ambient_definitions =
  List.filter
    (fn {name, ...} : benchLib.named_thm =>
      benchIsabelleAmbient.is_ambient name)
    definitions

(* The claset half.  Isabelle declares these about a constant whose
   definition it withholds, with a classical attribute rather than
   [simp], and its [blast], [safe], [clarify], [auto] and [force] read
   them without naming them.  A rewrite cannot stand in for one: the
   rules above match a map sum under [= NONE] or build one from a
   value, and none of them takes a sum apart under [= SOME x], which is
   the residual Isabelle's [dest!] rule closes.  As with the rewrites,
   a rule that states a corpus goal is withheld on that goal.

   An entry carries the class Isabelle gives it, [!] safe and plain
   unsafe, with one exception.  A safe elimination whose major premise
   is entirely schematic is applied at every tableau node, where it
   meets the undetermined literals a witness-guessing branch leaves
   behind and multiplies the branches.  [map_add_SomeD] is that shape,
   and [map_L611] closes with it unsafe as well as safe, so it is
   carried unsafe against its [dest!].  The Sigma rules stay safe:
   their major premise names the constant, so a tableau node meets
   them only where a Sigma is on the branch, and they close
   [split_paired_Ball_Sigma], its [Bex] twin, [Times_subset_cancel2]
   and [SigmaE], the first of which unsafe rules do not close within
   the budget. *)
val declared_rules =
  let
    fun named constructor safety name =
      constructor
        (safety,
         through_abbreviations
           {name = "parityTranslation$" ^ name,
            theorem = DB.fetch "parityTranslation" name})
  in
    [(* src/HOL/Map.thy:359 [map_add_SomeD], declared [dest!]. *)
     named benchLib.DestAdd benchLib.UnsafeRule "source_map_add_SomeD",
     (* src/HOL/Product_Type.thy:1028 [SigmaI], declared [intro!]. *)
     named benchLib.IntroAdd benchLib.SafeRule "source_SigmaI",
     (* src/HOL/Product_Type.thy:1031 [SigmaE], declared [elim!]. *)
     named benchLib.ElimAdd benchLib.SafeRule "source_SigmaE",
     (* src/HOL/List.thy:6917 [lists.Nil], declared [intro!] as well as
        simp. *)
     named benchLib.IntroAdd benchLib.SafeRule "source_lists_Nil",
     (* src/HOL/List.thy:6965 [in_listsD], declared [dest!]. *)
     named benchLib.DestAdd benchLib.SafeRule "source_in_listsD",
     (* src/HOL/List.thy:6970 [in_listsI], declared [intro!]. *)
     named benchLib.IntroAdd benchLib.SafeRule "source_in_listsI",
     (* src/HOL/List.thy:7139 [wf_lex], declared [intro!].  HOL4 has no
        equal-length lexicographic order to state it about, so unlike
        [wf_inv_image] and [wf_less_than] -- seeded on WF_inv_image and
        WF_LESS -- this one has nowhere to sit but the translation. *)
     named benchLib.IntroAdd benchLib.SafeRule "source_wf_lex",
     (* src/HOL/List.thy:7253 [wf_lenlex], declared [intro!], and
        :7279 [lenlex_transI], declared [intro].  [lenlex] composes in
        the source as well, so neither rule has a HOL4 carrier once it
        is stated that way. *)
     named benchLib.IntroAdd benchLib.SafeRule "source_wf_lenlex",
     named benchLib.IntroAdd benchLib.UnsafeRule "source_lenlex_transI",
     (* src/HOL/List.thy:7829 [Cons_listrel1E1] and :7836
        [Cons_listrel1E2], both declared [elim!]; :7890
        [Cons_acc_listrel1I], declared [intro!]. *)
     named benchLib.ElimAdd benchLib.SafeRule "source_Cons_listrel1E1",
     named benchLib.ElimAdd benchLib.SafeRule "source_Cons_listrel1E2",
     named benchLib.IntroAdd benchLib.SafeRule
       "source_Cons_acc_listrel1I",
     (* src/HOL/HOL.thy:940 [the_equality], declared [intro].  The
        corpus reads THE as Hilbert choice, so this is also
        Hilbert_Choice.thy:82 [some_equality], declared [intro] later
        in every theory that has it. *)
     named benchLib.IntroAdd benchLib.UnsafeRule "source_the_equality"]
  end

(* Isabelle's [iff] declares one theorem into both its simpset and its
   claset, and the rules the claset gets are derived from the
   equivalence rather than stated.  An entry declared that way is
   carried as an [iff] and reaches a method reading either half; an
   entry declared [simp] is a rewrite and reaches only the simpset
   half.  Carrying an [iff] as a rewrite alone would leave Isabelle's
   [blast], [safe] and [clarify] without a declaration they had --
   [mem_Sigma_iff] is what closes the [Sigma] distributivity goals
   there, and every one of them is proved [by blast]. *)
val iff_declarations =
  ["parityTranslation$source_map_add_None",
   "parityTranslation$source_rel_image_singleton",
   "parityTranslation$source_mem_Sigma_iff",
   (* src/HOL/List.thy:6954 [append_in_lists_conv], declared [iff]. *)
   "parityTranslation$source_append_in_lists_conv",
   (* src/HOL/List.thy:6948 [Cons_in_lists_iff] is declared simp alone,
      and the claset halves the equivalence yields here are Isabelle's
      own two declarations about the same shape: :6918 [lists.Cons]
      [intro!] is its right-to-left reading and :6920 [listsE] [elim!]
      its left-to-right one.  Carrying it as an [iff] is those three
      declarations together and not more than Isabelle has. *)
   "parityTranslation$source_Cons_in_lists_iff",
   (* src/HOL/List.thy:7283 [Nil_notin_lex] and :7286 [Nil2_notin_lex],
      both declared [iff]. *)
   "parityTranslation$source_Nil_notin_lex",
   "parityTranslation$source_Nil2_notin_lex",
   (* src/HOL/List.thy:7806 [not_Nil_listrel1], :7809
      [not_listrel1_Nil] and :7812 [Cons_listrel1_Cons], all three
      declared [iff]. *)
   "parityTranslation$source_not_Nil_listrel1",
   "parityTranslation$source_not_listrel1_Nil",
   "parityTranslation$source_Cons_listrel1_Cons",
   (* src/HOL/Fun.thy:251 [inj_on_empty] and :257 [inj_on_insert],
      both declared [iff]. *)
   "parityTranslation$source_inj_on_empty",
   "parityTranslation$source_inj_on_insert",
   (* src/HOL/List.thy:1210 [inj_map], :1292 [inj_on_rev] and
      src/HOL/Map.thy:394 [inj_on_map_add_dom], all three declared
      [iff]. *)
   "parityTranslation$source_inj_map",
   "parityTranslation$source_inj_on_rev",
   "parityTranslation$source_inj_on_map_add_dom"]

fun ambient_argument (named as {name, ...} : benchLib.named_thm) =
  if List.exists (fn entry => entry = name) iff_declarations then
    benchLib.IffAdd named
  else benchLib.RewriteAdd named

val arguments =
  map ambient_argument (ambient_definitions @ ambient_lemmas) @
  declared_rules @ map benchLib.IffAdd class_facts

val _ = benchLib.set_ambient_citations arguments

(* Where Isabelle declares each result and rule the ambient set
   transplants: the line whose attribute puts it in the default simpset
   or claset, which is also the line from which it is in scope.  A
   definition's line [benchIsabelleAmbient] records already, and an
   argument the tables do not cover raises there. *)
val declaration_sites =
  [("parityTranslation$source_num_weak_linear_order",
    "src/HOL/Nat.thy:388"),
   ("parityTranslation$source_num_strong_linear_order",
    "src/HOL/Nat.thy:388"),
   ("parityTranslation$source_int_weak_linear_order",
    "src/HOL/Int.thy:84"),
   ("parityTranslation$source_int_strong_linear_order",
    "src/HOL/Int.thy:84"),
   ("parityTranslation$source_card_lessThan",
    "src/HOL/Set_Interval.thy:1461"),
   ("parityTranslation$source_card_atMost",
    "src/HOL/Set_Interval.thy:1464"),
   ("parityTranslation$source_card_atLeastLessThan",
    "src/HOL/Set_Interval.thy:1467"),
   ("parityTranslation$source_empty_bind", "src/HOL/Set.thy:1874"),
   ("parityTranslation$source_uminus_apply", "src/HOL/Lattices.thy:688"),
   ("parityTranslation$source_sorted_wrt_bridge",
    "src/HOL/List.thy:409"),
   ("parityTranslation$source_abelian_monoid_is_monoid",
    "src/HOL/Groups.thy:293"),
   ("parityTranslation$source_weak_linear_refl",
    "src/HOL/Orderings.thy:208"),
   ("parityTranslation$source_strong_linear_irrefl",
    "src/HOL/Orderings.thy:228"),
   ("parityTranslation$source_fun_upd_apply", "src/HOL/Fun.thy:881"),
   ("parityTranslation$source_fun_upd_upd", "src/HOL/Fun.thy:892"),
   ("parityTranslation$source_fun_upd_triv", "src/HOL/Fun.thy:878"),
   ("parityTranslation$source_fold_append", "src/HOL/List.thy:3268"),
   ("parityTranslation$source_takeWhile_append1",
    "src/HOL/List.thy:2537"),
   ("parityTranslation$source_takeWhile_append2",
    "src/HOL/List.thy:2541"),
   ("parityTranslation$source_nth_zip", "src/HOL/List.thy:2826"),
   ("parityTranslation$source_set_upt", "src/HOL/List.thy:1381"),
   ("parityTranslation$source_upt_rec_numeral", "src/HOL/List.thy:3465"),
   ("parityTranslation$source_upt_conv_Nil", "src/HOL/List.thy:3467"),
   ("parityTranslation$source_upt_eq_Nil_conv", "src/HOL/List.thy:3470"),
   ("parityTranslation$source_length_upt", "src/HOL/List.thy:3500"),
   ("parityTranslation$source_nth_upt", "src/HOL/List.thy:3503"),
   ("parityTranslation$source_hd_upt", "src/HOL/List.thy:3506"),
   ("parityTranslation$source_tl_upt", "src/HOL/List.thy:3509"),
   ("parityTranslation$source_last_upt", "src/HOL/List.thy:3512"),
   ("parityTranslation$source_take_upt", "src/HOL/List.thy:3515"),
   ("parityTranslation$source_drop_upt", "src/HOL/List.thy:3522"),
   ("parityTranslation$source_distinct_upt", "src/HOL/List.thy:3837"),
   ("parityTranslation$source_remdups_upt", "src/HOL/List.thy:4294"),
   ("parityTranslation$source_sorted_wrt_upt", "src/HOL/List.thy:5989"),
   ("parityTranslation$source_sorted_upt", "src/HOL/List.thy:6208"),
   ("parityTranslation$source_sort_upt", "src/HOL/List.thy:6412"),
   ("parityTranslation$source_sorted_list_of_set_range",
    "src/HOL/List.thy:6831"),
   ("parityTranslation$source_partition_filter_conv",
    "src/HOL/List.thy:1838"),
   ("parityTranslation$source_upto_rec_numeral", "src/HOL/List.thy:3629"),
   ("parityTranslation$source_upto_empty", "src/HOL/List.thy:3635"),
   ("parityTranslation$source_length_upto", "src/HOL/List.thy:3658"),
   ("parityTranslation$source_distinct_upto", "src/HOL/List.thy:3840"),
   ("parityTranslation$source_sorted_upto", "src/HOL/List.thy:6211"),
   ("parityTranslation$source_sort_upto", "src/HOL/List.thy:6415"),
   ("parityTranslation$source_sorted_lift_of_set_eq_upto",
    "src/HOL/List.thy:6843"),
   ("parityTranslation$source_nth_upto", "src/HOL/List.thy:3668"),
   ("parityTranslation$source_upto_single", "src/HOL/List.thy:3638"),
   ("parityTranslation$source_upto_nil", "src/HOL/List.thy:3641"),
   ("parityTranslation$source_upto_nil2", "src/HOL/List.thy:3644"),
   ("parityTranslation$source_set_upto_interval", "src/HOL/List.thy:3661"),
   ("parityTranslation$source_sorted_wrt_upto", "src/HOL/List.thy:5992"),
   ("parityTranslation$source_rotate0", "src/HOL/List.thy:5191"),
   ("parityTranslation$source_rotate_Suc", "src/HOL/List.thy:5194"),
   ("parityTranslation$source_map_of_Nil", "src/HOL/Map.thy:91"),
   ("parityTranslation$source_map_add_empty", "src/HOL/Map.thy:346"),
   ("parityTranslation$source_map_of_Cons", "src/HOL/Map.thy:92"),
   ("parityTranslation$source_map_of_append", "src/HOL/Map.thy:378"),
   ("parityTranslation$source_map_add_upd", "src/HOL/Map.thy:369"),
   ("parityTranslation$source_map_add_find_right",
    "src/HOL/Map.thy:363"),
   ("parityTranslation$source_map_add_assoc", "src/HOL/Map.thy:352"),
   ("parityTranslation$source_map_add_None", "src/HOL/Map.thy:366"),
   ("parityTranslation$source_map_le_refl", "src/HOL/Map.thy:877"),
   ("parityTranslation$source_map_le_map_add", "src/HOL/Map.thy:887"),
   ("parityTranslation$source_mem_Sigma_iff",
    "src/HOL/Product_Type.thy:1073"),
   ("parityTranslation$source_inj_swap", "src/HOL/Product_Type.thy:979"),
   ("parityTranslation$source_surj_swap",
    "src/HOL/Product_Type.thy:985"),
   ("parityTranslation$source_UNIV_Times_UNIV",
    "src/HOL/Product_Type.thy:1064"),
   ("parityTranslation$source_inj_on_id", "src/HOL/Fun.thy:196"),
   ("parityTranslation$source_inj_on_id2", "src/HOL/Fun.thy:199"),
   ("parityTranslation$source_inj_singleton", "src/HOL/Fun.thy:248"),
   ("parityTranslation$source_inj_on_empty", "src/HOL/Fun.thy:251"),
   ("parityTranslation$source_inj_on_insert", "src/HOL/Fun.thy:257"),
   ("parityTranslation$source_inj_Some", "src/HOL/Option.thy:46"),
   ("parityTranslation$source_inj_on_apfst",
    "src/HOL/Product_Type.thy:1223"),
   ("parityTranslation$source_inj_apfst",
    "src/HOL/Product_Type.thy:1226"),
   ("parityTranslation$source_inj_on_apsnd",
    "src/HOL/Product_Type.thy:1229"),
   ("parityTranslation$source_inj_apsnd",
    "src/HOL/Product_Type.thy:1232"),
   ("parityTranslation$source_inj_on_Cons1", "src/HOL/List.thy:852"),
   ("parityTranslation$source_inj_map_eq_map", "src/HOL/List.thy:1201"),
   ("parityTranslation$source_inj_map", "src/HOL/List.thy:1210"),
   ("parityTranslation$source_inj_on_rev", "src/HOL/List.thy:1292"),
   ("parityTranslation$source_inj_on_map_add_dom", "src/HOL/Map.thy:394"),
   ("parityTranslation$source_rel_image_singleton",
    "src/HOL/Relation.thy:1572"),
   ("parityTranslation$source_char_roundtrip", "src/HOL/String.thy:64"),
   ("parityTranslation$source_code_roundtrip", "src/HOL/String.thy:91"),
   ("parityTranslation$source_map_add_SomeD", "src/HOL/Map.thy:359"),
   ("parityTranslation$source_SigmaI",
    "src/HOL/Product_Type.thy:1028"),
   ("parityTranslation$source_SigmaE",
    "src/HOL/Product_Type.thy:1031"),
   ("parityTranslation$source_lists_Nil", "src/HOL/List.thy:6917"),
   ("parityTranslation$source_lists_Int_eq", "src/HOL/List.thy:6946"),
   ("parityTranslation$source_Cons_in_lists_iff",
    "src/HOL/List.thy:6948"),
   ("parityTranslation$source_append_in_lists_conv",
    "src/HOL/List.thy:6954"),
   ("parityTranslation$source_in_listsD", "src/HOL/List.thy:6965"),
   ("parityTranslation$source_in_listsI", "src/HOL/List.thy:6970"),
   ("parityTranslation$source_lists_empty", "src/HOL/List.thy:6978"),
   ("parityTranslation$source_lists_UNIV", "src/HOL/List.thy:6981"),
   ("parityTranslation$source_Nil_notin_lex", "src/HOL/List.thy:7283"),
   ("parityTranslation$source_Nil2_notin_lex", "src/HOL/List.thy:7286"),
   ("parityTranslation$source_Cons_in_lex", "src/HOL/List.thy:7289"),
   ("parityTranslation$source_lexl_not_refl", "src/HOL/List.thy:7351"),
   ("parityTranslation$source_in_measures", "src/HOL/List.thy:7775"),
   ("parityTranslation$source_wf_lex", "src/HOL/List.thy:7139"),
   ("parityTranslation$source_wf_lenlex", "src/HOL/List.thy:7253"),
   ("parityTranslation$source_lenlex_transI", "src/HOL/List.thy:7279"),
   ("parityTranslation$source_Nil_lenlex_iff1",
    "src/HOL/List.thy:7300"),
   ("parityTranslation$source_Nil_lenlex_iff2",
    "src/HOL/List.thy:7301"),
   ("parityTranslation$source_asym_lex_prod",
    "src/HOL/Wellfounded.thy:1318"),
   ("parityTranslation$source_not_Nil_listrel1",
    "src/HOL/List.thy:7806"),
   ("parityTranslation$source_not_listrel1_Nil",
    "src/HOL/List.thy:7809"),
   ("parityTranslation$source_Cons_listrel1_Cons",
    "src/HOL/List.thy:7812"),
   ("parityTranslation$source_Cons_listrel1E1",
    "src/HOL/List.thy:7829"),
   ("parityTranslation$source_Cons_listrel1E2",
    "src/HOL/List.thy:7836"),
   ("parityTranslation$source_Cons_acc_listrel1I",
    "src/HOL/List.thy:7890"),
   ("parityTranslation$source_shuffles_nil_right",
    "src/HOL/List.thy:318"),
   ("parityTranslation$source_zip_Cons", "src/HOL/List.thy:176"),
   ("parityTranslation$source_these_empty", "src/HOL/Option.thy:288"),
   ("parityTranslation$source_these_insert_None",
    "src/HOL/Option.thy:291"),
   ("parityTranslation$source_these_insert_Some",
    "src/HOL/Option.thy:294"),
   ("parityTranslation$source_these_image_Some_eq",
    "src/HOL/Option.thy:311"),
   ("parityTranslation$source_the_equality", "src/HOL/HOL.thy:940"),
   ("parityTranslation$source_the_elem_eq", "src/HOL/Set.thy:1844"),
   ("parityTranslation$source_insert_disjoint", "src/HOL/Set.thy:1251"),
   ("parityTranslation$source_disjoint_insert", "src/HOL/Set.thy:1256"),
   ("parityTranslation$source_inj_on_char_of_nat",
    "src/HOL/String.thy:141"),
   ("parityTranslation$source_char_inject", "src/HOL/String.thy:24"),
   ("parityTranslation$source_char_sel", "src/HOL/String.thy:24"),
   ("parityTranslation$source_insort_key_not_nil",
    "src/HOL/List.thy:6301"),
   ("parityTranslation$source_fold_insort_key_empty",
    "src/HOL/List.thy:6631"),
   ("parityTranslation$source_fold_insort_key_infinite",
    "src/HOL/List.thy:6631"),
   ("parityTranslation$source_fold_insort_key_insert",
    "src/HOL/List.thy:6631"),
   ("parityTranslation$source_sorted_key_list_of_set_insert_remove",
    "src/HOL/List.thy:6663"),
   ("parityTranslation$source_sorted_key_list_of_set_eq_Nil_iff",
    "src/HOL/List.thy:6669"),
   ("parityTranslation$source_set_sorted_key_list_of_set_in_locale",
    "src/HOL/List.thy:6674"),
   ("parityTranslation$source_sorted_sorted_key_list_of_set_in_locale",
    "src/HOL/List.thy:6680"),
   ("parityTranslation$source_distinct_sorted_key_list_of_set",
    "src/HOL/List.thy:6693"),
   ("parityTranslation$source_length_sorted_key_list_of_set_in_locale",
    "src/HOL/List.thy:6703"),
   ("parityTranslation$source_strict_sorted_key_list_of_set",
    "src/HOL/List.thy:6727"),
   ("parityTranslation$source_sorted_list_of_set_empty",
    "src/HOL/List.thy:6788"),
   ("parityTranslation$source_sorted_list_of_set_infinite",
    "src/HOL/List.thy:6788"),
   ("parityTranslation$source_sorted_list_of_set_insert",
    "src/HOL/List.thy:6788"),
   ("parityTranslation$source_sorted_list_of_set_insert_remove",
    "src/HOL/List.thy:6788"),
   ("parityTranslation$source_sorted_list_of_set_eq_Nil_iff",
    "src/HOL/List.thy:6788"),
   ("parityTranslation$source_set_sorted_list_of_set",
    "src/HOL/List.thy:6788"),
   ("parityTranslation$source_sorted_sorted_list_of_set",
    "src/HOL/List.thy:6788"),
   ("parityTranslation$source_all_distinct_sorted_list_of_set",
    "src/HOL/List.thy:6788"),
   ("parityTranslation$source_length_sorted_list_of_set",
    "src/HOL/List.thy:6788"),
   ("parityTranslation$source_strict_sorted_list_of_set",
    "src/HOL/List.thy:6788"),
   ("parityTranslation$source_Min_singleton",
    "src/HOL/Lattices_Big.thy:460"),
   ("parityTranslation$source_Min_in", "src/HOL/Lattices_Big.thy:530"),
   ("parityTranslation$source_Min_const",
    "src/HOL/Lattices_Big.thy:571"),
   ("parityTranslation$source_Min_le", "src/HOL/Lattices_Big.thy:574"),
   ("parityTranslation$source_Min_ge_iff",
    "src/HOL/Lattices_Big.thy:629"),
   ("parityTranslation$source_Min_gr_iff",
    "src/HOL/Lattices_Big.thy:637")]

(* What the folding_insort_key locale declares, in its own context. *)
val folding_insort_key_rows =
  map (fn name => "parityTranslation$" ^ name)
    ["source_fold_insort_key_empty",
     "source_fold_insort_key_infinite",
     "source_fold_insort_key_insert",
     "source_sorted_key_list_of_set_insert_remove",
     "source_sorted_key_list_of_set_eq_Nil_iff",
     "source_set_sorted_key_list_of_set_in_locale",
     "source_sorted_sorted_key_list_of_set_in_locale",
     "source_distinct_sorted_key_list_of_set",
     "source_length_sorted_key_list_of_set_in_locale",
     "source_strict_sorted_key_list_of_set"]

(* Where the source takes a declaration back: from a [declare X [simp
   del]] on, a goal reads the context without it, as it never had it
   above the declaration. *)
val withdrawal_sites =
  [("parityTranslation$source_zip_Cons", "src/HOL/List.thy:2743"),
   ("source_partition_def", "src/HOL/List.thy:1843")] @
  (* The end of the folding_insort_key locale's context. *)
  map (fn name => (name, "src/HOL/List.thy:6777")) folding_insort_key_rows

(* Statements inside a locale that [lemma (in linorder)] makes in
   linorder's context instead, where the locale's declarations do not
   apply: List.thy:6737-6763 @ f7e02b7e, [strict_sorted_equal] and
   [strict_sorted_equal_Uniq].  Each range is a file, its first and
   its last line, and the declarations it leaves out. *)
val foreign_targets =
  [(("src/HOL/List.thy", 6737, 6763), folding_insort_key_rows)]

fun declaration_site name =
  case List.find (fn (entry, _) => entry = name) declaration_sites of
      SOME (_, where_) => where_
    | NONE => benchIsabelleAmbient.location name

val argument_sites =
  map (fn argument =>
    (argument, benchIsabelleAmbient.parse_location
      (declaration_site (benchLib.argument_name argument)))) arguments

(* Memoised on the goal's file: whether a declaration in another file
   is in scope depends only on the goal's file.  A same-file
   declaration keeps its site for the per-line check in
   [arguments_at]. *)
val arguments_in_file =
  memoUtil.keyed_memo
    (fn (file : string, _) => fn (previous, _) => file = previous)
    (fn site as (file, _) =>
      let
        fun eligible (argument, declared as (declared_file, _)) =
          if declared_file = file then SOME (argument, SOME declared)
          else if
            benchIsabelleAmbient.in_scope_at {declared = declared, goal = site}
          then SOME (argument, NONE)
          else NONE
      in
        List.mapPartial eligible argument_sites
      end)

(* Isabelle's ambient context is theory-ordered: a goal reads what its
   own theory has declared above it and what its ancestors declare, not
   what the library declares somewhere.  This is the cut, and it is the
   set the measurement uses.  [goal] is the goal's own Isabelle line,
   which is mined provenance and not anything about the goal's
   statement, so the context still cannot be tuned against one goal. *)
fun arguments_at goal =
  let
    val site = benchIsabelleAmbient.parse_location goal
    fun in_scope declared =
      benchIsabelleAmbient.in_scope_at {declared = declared, goal = site}
    val (goal_file, goal_line) = site
    val elsewhere =
      List.concat
        (List.mapPartial
           (fn ((file, first, last), names) =>
              if file = goal_file andalso first <= goal_line andalso
                 goal_line <= last
              then SOME names
              else NONE)
           foreign_targets)
    fun withdrawn argument =
      let val name = benchLib.argument_name argument
      in
        List.exists (equal name) elsewhere orelse
        (case List.find (fn (entry, _) => entry = name) withdrawal_sites of
             SOME (_, where_) =>
               in_scope (benchIsabelleAmbient.parse_location where_)
           | NONE => false)
      end
    fun before_goal (argument, NONE) = SOME argument
      | before_goal (argument, SOME declared) =
          if in_scope declared then SOME argument else NONE
  in
    List.filter (not o withdrawn)
      (List.mapPartial before_goal (arguments_in_file site))
  end

(* A definition unfolds one constant; a characterisation relates
   several.  [define_new_type_bijections] yields a single theorem whose
   clauses head on two different constants -- one of them stating
   [source_literal_valid r <=> source_literal_explode (source_literal_abs
   r) = r] -- and reading that as a definition would make every fact one
   ambient rewrite away from a goal count as stating it.  Clauses that
   all define the same head are what a wrapper and a [fun] definition
   look like, and the wrapper is what the comparison has to see
   through. *)
fun clausal term =
  let
    fun head clause =
      case Lib.total dest_eq (snd (strip_forall clause)) of
          NONE => NONE
        | SOME (left, _) =>
            Lib.total (#1 o dest_const) (fst (strip_comb left))
    val heads = map head (strip_conj (snd (strip_forall term)))
  in
    case heads of
        [] => false
      | first :: rest =>
          Option.isSome first andalso List.all (fn other => other = first) rest
  end

val wrapper_definitions =
  List.filter (clausal o concl o #theorem) definitions

(* The comparison that withholds a rule stating the goal reads these,
   and it lives in a module built below the translation theory.  Every
   definition is filtered, not just the ambient ones: a rule states a
   goal, or does not, whether or not the goal's context could have
   unfolded its way there. *)
val _ = benchLib.set_definitional_context (map #theorem wrapper_definitions)

(* The bridge is also the correspondence a recipe's own rules are
   offered across: it is what rewrites a goal out of [source_sorted_wrt]
   and into SORTED, so a cited rule stated on the translated predicate
   has to be available on the other side too.

   The alias definitions cross for the same reason.  They are ambient,
   so a goal spelling [source_lexord] spells LLEX by the time a rule is
   tried; the lemmas above are read through them where they are
   declared, and a citation the source method names is read nowhere.
   [list_L7508_lexord_trans] cites [lexord_partial_trans] as an intro
   rule and its residual is stated on LLEX, which that rule does not
   mention; across the correspondence the goal closes.  Crossed
   rather than read through, because the ambient context is cut to
   what was in scope at the goal's own line: a goal above the
   definition does not carry it and still spells the alias.

   The Notation definitions cross for the same reason.  Isabelle's
   [sorted] is an abbreviation of [sorted_wrt (<=)], so a cited lemma
   about a sorted list is a [sorted_wrt] statement, and the ambient
   bridge then takes it to SORTED; stated on [source_sorted], it would
   meet neither the goal the bridge has rewritten nor the bridge. *)
val _ =
  benchLib.set_correspondences
    (#theorem sorted_wrt_correspondence ::
     map #theorem (alias_definitions @ notation_definitions))

end
