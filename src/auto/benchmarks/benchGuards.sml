structure benchGuards :> benchGuards =
struct

open Abbrev HolKernel

val ERR = mk_HOL_ERR "benchGuards"

type finding = {id : string, detector : string, detail : string}

fun finding_text ({id, detector, detail} : finding) =
  detector ^ " " ^ id ^ ": " ^ detail

(* ------------------------------------------------------------------ *)
(* Shared helpers                                                      *)
(* ------------------------------------------------------------------ *)

fun location_name (DB.Local name) = name
  | location_name (DB.Stored name) = KernelSig.name_toString name

fun registered_definition theorem =
  List.exists
    (fn location =>
      let val name = location_name location
      in String.isSuffix "_def" name orelse String.isSuffix "_DEF" name
      end)
    (DB.revlookup theorem)

fun goal_constants goal =
  map (#1 o dest_const) (find_terms is_const goal)

(* A recipe with more than one component -- [Then] or [AllGoals] --
   repeats its common arguments in each, so the raw argument list names
   one theorem several times. *)
val distinct_by_name =
  listUtil.distinct_by String.compare (#name : benchLib.named_thm -> string)

fun supplied_theorems (entry : benchLib.corpus_goal) =
  distinct_by_name
    (List.mapPartial benchLib.named_theorem
       (benchLib.recipe_arguments (#recipe entry)))

(* ------------------------------------------------------------------ *)
(* A1 -- semantic recognition                                          *)
(* ------------------------------------------------------------------ *)

val recognition_budget = ref (Time.fromSeconds 2)

fun closes tactic goal =
  let
    fun run () =
      case Tactical.VALID tactic ([], goal) (Context.snapshot()) of
          ([], _) => true
        | _ => false
  in
    Timeout.apply (!recognition_budget) run ()
    handle Portable.Interrupt => raise Portable.Interrupt
         | _ => false
  end

fun symmetric theorems =
  List.mapPartial
    (fn theorem =>
      (SOME (Conv.GSYM theorem) handle HOL_ERR _ => NONE))
    theorems

(* METIS at its smallest useful budget.  A recognition witness is a
   near-immediate consequence of the supplied theorem; anything that needs
   a real saturation is not recognition. *)
fun metis_route theorems goal =
  let
    val saved = !metisTools.limit
    val _ = metisTools.limit := {time = SOME 0.5, infs = NONE}
    val result =
      closes (metisTools.METIS_TAC theorems) goal
      handle exn => (metisTools.limit := saved; raise exn)
  in
    metisTools.limit := saved; result
  end

val routes :
  (string * (thm list -> term -> bool)) list =
  [("MATCH_ACCEPT_TAC",
    fn theorems =>
      closes (Tactical.FIRST (map Tactic.MATCH_ACCEPT_TAC theorems))),
   ("REWRITE_TAC",
    fn theorems => closes (Rewrite.REWRITE_TAC theorems)),
   ("REWRITE_TAC[GSYM]",
    fn theorems => closes (Rewrite.REWRITE_TAC (symmetric theorems))),
   ("SIMP_TAC bool_ss",
    fn theorems =>
      closes (simpLib.SIMP_TAC boolSimps.bool_ss theorems)),
   ("MATCH_MP_TAC then SAFE_TAC",
    fn theorems =>
      closes
        (Tactical.THEN
           (Tactical.FIRST (map Tactic.MATCH_MP_TAC theorems),
            classicalLib.SAFE_TAC []))),
   ("METIS_TAC", metis_route)]

(* One goal is tested against several supplied theorems, and a route's
   ambient control run does not depend on the theorem.  Once it succeeds,
   the route cannot identify recognition by any theorem for that goal. *)
fun recognition_route_with controls goal theorem =
  if benchLib.theorem_is_goal goal theorem then SOME "syntactic"
  else
    let
      fun control (route, cache) =
        case !cache of
            SOME value => value
          | NONE =>
              let val value = route [] goal
              in cache := SOME value; value
              end
      fun recognises_by (_, route, cache) =
        !cache <> SOME true andalso
        route [theorem] goal andalso not (control (route, cache))
    in
      case List.find recognises_by controls of
          SOME (name, _, _) => SOME name
        | NONE => NONE
    end

fun controls_for () =
  map (fn (name, route) => (name, route, ref NONE)) routes

fun recognition_route goal theorem =
  recognition_route_with (controls_for ()) goal theorem

fun recognises goal theorem = Option.isSome (recognition_route goal theorem)

datatype origin = Cited | Declared | Seeded

type recognition =
  {id : string, theorem : string, route : string, origin : origin}

(* A recipe argument is [Cited] when the method's own citations resolve
   to it, and [Declared] when only the ambient context the recipe carries
   supplies it. *)
fun supplied_recognitions entry =
  let
    val controls = controls_for ()
    val cited = benchDerive.cited entry
    fun origin name =
      if List.exists (equal name) cited then Cited else Declared
  in
    List.mapPartial
      (fn ({name, theorem} : benchLib.named_thm) =>
        case recognition_route_with controls (#goal entry) theorem of
            NONE => NONE
          | SOME route =>
              SOME
                {id = #id entry, theorem = name, route = route,
                 origin = origin name})
      (supplied_theorems entry)
  end

(* A rule the corpus declares for every goal is not a recipe argument,
   so [supplied_theorems] never sees it -- and a seed that states a goal
   closes it by recognition exactly as a cited fact would.  This is the
   same detector over the ambient context.

   The translation's definitions are ambient too, and a goal wearing
   [source_lexord] needs them before a rule about [LLEX] can reach
   it, so they are supplied to the candidate run and to its control
   alike: what is measured is whether this one further rule turns the
   goal into a triviality. *)
fun defined_head theorem =
  let
    val body = snd (boolSyntax.strip_forall (concl theorem))
    val clause = hd (boolSyntax.strip_conj body)
    val (left, _) = boolSyntax.dest_eq (snd (boolSyntax.strip_forall clause))
  in
    SOME (#1 (dest_const (fst (strip_comb left))))
  end
  handle HOL_ERR _ => NONE | Empty => NONE

fun term_constants term =
  HOLset.addList
    (HOLset.empty String.compare,
     map (#1 o dest_const) (find_terms is_const term))

fun prepare_definition theorem =
  Option.map
    (fn head =>
      (head, theorem,
       Portable.HOLSusp.delay (fn () => term_constants (concl theorem))))
    (defined_head theorem)

(* Reuse the prepared heads while the installed definition list is shared. *)
val prepared_definitions =
  memoUtil.keyed_memo
    (fn previous => fn current => Portable.pointer_eq (previous, current))
    (List.mapPartial prepare_definition)

fun relevant_definitions goal =
  let
    val definitions = prepared_definitions (benchLib.definitional_theorems ())
    (* A wrapper over a wrapper needs the inner definition as well, so
       the set is closed under the constants the kept definitions
       introduce. *)
    fun close names kept 0 = kept
      | close names kept fuel =
          let
            val heads = map (fn (head, _, _) => head) kept
            val fresh =
              List.filter
                (fn (head, _, _) =>
                  HOLset.member (names, head) andalso
                  not (List.exists (equal head) heads))
                definitions
          in
            if null fresh then kept
            else
              close
                (List.foldl
                  (fn ((_, _, constants), set) =>
                    HOLset.union (set, Portable.HOLSusp.force constants))
                  names fresh)
                (kept @ fresh) (fuel - 1)
          end
  in
    map (fn (_, theorem, _) => theorem) (close (term_constants goal) [] 5)
  end

(* Recognition is a rule matching the goal, so the rule's own constants
   are the goal's.  Reading that off is what keeps a sweep over the
   whole ambient context affordable; like the syntactic test above it
   only ever accepts more candidates than it needs to. *)
fun ambient_candidates entry =
  let
    val goal = benchLib.unfolded (#goal entry)
    val logical =
      HOLset.addList
        (HOLset.empty String.compare,
         ["/\\", "\\/", "~", "==>", "=", "!", "?", "?!", "T", "F",
          "COND", "@"])
    val available = HOLset.union (term_constants goal, logical)
    val excluded = map #name (#excl entry)
    fun included name = not (List.exists (equal name) excluded)
    fun unavailable (_, tm) =
      if is_const tm andalso
         not (HOLset.member (available, #1 (dest_const tm))) then SOME ()
      else NONE
    fun within theorem =
      not (Option.isSome (gen_find_term unavailable (concl theorem)))
    val rules =
      List.mapPartial
        (fn (_, (name, thm)) =>
          if included name andalso within thm then
            SOME {name = name, theorem = thm}
          else NONE)
        (clasetLib.rules_of (clasetLib.the_claset ()))
    fun named_rewrites theorem =
      if within theorem then
        List.mapPartial
          (fn location =>
            let val name = location_name location in
              if included name then SOME {name = name, theorem = theorem}
              else NONE
            end)
          (DB.revlookup theorem)
      else []
    val rewrites =
      List.concat
        (map named_rewrites
          (List.concat
            (map simpLib.frag_rewrites
              (simpLib.ssfrags_of (clasimpLib.clasimp_ss ())))))
  in
    distinct_by_name (rules @ rewrites)
  end

fun ambient_controls entry =
  let
    val definitions = relevant_definitions (#goal entry)
    fun with_definitions theorems = definitions @ theorems
  in
    map
      (fn (name, route) =>
        (name, fn theorems => route (with_definitions theorems), ref NONE))
      routes
  end

fun ambient_recognitions entry =
  let
    val controls = ambient_controls entry
  in
    List.mapPartial
      (fn ({name, theorem} : benchLib.named_thm) =>
        case recognition_route_with controls (#goal entry) theorem of
            NONE => NONE
          | SOME route =>
              SOME
                {id = #id entry, theorem = name, route = route,
                 origin = Seeded})
      (ambient_candidates entry)
  end

fun recognitions goals =
  List.concat
    (map
      (fn (entry : benchLib.corpus_goal) =>
        supplied_recognitions entry @ ambient_recognitions entry)
      goals)

(* What a waiver rules on: one recognition, exactly as the sweep reports
   it -- theorem, route and origin -- or a search method closed with no
   search work. *)
datatype claim =
    Recognition of {theorem : string, route : string, origin : origin}
  | NoSearchWork

type waiver =
  {id : string, claim : claim, date : string, reason : string}

fun claim_detector (Recognition _) = "A1"
  | claim_detector NoSearchWork = "A3"

(* Some findings are not what the detector exists to catch, and the
   owner rules on each one:
   - a faithful translation of a fact the source method names closes
     its goal in one step, because the source proof is that one step;
   - an ambient fact Isabelle also declares closes the goal in one
     faithful step, as Isabelle's simpset does;
   - a search method is closed by simplification alone, as it is in
     Isabelle;
   - a search method is closed without search where Isabelle closes
     it with the same facts by simp and safe steps only, in any order
     and with no search (clarsimp, or simp then safe), the goal lemma
     deleted;
   - HOL4 is stronger here, by design: the goal is closed by a general
     seeded or ambient rule, or by a safe or simp step stronger than
     Isabelle's, the rule being an Isabelle declaration's HOL4
     statement or instance or strength the owner kept, and neither the
     rule nor either half of it stating the goal; Isabelle closes the
     goal with the source method or the source's own facts, the goal
     lemma deleted.  The layer proves at least what Isabelle proves,
     and more.
   A waiver names the goal and the finding precisely and says when and
   why.  It is consumed twice.  The sweep reports the finding it covers
   as waived, and a waiver whose goal was swept without that finding as
   stale.  [waiver_findings] re-establishes every waived finding on its
   own, which the selftest requires, so a waiver cannot outlive the
   finding it was granted for. *)
fun recognised theorem route origin =
  Recognition {theorem = theorem, route = route, origin = origin}

(* Reasons several waivers of one goal share. *)
val image_rules_reason =
  "ruling 5: Set.thy:886 @ f7e02b7e declares [image_eqI] [simp, " ^
  "intro], of which IMAGE_IN and IMAGE_EQ_I_AUTO are the HOL4 " ^
  "statement, and IN_IMAGE, [image_iff] (:907), and IN_IMAGE_AUTO, the " ^
  "same rewrite in the order of [image_def] (:883), are strength the " ^
  "owner kept; none states the goal.  List.thy:6363's [simp] closes " ^
  "the goal with it deleted, through [image_ident] (:931), and metis with " ^
  "[image_eqI] and the cited fact does too (checked in Isabelle2025-2, " ^
  ".agent-files/evidence/parity-2026-12-16/W5c2/isa/W5c2H1.thy, H2)"

val insert_iff_reason =
  "ruling 5: IN_INSERT is the HOL4 statement of [insert_iff], [simp] " ^
  "at Set.thy:769 @ f7e02b7e, and does not state the goal; the " ^
  "source's [force simp: pairwise_def] closes it with [insert_iff] " ^
  "deleted, and metis with [insert_iff] does too (checked in " ^
  "Isabelle2025-2, .agent-files/evidence/parity-2026-12-16/W5c2/isa/" ^
  "W5c2F1.thy, F2)"

val subset_rules_reason =
  "ruling 5: SUBSET_D_AUTO and SUBSET_CE_AUTO are the HOL4 statements " ^
  "of [subsetD] [elim, intro?] and [subsetCE] [elim] (Set.thy:493, " ^
  ":501 @ f7e02b7e) and do not state the goal; the source's [fastforce " ^
  "simp: pairwise_def] closes it, and metis with either rule closes " ^
  "the goal unfolded (checked in Isabelle2025-2, .agent-files/" ^
  "evidence/parity-2026-12-16/W5c2/isa/W5c2E1.thy, E2, E5)"

val waivers : waiver list =
  [{id = "option_L320_these_not_empty_eq",
    claim =
      recognised "parityTranslation$source_these_empty_eq"
        "SIMP_TAC bool_ss" Cited,
    date = "2026-12-17",
    reason =
      "the goal is the negation of [these_empty_eq] (Option.thy:317 " ^
      "@ f7e02b7e), and the source proof is [auto simp add: " ^
      "these_empty_eq] with that fact alone; the translation states " ^
      "it as Isabelle does"},
   {id = "list_L6690_distinct_if_distinct_map",
    claim =
      recognised "parityTranslation$source_distinct_map"
        "SIMP_TAC bool_ss" Cited,
    date = "2026-12-17",
    reason =
      "List.thy:6690 @ f7e02b7e is [using inj_on by (simp add: " ^
      "distinct_map)], and the cited [distinct_map] (List.thy:3826 " ^
      "@ f7e02b7e) is translated as Isabelle states it; the source " ^
      "proof is this one rewrite"},
   {id = "list_L6761_anon_L6761",
    claim =
      recognised "parityTranslation$source_strict_sorted_equal"
        "METIS_TAC" Cited,
    date = "2026-12-17",
    reason =
      "List.thy:6761 @ f7e02b7e is [by (simp add: Uniq_def " ^
      "strict_sorted_equal)], and the cited [strict_sorted_equal] " ^
      "(List.thy:6737 @ f7e02b7e) is translated as Isabelle states " ^
      "it; the source proof is this one step.  simp closes it by " ^
      "reading the order [le], the translation of the class " ^
      "parameter, off a conjunct of the goal's antecedent, where " ^
      "Isabelle's [<] is the class constant and needs no witness; " ^
      "Isabelle's solvers see whole premises only, so this step is " ^
      "stronger than Isabelle's"},
   {id = "map_L877_map_le_refl",
    claim =
      recognised "parityTranslation$source_map_le_def" "REWRITE_TAC"
        Cited,
    date = "2026-12-17",
    reason =
      "Map.thy:877 @ f7e02b7e is [by (simp add: map_le_def)], and " ^
      "the cited [map_le_def] (Map.thy:49 @ f7e02b7e) is translated " ^
      "as Isabelle states it; the source proof is this one unfolding"},
   {id = "set_L1844_the_elem_eq",
    claim = recognised "pred_set$EQUAL_SING" "SIMP_TAC bool_ss" Seeded,
    date = "2026-12-18",
    reason =
      "Set.thy:1844 @ f7e02b7e is [by (simp add: the_elem_def)]; " ^
      "once the cited definition unfolds, Isabelle's simpset closes " ^
      "it with [singleton_insert_inj_eq] [iff] (Set.thy:842 " ^
      "@ f7e02b7e), of which [EQUAL_SING] is the instance at the " ^
      "empty set"},
   {id = "set_L1844_the_elem_eq",
    claim =
      recognised "pred_setAutoSeed$EQUAL_SING_AUTO" "SIMP_TAC bool_ss"
        Seeded,
    date = "2026-12-18",
    reason =
      "the seed's copy of [EQUAL_SING], declared [iff] as Isabelle " ^
      "declares [singleton_insert_inj_eq] (Set.thy:842 @ f7e02b7e); " ^
      "the source proof is [simp add: the_elem_def] through that " ^
      "fact"},
   {id = "set_L1847_is_singleton_the_elem",
    claim =
      recognised "parityTranslation$source_the_elem_eq" "METIS_TAC"
        Declared,
    date = "2026-12-18",
    reason =
      "[the_elem_eq] is [simp] at Set.thy:1844 @ f7e02b7e, above the " ^
      "goal, and " ^
      "the source proof [auto simp: is_singleton_def] closes the goal " ^
      "through it once [is_singleton] unfolds; the translation states " ^
      "it as Isabelle does"},
   {id = "set_L994_image_add_0",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "Set.thy:994 @ f7e02b7e is [by auto]; Isabelle's [simp] alone " ^
      "closes it with [image_add_0] itself deleted (checked in " ^
      "Isabelle2025-2), " ^
      "so [auto] closes it in its simplification stage, as HOL4's " ^
      "does"},
   {id = "option_L320_these_not_empty_eq",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "Option.thy:320 @ f7e02b7e is [by (auto simp add: these_empty_eq)]; " ^
      "Isabelle's [simp add: these_empty_eq] alone closes it with " ^
      "[these_not_empty_eq] itself deleted (checked in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W2a-r2-review/isa/" ^
      "R2Review.thy), so [auto] closes it in its simplification " ^
      "stage, as HOL4's does"},
   {id = "set_L1973_disjnt_self_iff_empty",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "Set.thy:1973 @ f7e02b7e is [by (auto simp: disjnt_def)]; Isabelle's " ^
      "[simp add: disjnt_def] alone closes it with " ^
      "[disjnt_self_iff_empty] itself deleted (checked in " ^
      "Isabelle2025-2, .agent-files/evidence/parity-2026-12-16/" ^
      "W2a-r2-review/isa/R2Review.thy), so [auto] closes it in its " ^
      "simplification stage, as HOL4's does"},
   {id = "option_L208_the_map_option",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "Option.thy:208 @ f7e02b7e is [by (auto simp add: " ^
      "is_none_def)]; Isabelle's [clarsimp simp add: is_none_def], " ^
      "safe steps and simp without " ^
      "search, closes it with [the_map_option] itself deleted (checked " ^
      "in Isabelle2025-2, .agent-files/evidence/parity-2026-12-16/W2a/" ^
      "r3/isa/W2aR3.thy), as HOL4's safe steps and simp do.  HOL4 " ^
      "also declares [IS_NONE_EQ_NONE] [simp] (optionTheory), so " ^
      "[AUTO_TAC []] closes the goal uncited, where Isabelle's [auto] " ^
      "without [is_none_def] fails"},
   {id = "list_L6375_set_insort_insert",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "List.thy:6375 @ f7e02b7e is [by (auto simp add: " ^
      "insort_insert_key_def set_insort_key)]; Isabelle's [simp] with " ^
      "those facts, then " ^
      "[safe], closes it with no search and [set_insort_insert] " ^
      "itself deleted (checked in Isabelle2025-2, .agent-files/" ^
      "evidence/parity-2026-12-16/W2a/r4/isa/W2aR4.thy), as HOL4's " ^
      "simp and safe steps do; simp alone and [clarsimp] leave " ^
      "set xs = insert x (set xs) (W2a/r3/isa/W2aR3c.thy)"},
   {id = "list_L990_append_self_conv2",
    claim = NoSearchWork,
    date = "2026-12-19",
    reason =
      "List.thy:990 @ f7e02b7e is [using append_same_eq [of _ _ \"[]\"] " ^
      "by auto]; Isabelle's [simp] alone closes it with that fact and " ^
      "[append_self_conv2] itself deleted (checked in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W2b/isa/W2bAB.thy), so " ^
      "[auto] closes it in its simplification stage, as HOL4's does"},
   {id = "map_L801_graph_restrictD_1",
    claim = NoSearchWork,
    date = "2026-12-19",
    reason =
      "Map.thy:801 @ f7e02b7e is [using assms unfolding graph_def by " ^
      "(auto simp: restrict_map_def split: if_splits)]; Isabelle's " ^
      "[simp] with those facts alone closes it (checked in " ^
      "Isabelle2025-2, .agent-files/evidence/parity-2026-12-16/W2b/isa/" ^
      "W2bAB.thy), so [auto] closes it in its simplification stage, as " ^
      "HOL4's does"},
   {id = "map_L801_graph_restrictD_2",
    claim = NoSearchWork,
    date = "2026-12-19",
    reason =
      "Map.thy:801 @ f7e02b7e is [using assms unfolding graph_def by " ^
      "(auto simp: restrict_map_def split: if_splits)]; Isabelle's " ^
      "[simp] with those facts alone closes it (checked in " ^
      "Isabelle2025-2, .agent-files/evidence/parity-2026-12-16/W2b/isa/" ^
      "W2bAB.thy), so [auto] closes it in its simplification stage, as " ^
      "HOL4's does"},
   {id = "list_L412_sorted_simps_1",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "List.thy:412 @ f7e02b7e is [by auto]; Isabelle's [simp] alone " ^
      "closes it with [sorted_simps] itself deleted (checked in " ^
      "Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W2a/r3/isa/W2aR3c.thy), " ^
      "so [auto] closes it in its simplification stage, as HOL4's " ^
      "does"},
   {id = "list_L412_sorted_simps_2",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "List.thy:412 @ f7e02b7e is [by auto]; Isabelle's [simp] alone " ^
      "closes it with [sorted_simps] itself deleted (checked in " ^
      "Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W2a/r3/isa/W2aR3c.thy), " ^
      "so [auto] closes it in its simplification stage, as HOL4's " ^
      "does"},
   {id = "list_L415_strict_sorted_simps_1",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "List.thy:415 @ f7e02b7e is [by auto]; Isabelle's [simp] alone " ^
      "closes it with [strict_sorted_simps] itself deleted (checked " ^
      "in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W2a/r3/isa/W2aR3c.thy), " ^
      "so [auto] closes it in its simplification stage, as HOL4's " ^
      "does"},
   {id = "list_L415_strict_sorted_simps_2",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "List.thy:415 @ f7e02b7e is [by auto]; Isabelle's [simp] alone " ^
      "closes it with [strict_sorted_simps] itself deleted (checked " ^
      "in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W2a/r3/isa/W2aR3c.thy), " ^
      "so [auto] closes it in its simplification stage, as HOL4's " ^
      "does"},
   {id = "list_L441_strict_sorted_imp_sorted",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "List.thy:441 @ f7e02b7e is [by (auto simp: strict_sorted_iff)]; " ^
      "Isabelle's [simp add: strict_sorted_iff] alone closes it " ^
      "with [strict_sorted_imp_sorted] itself deleted (checked in " ^
      "Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W2a/r3/isa/W2aR3c.thy), " ^
      "so [auto] closes it in its simplification stage, as HOL4's " ^
      "does"},
   {id = "list_L6057_sorted_nth_mono",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "List.thy:6057 @ f7e02b7e is [by (auto simp: " ^
      "sorted_iff_nth_mono)]; " ^
      "Isabelle's [simp add: sorted_iff_nth_mono] alone closes it " ^
      "with [sorted_nth_mono] itself deleted (checked in " ^
      "Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W2a/r3/isa/W2aR3c.thy), " ^
      "so [auto] closes it in its simplification stage, as HOL4's " ^
      "does"},
   {id = "list_L6146_sorted_dropWhile",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "List.thy:6146 @ f7e02b7e is [by (auto dest: sorted_wrt_drop " ^
      "simp add: dropWhile_eq_drop)]; Isabelle's [simp add: " ^
      "dropWhile_eq_drop] alone closes it with [sorted_dropWhile] " ^
      "itself deleted (checked in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W2a/r3/isa/W2aR3c.thy), " ^
      "so [auto] closes it in its simplification stage, as HOL4's " ^
      "does"},
   {id = "string_L178_card_UNIV_char",
    claim = NoSearchWork,
    date = "2026-12-18",
    reason =
      "String.thy:178 @ f7e02b7e is [by (auto simp add: UNIV_char_of_nat " ^
      "card_image)]; Isabelle's [simp add: UNIV_char_of_nat " ^
      "card_image] alone closes it with [card_UNIV_char] itself " ^
      "deleted (checked in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W2a/r3/isa/W2aR3c.thy), " ^
      "so [auto] closes it in its simplification stage, as HOL4's " ^
      "does"},
   {id = "list_L441_strict_sorted_imp_sorted",
    claim =
      recognised "parityTranslation$source_strict_sorted_iff"
        "SIMP_TAC bool_ss" Cited,
    date = "2026-12-18",
    reason =
      "List.thy:441 @ f7e02b7e is [by (auto simp: " ^
      "strict_sorted_iff)], and the cited [strict_sorted_iff] " ^
      "(List.thy:438 @ f7e02b7e) is translated as Isabelle states " ^
      "it; the source proof is this one step"},
   {id = "list_L6057_sorted_nth_mono",
    claim =
      recognised "parityTranslation$source_sorted_iff_nth_mono"
        "SIMP_TAC bool_ss" Cited,
    date = "2026-12-18",
    reason =
      "List.thy:6057 @ f7e02b7e is [by (auto simp: " ^
      "sorted_iff_nth_mono)], and the cited [sorted_iff_nth_mono] " ^
      "(List.thy:6053 @ f7e02b7e) is translated as Isabelle states " ^
      "it; the source proof is this one step"},
   {id = "list_L6359_insort_insert_key_triv",
    claim =
      recognised "parityTranslation$source_insort_insert_key_def"
        "SIMP_TAC bool_ss" Cited,
    date = "2026-12-18",
    reason =
      "List.thy:6359 @ f7e02b7e is [by (simp add: " ^
      "insort_insert_key_def)], " ^
      "the cited definition translated as Isabelle states it; the " ^
      "source proof is this one rewrite"},
   {id = "list_L6367_insort_insert_insort_key",
    claim =
      recognised "parityTranslation$source_insort_insert_key_def"
        "SIMP_TAC bool_ss" Cited,
    date = "2026-12-18",
    reason =
      "List.thy:6367 @ f7e02b7e is [by (simp add: " ^
      "insort_insert_key_def)], " ^
      "the cited definition translated as Isabelle states it; the " ^
      "source proof is this one rewrite"},
   {id = "set_L2012_pairwise_disjnt_iff",
    claim =
      recognised "pred_set$IN_DISJOINT"
        "METIS_TAC" Cited,
    date = "2026-12-18",
    reason =
      "Set.thy:2012 @ f7e02b7e is [by (auto simp: Uniq_def disjnt_iff " ^
      "pairwise_def)], and the cited [disjnt_iff] resolves to " ^
      "HOL4's [IN_DISJOINT], the same statement with the " ^
      "quantifier taken through the negation; the source proof is " ^
      "this one step"},
   {id = "set_L772_insertI1",
    claim =
      recognised "pred_set$IN_INSERT"
        "REWRITE_TAC" Seeded,
    date = "2026-12-18",
    reason =
      "Set.thy:772 @ f7e02b7e is [by simp] through [insert_iff] " ^
      "[simp] (Set.thy:769 @ f7e02b7e), whose HOL4 statement this is; " ^
      "Isabelle's " ^
      "simpset closes the goal in the same one step"},
   {id = "set_L772_insertI1",
    claim =
      recognised "pred_setAutoSeed$IN_INSERT_AUTO"
        "REWRITE_TAC" Seeded,
    date = "2026-12-18",
    reason =
      "the seed's copy of [IN_INSERT], declared [iff] as Isabelle " ^
      "declares [insert_iff] [simp] (Set.thy:769 @ f7e02b7e); the " ^
      "source " ^
      "proof [by simp] closes the goal through that fact in one " ^
      "step"},
   {id = "set_L772_insertI1",
    claim =
      recognised "pred_setAutoSeed$IN_INSERT_AUTO.__clasimp_iff_intro"
        "SIMP_TAC bool_ss" Seeded,
    date = "2026-12-18",
    reason =
      "the introduction rule the seed's [iff] declaration of " ^
      "[IN_INSERT] derives, the HOL4 statement of [insert_iff] " ^
      "[simp] (Set.thy:769 @ f7e02b7e); the source proof [by simp] " ^
      "closes " ^
      "the goal through that fact in one step"},
   {id = "presburger_L28",
    claim =
      recognised "arithmeticAutoSeed$ZERO_LESS_EQ_AUTO.__clasimp_iff_intro"
        "SIMP_TAC bool_ss" Seeded,
    date = "2026-12-19",
    reason =
      "the introduction rule of the seed's [iff] copy of " ^
      "[ZERO_LESS_EQ], which is at nat " ^
      "[zero_le] [simp] (Groups.thy:1373 @ f7e02b7e); " ^
      "PresburgerEx.thy:28 @ f7e02b7e is closed in Isabelle2025-2 " ^
      "by [simp only: zero_le simp_thms] (" ^
      ".agent-files/evidence/parity-2026-12-16/" ^
      "W2b/isa/presb/W2bPresb.thy)"},
   {id = "presburger_L28",
    claim =
      recognised "arithmeticAutoSeed$ZERO_LESS_EQ_AUTO" "SIMP_TAC bool_ss"
        Seeded,
    date = "2026-12-19",
    reason =
      "the seed's [iff] copy of [ZERO_LESS_EQ], which is at nat " ^
      "[zero_le] [simp] (Groups.thy:1373 @ f7e02b7e); " ^
      "PresburgerEx.thy:28 @ f7e02b7e is closed in Isabelle2025-2 " ^
      "by [simp only: zero_le simp_thms] (" ^
      ".agent-files/evidence/parity-2026-12-16/" ^
      "W2b/isa/presb/W2bPresb.thy)"},
   {id = "presburger_L28",
    claim = recognised "number$ZERO_LE_ALL" "SIMP_TAC bool_ss" Seeded,
    date = "2026-12-19",
    reason =
      "[0 <= n], which is at nat " ^
      "[zero_le] [simp] (Groups.thy:1373 @ f7e02b7e); " ^
      "PresburgerEx.thy:28 @ f7e02b7e is closed in Isabelle2025-2 " ^
      "by [simp only: zero_le simp_thms] (" ^
      ".agent-files/evidence/parity-2026-12-16/" ^
      "W2b/isa/presb/W2bPresb.thy)"},
   {id = "presburger_L28",
    claim = recognised "arithmetic$LE_0" "SIMP_TAC bool_ss" Seeded,
    date = "2026-12-19",
    reason =
      "[0 <= n], which is at nat " ^
      "[zero_le] [simp] (Groups.thy:1373 @ f7e02b7e); " ^
      "PresburgerEx.thy:28 @ f7e02b7e is closed in Isabelle2025-2 " ^
      "by [simp only: zero_le simp_thms] (" ^
      ".agent-files/evidence/parity-2026-12-16/" ^
      "W2b/isa/presb/W2bPresb.thy)"},
   {id = "presburger_L28",
    claim = recognised "arithmetic$ZERO_LESS_EQ" "SIMP_TAC bool_ss" Seeded,
    date = "2026-12-19",
    reason =
      "[0 <= n], which is at nat " ^
      "[zero_le] [simp] (Groups.thy:1373 @ f7e02b7e); " ^
      "PresburgerEx.thy:28 @ f7e02b7e is closed in Isabelle2025-2 " ^
      "by [simp only: zero_le simp_thms] (" ^
      ".agent-files/evidence/parity-2026-12-16/" ^
      "W2b/isa/presb/W2bPresb.thy)"},
   {id = "presburger_L54",
    claim = recognised "bool$IMP_F" "MATCH_MP_TAC then SAFE_TAC" Seeded,
    date = "2026-12-19",
    reason =
      "[IMP_F] is the HOL4 statement of [notI], which Isabelle " ^
      "declares (HOL.thy:870 @ f7e02b7e); Isabelle's simpset alone " ^
      "closes PresburgerEx.thy:54 @ f7e02b7e in one step (checked " ^
      "in Isabelle2025-2 by [simp], " ^
      ".agent-files/evidence/parity-2026-12-16/" ^
      "W2b-review/probes/isa-waivers/W2bRevWaivers.thy), as HOL4's " ^
      "does through [IMP_F]"},
   {id = "set_L105_set_eq_iff",
    claim = recognised "pred_set$EXTENSION[intro]" "METIS_TAC" Cited,
    date = "2026-12-19",
    reason =
      "Set.thy:105 @ f7e02b7e is [by (auto intro: set_eqI)], and " ^
      "the cited [set_eqI] (Set.thy:96 @ f7e02b7e) is translated as " ^
      "Isabelle states it; the source proof is this one step " ^
      "(checked in Isabelle2025-2 by [metis set_eqI], " ^
      ".agent-files/evidence/parity-2026-12-16/" ^
      "W2b/isa/presb/W2bPresb.thy)"},
   {id = "list_L3908_nth_eq_iff_index_eq",
    claim =
      recognised "parityTranslation$source_distinct_conv_nth" "METIS_TAC"
        Cited,
    date = "2026-12-19",
    reason =
      "List.thy:3908 @ f7e02b7e is [by (auto simp: " ^
      "distinct_conv_nth)], and the cited [distinct_conv_nth] " ^
      "(List.thy:3898 @ f7e02b7e) is translated as Isabelle states " ^
      "it; the source proof is this one step (checked in " ^
      "Isabelle2025-2 by [metis distinct_conv_nth], " ^
      ".agent-files/evidence/parity-2026-12-16/" ^
      "W2b/isa/presb/W2bPresb.thy)"},
   {id = "map_L193_Some_eq_map_of_iff",
    claim =
      recognised
        "finite_mapAutoSeed$ALOOKUP_EQ_SOME_DISTINCT_AUTO[symmetric]"
        "METIS_TAC" Cited,
    date = "2026-12-19",
    reason =
      "Map.thy:193 @ f7e02b7e is [by (auto simp del: " ^
      "map_of_eq_Some_iff simp: map_of_eq_Some_iff [symmetric])], " ^
      "and the seed is the HOL4 statement of the cited " ^
      "[map_of_eq_Some_iff] (Map.thy:185 @ f7e02b7e); the source " ^
      "proof is this one step (checked in Isabelle2025-2 by [metis " ^
      "map_of_eq_Some_iff], " ^
      ".agent-files/evidence/parity-2026-12-16/" ^
      "W2b/isa/presb/W2bPresb.thy)"},
   {id = "list_L1193_inj_on_map_eq_map",
    claim =
      recognised "parityTranslation$source_map_inj_on" "METIS_TAC"
        Cited,
    date = "2026-12-20",
    reason =
      "List.thy:1193 @ f7e02b7e is [by (blast dest: map_inj_on)], " ^
      "and the cited [map_inj_on] (List.thy:1183 @ f7e02b7e) is " ^
      "translated as Isabelle states it; the source proof is this " ^
      "one step (checked in Isabelle2025-2 by [metis map_inj_on], " ^
      ".agent-files/evidence/parity-2026-12-16/W5a/isa/W5aIsa.thy)"},
   {id = "list_L2015_nth_list_update_eq",
    claim = recognised "list$EL_LUPDATE" "SIMP_TAC bool_ss" Cited,
    date = "2026-12-20",
    reason =
      "List.thy:2015 @ f7e02b7e is [by (simp add: nth_list_update)], " ^
      "and the cited [nth_list_update] (List.thy:2011 @ f7e02b7e) " ^
      "is HOL4's EL_LUPDATE; the source proof is this one rewrite " ^
      "(checked in Isabelle2025-2 by [simp add: nth_list_update del: " ^
      "nth_list_update_eq], .agent-files/evidence/parity-2026-12-16/" ^
      "W5a/isa2/W5aIsa6.thy)"},
   {id = "list_L2015_nth_list_update_eq",
    claim =
      recognised "listAutoSeed$EL_LUPDATE_AUTO" "SIMP_TAC bool_ss"
        Seeded,
    date = "2026-12-21",
    reason =
      "a faithful translation of the fact the source method names: " ^
      "the seed states EL_LUPDATE, HOL4's [nth_list_update] " ^
      "(List.thy:2011 @ f7e02b7e), which List.thy:2015 @ f7e02b7e " ^
      "names in [by (simp add: nth_list_update)], and the source " ^
      "proof is this one rewrite (checked in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W5a/isa2/W5aIsa6.thy); " ^
      "Isabelle declares [nth_list_update] to no simpset, so it is " ^
      "the citation and not an ambient declaration that waives it"},
   {id = "list_L2015_nth_list_update_eq",
    claim = recognised "list$EL_LUPDATE" "SIMP_TAC bool_ss" Seeded,
    date = "2026-12-21",
    reason =
      "a faithful translation of the fact the source method names: " ^
      "EL_LUPDATE as the seed declares it is HOL4's " ^
      "[nth_list_update] (List.thy:2011 @ f7e02b7e), which " ^
      "List.thy:2015 @ f7e02b7e names in [by (simp add: " ^
      "nth_list_update)], and the source proof is this one rewrite " ^
      "(checked in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W5a/isa2/W5aIsa6.thy); " ^
      "Isabelle declares [nth_list_update] to no simpset, so it is " ^
      "the citation and not an ambient declaration that waives it"},
   {id = "product_type_L976_pair_in_swap_image",
    claim = NoSearchWork,
    date = "2026-12-21",
    reason =
      "Product_Type.thy:976 @ f7e02b7e is [by (auto intro!: " ^
      "image_eqI)], and Isabelle closes it with the method's own " ^
      "fact by safe and simp steps alone, with no search: " ^
      "[safe intro!: image_eqI] then [simp_all], the goal lemma " ^
      "deleted (checked in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/main-r1-review/isa/" ^
      "MR1L976b.thy; [simp] alone and [clarsimp] fail there), as " ^
      "HOL4's [auto] closes it without search"},
   {id = "list_L6363_insort_insert_triv",
    claim = recognised "pred_setAutoSeed$IMAGE_EQ_I_AUTO" "METIS_TAC" Seeded,
    date = "2026-12-21",
    reason = image_rules_reason},
   {id = "list_L6363_insort_insert_triv",
    claim = recognised "pred_setAutoSeed$IN_IMAGE_AUTO" "METIS_TAC" Seeded,
    date = "2026-12-21",
    reason = image_rules_reason},
   {id = "list_L6363_insort_insert_triv",
    claim = recognised "pred_set$IMAGE_IN" "SIMP_TAC bool_ss" Seeded,
    date = "2026-12-21",
    reason = image_rules_reason},
   {id = "list_L6363_insort_insert_triv",
    claim = recognised "pred_set$IN_IMAGE" "METIS_TAC" Seeded,
    date = "2026-12-21",
    reason = image_rules_reason},
   {id = "map_L565_dom_eq_empty_conv",
    claim = recognised "pred_set$EMPTY_applied" "METIS_TAC" Seeded,
    date = "2026-12-21",
    reason =
      "ruling 5: EMPTY_applied is the HOL4 statement of [empty_iff], " ^
      "[simp] at Set.thy:566 @ f7e02b7e, and does not state the goal; " ^
      "the source's [auto simp: dom_def] closes it with [empty_iff] and " ^
      "the goal lemma deleted (checked in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W5c2/isa/W5c2G3.thy)"},
   {id = "set_L1952_pairwise_insert",
    claim = recognised "pred_setAutoSeed$IN_INSERT_AUTO" "METIS_TAC" Seeded,
    date = "2026-12-21",
    reason = insert_iff_reason},
   {id = "set_L1952_pairwise_insert",
    claim = recognised "pred_set$IN_INSERT" "METIS_TAC" Seeded,
    date = "2026-12-21",
    reason = insert_iff_reason},
   {id = "set_L1959_pairwise_mono",
    claim = recognised "pred_setAutoSeed$SUBSET_D_AUTO" "METIS_TAC" Seeded,
    date = "2026-12-21",
    reason = subset_rules_reason},
   {id = "set_L1959_pairwise_mono",
    claim = recognised "pred_setAutoSeed$SUBSET_CE_AUTO" "METIS_TAC" Seeded,
    date = "2026-12-21",
    reason = subset_rules_reason},
   {id = "option_L361_equal_None_code_unfold_2",
    claim = NoSearchWork,
    date = "2026-12-21",
    reason =
      "ruling 5: Option.thy:361 @ f7e02b7e is [by (auto simp add: equal " ^
      "Option.is_none_def)], which needs the unsafe [intro] [ext] " ^
      "(HOL.thy:898 in Isabelle2025-2): with [ext] withdrawn it leaves " ^
      "[(=) None = is_none]; rule ext, then simp, then safe, closes it " ^
      "(.agent-files/evidence/parity-2026-12-16/W5c2/isa/W5c2I1.thy, I3).  " ^
      "HOL4's claset takes extensionality as a safe step, which is " ^
      "invertible, so the search has nothing left to do"},
   {id = "list_L6847_sorted_list_of_set_nonempty",
    claim = NoSearchWork,
    date = "2026-12-21",
    reason =
      "ruling 5: List.thy:6847 @ f7e02b7e is [auto] with [less_le], the " ^
      "flipped [sorted_key_list_of_set_unique] and [intro: Min_in]; " ^
      "Isabelle's simp with those facts, then safe with [Min_in] safe, " ^
      "closes it with no search and the goal lemma deleted, while simp, " ^
      "clarsimp, and simp then safe with [Min_in] unsafe leave " ^
      "[insert (Min A) A = A] or [Min A : A] (checked in Isabelle2025-2, " ^
      ".agent-files/evidence/parity-2026-12-16/W5c2/isa/W5c2J1.thy to " ^
      "J4).  HOL4's simp meets that set before it is absorbed, as " ^
      "[Min A INSERT (A DELETE Min A)], and pred_set's [simp] " ^
      "INSERT_DELETE, its side condition [Min A IN A] discharged by the " ^
      "[simp] [Min_in], rewrites it to [A]"}]

fun claim_detail (Recognition {theorem, route, origin}) =
      (case origin of
           Cited => ""
         | Declared => "declared "
         | Seeded => "seeded ") ^
      theorem ^ " closes the goal via " ^ route
  | claim_detail NoSearchWork = "solved with no search work"

fun recognition_claim ({theorem, route, origin, ...} : recognition) =
  recognised theorem route origin

(* [observed] pairs each finding's goal with the claim it makes and the
   detail the report prints. *)
fun judged waivers swept observed =
  let
    fun judge (id, claim, detail) =
      case List.find
             (fn ({id = waived, claim = ruled, ...} : waiver) =>
               waived = id andalso ruled = claim)
             waivers of
          NONE => {id = id, detector = claim_detector claim, detail = detail}
        | SOME ({date, reason, ...} : waiver) =>
            {id = id, detector = claim_detector claim ^ " waived",
             detail = detail ^ "; waived " ^ date ^ ": " ^ reason}
    fun stale ({id, claim, date, ...} : waiver) =
      if List.exists (equal id) swept andalso
         not (List.exists
                (fn (found, observed_claim, _) =>
                  found = id andalso observed_claim = claim)
                observed)
      then
        SOME {id = id, detector = claim_detector claim ^ " stale waiver",
              detail = "no longer found: " ^ claim_detail claim ^
                       "; the waiver of " ^ date ^ " is stale"}
      else NONE
  in
    map judge observed @ List.mapPartial stale waivers
  end

fun waivers_for detector =
  List.filter (fn ({claim, ...} : waiver) =>
                claim_detector claim = detector)
    waivers

fun recognition_findings goals =
  judged (waivers_for "A1") (map #id goals)
    (map
      (fn item as {id, ...} : recognition =>
        (id, recognition_claim item,
         claim_detail (recognition_claim item)))
      (recognitions goals))

(* ------------------------------------------------------------------ *)
(* A2 -- provenance                                                    *)
(* ------------------------------------------------------------------ *)

val translation_prefix = "parityTranslation$source_"

(* The mined lemma name renders an Isabelle name plus at most one of
   these role markers.  The list is closed: a name that needs a new
   marker is a finding, not a reason to extend it. *)
val documented_suffixes =
  ["D1", "D2", "D", "E", "I", "_iff", "_iffD1", "_iffD2", "_eq",
   "_def", "_conv", "1", "2"]

fun identifier_char character =
  Char.isAlphaNum character orelse character = #"_" orelse
  character = #"." orelse character = #"'"

fun method_names method =
  List.filter (fn name => name <> "")
    (String.tokens (not o identifier_char) method)

fun name_matches candidate name =
  candidate = name orelse
  String.isSuffix ("." ^ candidate) name orelse
  String.isSuffix ("." ^ name) candidate

fun method_names_argument method =
  let
    val names = method_names method
    fun cited value = List.exists (name_matches value) names
    fun omitted_suffix candidate suffix =
      size candidate > size suffix andalso
      String.isSuffix suffix candidate andalso
      cited (String.substring (candidate, 0, size candidate - size suffix))
  in
    fn candidate =>
      cited candidate orelse
      List.exists (omitted_suffix candidate) documented_suffixes
  end

fun translation_base name =
  if String.isPrefix translation_prefix name then
    SOME (String.extract (name, size translation_prefix, NONE))
  else NONE

fun translation_name ({name, ...} : benchLib.named_thm) =
  translation_base name

fun defines_goal_constant goal_names ({theorem, ...} : benchLib.named_thm) =
  registered_definition theorem andalso
  let val constants = Portable.HOLSusp.force goal_names
  in
    List.exists
      (fn constant =>
        List.exists (equal constant) constants)
      (map (#1 o dest_const)
        (find_terms is_const (Thm.concl theorem)))
  end

val distinct = listUtil.distinct_by String.compare I

fun provenance_violations (entry : benchLib.corpus_goal) =
  let
    val method = Portable.HOLSusp.delay
      (fn () => method_names_argument (#source_method entry))
    val goal_names =
      Portable.HOLSusp.delay (fn () => goal_constants (#goal entry))
    fun violation (named as {name, ...} : benchLib.named_thm) =
      case translation_name named of
          NONE => NONE
        | SOME base =>
            if Portable.HOLSusp.force method base orelse
               defines_goal_constant goal_names named
            then NONE
            else SOME name
  in
    distinct (List.mapPartial violation (supplied_theorems entry))
  end

fun provenance_findings goals =
  List.mapPartial
    (fn (entry : benchLib.corpus_goal) =>
      case provenance_violations entry of
          [] => NONE
        | names =>
            SOME
              {id = #id entry, detector = "A2",
               detail =
                 "[" ^ String.concatWith ", " names ^ "] not named by " ^
                 #source_method entry})
    goals

(* ------------------------------------------------------------------ *)
(* A3 -- search-work invariant                                         *)
(* ------------------------------------------------------------------ *)

val search_methods =
  ["blast", "auto", "force", "fastforce", "safe", "clarsimp", "metis"]

(* The method proper is what follows "by"; anything before it is the
   [using] fact list.  A string without "by" is not an Isabelle method
   invocation and has no head. *)
fun method_head method =
  let
    fun after_by [] = NONE
      | after_by ("by" :: name :: _) = SOME name
      | after_by (_ :: rest) = after_by rest
  in
    case method_names method of
        [] => ""
      | names => (case after_by names of SOME name => name | NONE => "")
  end

fun is_search_method method =
  List.exists (equal (method_head method)) search_methods

val work_floor = 1

fun measured_run budget (entry : benchLib.corpus_goal) =
  searchWork.measure
    (fn () => benchLib.run_goal budget (#recipe entry) entry)

fun search_free budget (entry : benchLib.corpus_goal) =
  if not (is_search_method (#source_method entry)) then NONE
  else
    let val (outcome, work) = measured_run budget entry
    in
      if benchLib.outcome_solved outcome andalso
         searchWork.total work < work_floor
      then SOME work
      else NONE
    end

fun search_work_findings budget goals =
  judged (waivers_for "A3") (map #id goals)
    (List.mapPartial
      (fn (entry : benchLib.corpus_goal) =>
        Option.map
          (fn work =>
            (#id entry, NoSearchWork,
             #source_method entry ^ " solved with no search work (" ^
             searchWork.render work ^ "), " ^
             Int.toString (length (supplied_theorems entry)) ^
             " supplied theorem(s)"))
          (search_free budget entry))
      goals)

(* ------------------------------------------------------------------ *)
(* Waivers, re-established one at a time                              *)
(* ------------------------------------------------------------------ *)

(* Only the waived finding is recomputed: the waived theorem's routes
   against the goal, or the goal's one measured run.  A cited or
   declared theorem must be a recipe argument of that origin, and a
   seeded one an ambient candidate. *)
fun waiver_holds (entry : benchLib.corpus_goal) claim =
  case claim of
      NoSearchWork =>
        Option.isSome (search_free benchLib.default_budget entry)
    | Recognition {theorem, route, origin} =>
        let
          fun named ({name, ...} : benchLib.named_thm) = name = theorem
          val cited = List.exists (equal theorem) (benchDerive.cited entry)
          val (candidates, controls) =
            case origin of
                Seeded => (ambient_candidates entry, ambient_controls entry)
              | Cited =>
                  (if cited then supplied_theorems entry else [],
                   controls_for ())
              | Declared =>
                  (if cited then [] else supplied_theorems entry,
                   controls_for ())
        in
          case List.find named candidates of
              NONE => false
            | SOME {theorem = candidate, ...} =>
                recognition_route_with controls (#goal entry) candidate =
                SOME route
        end

fun waiver_findings goals =
  List.mapPartial
    (fn ({id, claim, date, ...} : waiver) =>
      let
        fun finding detail =
          SOME {id = id, detector = claim_detector claim ^ " stale waiver",
                detail = detail ^ "; the waiver of " ^ date ^ " is stale"}
      in
        case List.find
               (fn ({id = goal, ...} : benchLib.corpus_goal) => goal = id)
               goals of
            NONE => finding "no corpus goal has this id"
          | SOME entry =>
              if waiver_holds entry claim then NONE
              else finding ("no longer found: " ^ claim_detail claim)
      end)
    waivers

(* ------------------------------------------------------------------ *)
(* A4 -- single-use translation lemmas                                 *)
(* ------------------------------------------------------------------ *)

fun translation_uses goals =
  let
    val pairs =
      List.concat
        (map
          (fn (entry : benchLib.corpus_goal) =>
            List.mapPartial
              (fn named =>
                case translation_name named of
                    NONE => NONE
                  | SOME _ => SOME (#name named, #id entry))
              (supplied_theorems entry))
          goals)
    (* Report names in reverse last-use order and IDs in first-use order. *)
    fun add_use ((name, id), (names, uses)) =
      case Symtab.lookup uses name of
          NONE => (name :: names, Symtab.update (name, [id]) uses)
        | SOME ids => (names, Symtab.update (name, id :: ids) uses)
    val (names, uses) = List.foldr add_use ([], Symtab.empty) pairs
  in
    List.foldl
      (fn (name, groups) =>
        (name, distinct (valOf (Symtab.lookup uses name))) :: groups)
      [] names
  end

fun single_use_findings goals =
  let
    val uses = translation_uses goals
    val by_id =
      List.foldr
        (fn (entry : benchLib.corpus_goal, entries) =>
          Symtab.update (#id entry, entry) entries)
        Symtab.empty goals
    fun entry_of id = Symtab.lookup by_id id
  in
    List.mapPartial
      (fn (name, ids) =>
        case ids of
            [id] =>
              (case (translation_base name, entry_of id) of
                   (SOME base, SOME entry) =>
                     if method_names_argument (#source_method entry) base
                     then NONE
                     else
                       SOME
                         {id = id, detector = "A4",
                          detail =
                            name ^ " is used by this goal alone and is " ^
                            "not named by " ^ #source_method entry}
                 | _ => NONE)
          | _ => NONE)
      uses
  end

(* ------------------------------------------------------------------ *)
(* A5 -- alias audit                                                   *)
(* ------------------------------------------------------------------ *)

(* Isabelle attribute forms a display name may legitimately carry.  The
   list is closed: a bracket that is not one of these is a fabricated
   marker, not a rendering of anything in the source. *)
val documented_attributes =
  ["[symmetric]", "[of ", "[where ", "[OF ", "[THEN "]

fun split_attribute name =
  case CharVector.findi (fn (_, character) => character = #"[") name of
      NONE => (name, NONE)
    | SOME (index, _) =>
        (String.substring (name, 0, index),
         SOME (String.extract (name, index, NONE)))

fun documented_attribute attribute =
  List.exists
    (fn form =>
      attribute = form orelse String.isPrefix form attribute)
    documented_attributes

fun goal_shaped name = String.isSubstring "_for_" name

fun resolved name =
  case String.fields (equal #"$") name of
      [theory, theorem] =>
        (SOME (DB.fetch theory theorem)
         handle Portable.Interrupt => raise Portable.Interrupt
              | _ => NONE)
    | _ => NONE

fun same_theorem left right =
  Term.aconv (Thm.concl left) (Thm.concl right) andalso
  HOLset.equal (Thm.hypset left, Thm.hypset right)

fun alias_verdict (display, build) =
  let
    val (base, attribute) = split_attribute display
  in
    if goal_shaped display then SOME "goal-specific alias"
    else
      case attribute of
          SOME text =>
            if documented_attribute text then NONE
            else SOME ("fabricated attribute marker " ^ text)
        | NONE =>
            case resolved base of
                NONE =>
                  SOME "fabricated name that resolves to no theorem"
              | SOME theorem =>
                  if same_theorem theorem (#theorem (build ())) then NONE
                  else
                    SOME
                      ("name resolves to a different theorem than the " ^
                       "one it is mapped to")
  end

fun alias_findings () =
  List.mapPartial
    (fn (special as (display, _)) =>
      case alias_verdict special of
          NONE => NONE
        | SOME detail =>
            SOME {id = display, detector = "A5", detail = detail})
    benchExplicit.special

(* ------------------------------------------------------------------ *)
(* A6 -- goal-term hash pin                                            *)
(* ------------------------------------------------------------------ *)

fun bound_index variable bound =
  let
    fun search _ [] = NONE
      | search index (item :: rest) =
          if Term.aconv item variable then SOME index
          else search (index + 1) rest
  in
    search 0 bound
  end

(* Emit the serialization in order so each consumer sees the same
   bytes without copying the serialized children of each application. *)
fun emit_signature emit goal =
  let
    fun emit_type ty =
      if Type.is_vartype ty then emit ("'" ^ Type.dest_vartype ty)
      else
        let val {Tyop, Thy, Args} = Type.dest_thy_type ty
        in
          emit (Thy ^ "$" ^ Tyop ^ "(");
          (case Args of
               [] => ()
             | first :: rest =>
                 (emit_type first;
                  List.app (fn arg => (emit ","; emit_type arg)) rest));
          emit ")"
        end

    fun emit_term bound term =
      case Term.dest_term term of
          Term.VAR (name, ty) =>
            (case bound_index term bound of
                 SOME index => emit ("b" ^ Int.toString index)
               | NONE => (emit ("v" ^ name ^ ":"); emit_type ty))
        | Term.CONST {Name, Thy, Ty} =>
            (emit ("c" ^ Thy ^ "$" ^ Name ^ ":"); emit_type Ty)
        | Term.COMB (rator, rand) =>
            (emit "("; emit_term bound rator; emit " ";
             emit_term bound rand; emit ")")
        | Term.LAMB (variable, body) =>
            (emit "\\"; emit_type (Term.type_of variable); emit ".";
             emit_term (variable :: bound) body)
  in
    emit_term [] goal
  end

fun goal_signature term =
  let
    val chunks = ref []
    val _ = emit_signature (fn chunk => chunks := chunk :: !chunks) term
  in
    String.concat (List.rev (!chunks))
  end

(* FNV-1a over the concatenated signatures, rendered as hexadecimal. *)
val fnv_offset : Word.word = 0wx811C9DC5
val fnv_prime : Word.word = 0wx01000193
val fnv_mask : Word.word = 0wxFFFFFFFF

fun fnv_step (character, hash) =
  Word.andb
    (Word.* (Word.xorb (hash, Word.fromInt (Char.ord character)), fnv_prime),
     fnv_mask)

fun family_hash goals =
  let
    val hash = ref fnv_offset
    fun emit chunk = hash := CharVector.foldl fnv_step (!hash) chunk
    fun emit_goal ({id, goal, ...} : benchLib.corpus_goal) =
      (emit id; emit "="; emit_signature emit goal)
    val _ =
      case goals of
          [] => ()
        | first :: rest =>
            (emit_goal first;
             List.app (fn entry => (emit "\n"; emit_goal entry)) rest)
  in
    Word.fmt StringCvt.HEX (!hash)
  end

end
