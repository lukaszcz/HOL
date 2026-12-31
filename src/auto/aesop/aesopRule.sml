structure aesopRule :> aesopRule =
struct

open Abbrev HolKernel

datatype rphase =
    RNorm of int
  | RSafe
  | RUnsafe of int
  | RLate of int
  | RDue of int

datatype rapply =
    EngineStep of searchBudget.charger -> clasetStep.step
  | ContextualStep of Context.t -> searchBudget.charger -> clasetStep.step
  | RenderedTactic of NTactical.ntactic
  | GuardedTactic of (Abbrev.goal -> bool) * NTactical.ntactic
  | MultiStep of (Context.t -> searchBudget.charger -> clasetStep.step) list

datatype tactic_index =
    TargetPattern of term
  | HypPattern of term

type rule =
  {name : string, phase : rphase, apply : rapply, once : bool}

type safe_scaffold =
  {closers : rule list,
   safe0_claset : rule list,
   safe_forward : rule list,
   safep_claset : rule list,
   conclusion_splits : rule list,
   assumption_splits : rule list}

type ruleset =
  {norm : rule list, safe : safe_scaffold, unsafe : rule list,
   withheld : bool}

val ERR = mk_HOL_ERR "aesopRule"
val default_percent = 50

fun checked_percent function_name percent =
  if 1 <= percent andalso percent <= 100 then percent
  else
    raise ERR function_name
      "an unsafe rule percentage must be in the range 1--100"

fun phase_of_spec ({kind, safe, prio} : clasetRules.rulespec) =
  if kind = clasetRules.Norm then
    RNorm (Option.getOpt (prio, 0))
  else if safe then
    RSafe
  else
    RUnsafe
      (checked_percent "phase_of_spec"
        (Option.getOpt (prio, default_percent)))

(* A supplied rule's refusals are traced at the aesop.trace level of the
   context the step runs in. *)
fun aesop_level ctxt = traceUtil.level_of aesopData.tracer ctxt

(* A supplied theorem's step in [ctxt], charging the meter it is applied
   with. *)
fun supplied_step specification ctxt =
  clasetStep.rule_step (aesop_level ctxt) specification

fun apply_rule {name, phase, theorem, mode} : rule =
  {name = name, phase = phase,
   apply =
     ContextualStep
       (supplied_step {theorem = theorem, elim = false, mode = mode}),
   once = false}

fun constructors_rule_with phase function_name
      {name, theorems, mode} : rule =
  if null theorems then
    raise ERR function_name "a constructors rule needs at least one theorem"
  else
    {name = name, phase = phase,
     apply =
       MultiStep
         (map
           (fn theorem =>
             supplied_step {theorem = theorem, elim = false, mode = mode})
           theorems),
     once = false}

fun constructors_rule {name, theorems, percent, mode} =
  constructors_rule_with
    (RUnsafe
      (checked_percent "constructors_rule"
        (Option.getOpt (percent, default_percent))))
    "constructors_rule"
    {name = name, theorems = theorems, mode = mode}

fun safe_constructors_rule {name, theorems, mode} =
  constructors_rule_with RSafe "safe_constructors_rule"
    {name = name, theorems = theorems, mode = mode}

fun forward_rule_with immediate {name, phase, theorem, mode} : rule =
  {name = name, phase = phase,
   apply =
     EngineStep
       (clasetStep.forward_rule_step
          {theorem = theorem, immediate = immediate, mode = mode}),
   once = true}

fun forward_rule {name, phase, theorem, immediate, mode} =
  forward_rule_with (SOME immediate)
    {name = name, phase = phase, theorem = theorem, mode = mode}

(* The step canonicalizes the theorem once for all of its applications and
   takes every premise of that canonical rule when asked for NONE, so the
   all-immediate default costs no canonicalization here. *)
val default_forward_rule = forward_rule_with NONE

fun forward_duplicate store previous candidate =
  let
    val candidate' = clasetMeta.instantiate store candidate
  in
    List.exists
      (fn earlier =>
        aconv (clasetMeta.instantiate store earlier) candidate')
      previous
  end

fun pattern_matches [] _ _ = true
  | pattern_matches [pattern] store assumptions =
      List.exists
        (fn assumption =>
          can (Term.match_term pattern)
            (clasetMeta.instantiate store assumption))
        assumptions
  | pattern_matches patterns store assumptions =
      let
        (* Share instantiation across patterns while stopping at the first
           match in pattern order. *)
        fun instantiate [] = seq.empty
          | instantiate (assumption :: rest) =
              seq.delay (fn () =>
                seq.cons (clasetMeta.instantiate store assumption)
                  (instantiate rest))
        val instances = instantiate assumptions
        fun matches pattern pending =
          case seq.cases pending of
              NONE => false
            | SOME (instance, rest) =>
                can (Term.match_term pattern) instance orelse
                matches pattern rest
      in
        List.exists (fn pattern => matches pattern instances) patterns
      end

fun gated_engine_step patterns step (node, pos) =
  let
    val {asl, ...} = clasetGoal.goal_at node pos
  in
    if pattern_matches patterns (clasetGoal.store node) asl then
      step (node, pos)
    else
      seq.empty
  end

fun cases_rule {name, phase, theorem, patterns, mode} : rule =
  {name = name, phase = phase,
   apply =
     ContextualStep
       (fn ctxt => fn meter =>
         gated_engine_step patterns
           (supplied_step {theorem = theorem, elim = true, mode = mode}
              ctxt meter)),
   once = false}

fun goal_matches_index NONE _ = true
  | goal_matches_index (SOME (TargetPattern pattern)) (_, target) =
      can (Term.match_term pattern) target
  | goal_matches_index (SOME (HypPattern pattern)) (assumptions, _) =
      List.exists (can (Term.match_term pattern)) assumptions

fun indexed_changed index tactic goal ctxt =
  if goal_matches_index index goal then
    NTactical.NCHANGED tactic goal ctxt
  else
    seq.empty

(* Rendering exposes engine metavariables as rigid marked frees.  Keeping
   tactic rules in this representation makes their inability to create or
   assign engine metavariables structural rather than a run-time convention. *)
fun tactic_rule {name, phase, tactic, index} : rule =
  {name = name, phase = phase,
   apply = RenderedTactic (indexed_changed index tactic),
   once = false}

type tactic_registry_state =
  {newest : (rule * tactic_index option) list,
   generation : int}

val tactic_registry =
  Sref.new
    ({newest = [], generation = 0} : tactic_registry_state)

fun registry_generation () =
  #generation (Sref.value tactic_registry)

fun register_tactic_rule
      (registration as {index, ...}) =
  Sref.update tactic_registry
    (fn {newest, generation} =>
      {newest = (tactic_rule registration, index) :: newest,
       generation = generation + 1})

fun with_tactic_rules f x =
  let
    val saved = #newest (Sref.value tactic_registry)
    fun restore () =
      Sref.update tactic_registry
        (fn {generation, ...} =>
          {newest = saved, generation = generation + 1})
    val result = f x handle e => (restore (); raise e)
  in
    restore (); result
  end

(* Consing results in newest-first traversal restores registration order. *)
fun registered_tactic_rules () =
  List.foldl (fn ((rule, _), ordered) => rule :: ordered) []
    (#newest (Sref.value tactic_registry))

fun tactic_rules_for goal =
  let
    fun add ((rule : rule, index), rules as (norm, safe, unsafe)) =
      case #phase rule of
          (* Normalisation can reach an index match after a rewrite. *)
          RNorm _ => (rule :: norm, safe, unsafe)
        | RSafe =>
            if goal_matches_index index goal then (norm, rule :: safe, unsafe)
            else rules
        | _ =>
            if goal_matches_index index goal then (norm, safe, rule :: unsafe)
            else rules
  in
    List.foldl add ([], [], []) (#newest (Sref.value tactic_registry))
  end

fun type_candidate ty variable =
  can (Type.match_type ty) (type_of variable)

fun cases_rule_for ty =
  let
    val nchotomy = TypeBase.nchotomy_of ty

    fun cases_tac (assumptions, target) =
      let
        val variable =
          case List.find (type_candidate ty)
                 (free_varsl (target :: assumptions)) of
              SOME candidate => candidate
            | NONE =>
                raise ERR "cases_rule_for"
                  "the goal has no free variable of the requested type"
      in
        Tactic.STRUCT_CASES_TAC (Drule.ISPEC variable nchotomy)
          (assumptions, target)
      end
  in
    tactic_rule
      {name = "cases " ^ Parse.type_to_string ty,
       phase = RUnsafe default_percent,
       tactic = NTactical.LIFT cases_tac, index = NONE}
  end

fun split_rule_pair {name, theorem} =
  let
    val (conclusion_theorem, assumption_theorem) =
      if splitLib.is_asm_split theorem then
        (splitLib.mk_asm_split theorem, theorem)
      else
        (theorem, splitLib.mk_asm_split theorem)
    val conclusion =
      tactic_rule
        {name = name ^ " (conclusion split)", phase = RSafe,
         tactic =
           NTactical.LIFT
             (Tactic.CONV_TAC
               (splitLib.SPLIT_CONV [conclusion_theorem])),
         index = NONE}
    val assumption =
      tactic_rule
        {name = name ^ " (assumption split)", phase = RSafe,
         tactic =
           NTactical.LIFT
             (splitLib.SPLIT_ASM_TAC [assumption_theorem]),
         index = NONE}
  in
    {conclusion = conclusion, assumption = assumption}
  end

type split_ruleset =
  {conclusion : rule list, assumption : rule list}

val split_cache =
  memoUtil.per_thread (fn () =>
    ref
      (NONE :
        {source : (string * thm) list, rules : split_ruleset} option))

fun same_split_source left right =
  ListPair.allEq
    (fn ((name1, theorem1), (name2, theorem2)) =>
      name1 = name2 andalso aconv (concl theorem1) (concl theorem2))
    (left, right)

(* Each pair derives its assumption-split theorem, so rebuilding these on
   every rule-set assembly would repeat that derivation for every declared
   split theorem at every goal.  The registered theorems change rarely, so
   cache the built rules against them. *)
fun split_rules ctxt : split_ruleset =
  let
    val source = splitLib.named_split_thms_of ctxt
    fun build () =
      let
        val pairs =
          map
            (fn (name, theorem) =>
              split_rule_pair {name = name, theorem = theorem})
            source
        val rules =
          {conclusion = map #conclusion pairs,
           assumption = map #assumption pairs}
      in
        split_cache () := SOME {source = source, rules = rules};
        rules
      end
  in
    case !(split_cache ()) of
        SOME {source = cached, rules} =>
          if same_split_source cached source then rules else build ()
      | NONE => build ()
  end

fun is_no_asms theorem =
  case markerLib.dest_directive (markerLib.strip_wrappers theorem) of
      SOME markerLib.DNoAsms => true
    | _ => false

datatype whole = AtOnce | ByRule

(* A whole budget may be spent in vain where another rule proves the goal
   at once, so that simplification comes late.  It cannot simply come last:
   the goals of the other rules may have no end. *)
fun simp_rule_with
      {simpset, controls, negations, anew, budgets, whole = when, pieces,
       spent}
      : rule list =
  let
    (* The assumptions are rewritten too, unless a NoAsms control selects
       the safe conclusion-only GEN_SIMP_TAC.  The plain safe form turns
       [p |- F] back into the [~p] that the search's negation introduction
       made it from, where the rules for [~p] apply again; a search that
       applies them to negated assumptions leaves [p] where it is. *)
    fun rule phase apply =
      {name = "simp", phase = phase, apply = apply, once = false}
    fun norm tactic = rule (RNorm 0) (RenderedTactic (NTactical.LIFT tactic))
  in
    if List.exists is_no_asms controls then
      [norm (simpLib.GEN_SIMP_TAC {safe = true} simpset controls)]
    else
      let
        val {simplify, whole, long, apart} =
          clasimpLib.search_simp
            {cascade = negations, anew = anew, budgets = budgets,
             pieces = pieces, spent = spent}
            simpset controls
        (* A norm rule must not split its goal. *)
        fun splitting tactic =
          rule RSafe (GuardedTactic (apart, NTactical.LIFT tactic))
      in
        case when of
            AtOnce =>
              let val both = Tactical.ORELSE (simplify, whole)
              in [norm both, splitting both] end
          | ByRule =>
              [norm simplify, splitting simplify,
               rule (RLate default_percent)
                 (GuardedTactic (long, NTactical.LIFT whole))]
      end
  end

fun simp_rule arguments =
  let
    val {simp_rules, simp_controls, ...} =
      clasetLib.classify_simp_args arguments
    val invocation_ss =
      simpLib.++
        (aesopData.aesop_ss (), simpLib.rewrites simp_rules)
  in
    hd (simp_rule_with
          {simpset = invocation_ss, controls = simp_controls,
           negations = true, anew = true,
           budgets = clasimpLib.whole_budgets (),
           whole = AtOnce, pieces = Lib.K [], spent = fn () => ()})
  end

fun is_norm ({phase = RNorm _, ...} : rule) = true
  | is_norm _ = false

fun norm_builtins_with simp : rule list =
  [{name = "disch", phase = RNorm 0,
    apply = ContextualStep (K o clasetStep.blast_disch_step_in),
    once = false},
   {name = "gen", phase = RNorm 0,
    apply = ContextualStep (K o clasetStep.blast_gen_step_in),
    once = false},
   {name = "hyp-subst", phase = RNorm 0,
    apply = ContextualStep (K o clasetStep.blast_hyp_subst_step_in),
    once = false}] @ simp

fun norm_builtins simp_args = norm_builtins_with [simp_rule simp_args]

fun closers () : rule list =
  [{name = "assumption", phase = RSafe,
    apply = EngineStep (K clasetStep.blast_assumption_step),
    once = false},
   {name = "contradiction", phase = RSafe,
    apply = EngineStep (K clasetStep.blast_contradiction_step),
    once = false}]

fun safe_rules
      ({closers, safe0_claset, safe_forward, safep_claset,
        conclusion_splits, assumption_splits} : safe_scaffold) =
  closers @ safe0_claset @ safe_forward @ safep_claset @
  conclusion_splits @ assumption_splits

(* A rule [P ==> Q] applied to the negated assumption [~Q] makes [P] the
   conclusion and [~W] an assumption, for the conclusion [W].  To add [~P]
   to the assumptions leaves the same to be proved.  Of several such steps
   each leaves the others as they were, so the search makes them all at
   once: one by one it would go through their orders.  This is the
   implication [~Q ==> ~P] for a rule of this kind, which has one premise,
   whose variables are all in [Q] and whose negation neither splits the
   goal nor needs an instance: an existential premise is better proved as
   the conclusion.  The mark that counts the uses of a rewrite (Once,
   Ntimes) says nothing about it. *)
local
  val double_negation = Thm.CONJUNCT1 boolTheory.NOT_CLAUSES
  (* |- !t. t ==> F <=> ~t *)
  val implied_falsity =
    Thm.GEN ``t:bool``
      (List.last
        (Drule.CONJUNCTS (Thm.SPEC ``t:bool`` boolTheory.IMP_CLAUSES)))
  fun assumed term =
    if boolSyntax.is_conj term then
      let val (left, right) = boolSyntax.dest_conj term
      in assumed left andalso assumed right end
    else if boolSyntax.is_exists term then
      assumed (#2 (boolSyntax.dest_exists term))
    else if boolSyntax.is_neg term then denied (boolSyntax.dest_neg term)
    else not (boolSyntax.is_disj term orelse boolSyntax.is_imp_only term)
  and denied term =
    if boolSyntax.is_disj term then
      let val (left, right) = boolSyntax.dest_disj term
      in denied left andalso denied right end
    else if boolSyntax.is_imp_only term then
      let val (left, right) = boolSyntax.dest_imp_only term
      in assumed left andalso denied right end
    else if boolSyntax.is_forall term then
      denied (#2 (boolSyntax.dest_forall term))
    else if boolSyntax.is_neg term then assumed (boolSyntax.dest_neg term)
    else not (boolSyntax.is_conj term orelse boolSyntax.is_exists term)
  fun within (inner, outer) = HOLset.isSubset (inner, outer)
  fun variables term = Term.FVL [term] Term.empty_tmset
  fun type_variables term =
    HOLset.fromList Type.compare (Term.type_vars_in_term term)
in
  fun opening rule =
    let
      val theorem =
        Drule.SPEC_ALL (#1 (BoundedRewrites.dest_tagged_rewrite rule))
    in
      case Lib.total boolSyntax.dest_imp_only (Thm.concl theorem) of
          NONE => NONE
        | SOME (premise, conclusion) =>
            if boolSyntax.is_imp_only conclusion orelse
               not (denied premise) orelse
               not (within (variables premise, variables conclusion)) orelse
               not (within (type_variables premise,
                            type_variables conclusion))
            then NONE
            else
              SOME
                (Conv.CONV_RULE
                   (Conv.RAND_CONV
                      (Conv.TRY_CONV
                         (Conv.THENC
                            (Conv.TRY_CONV
                               (Conv.RAND_CONV
                                  (Conv.REWR_CONV implied_falsity)),
                             Conv.REWR_CONV double_negation))))
                   (Drule.CONTRAPOS theorem))
    end
end

type declaration = clasetLib.aesop_rule

(* A declaration as one of its canonical forms applies it.  [name] tells
   the swapped form of an introduction rule from the rule itself, and
   [opening] is what that form amounts to where it only adds an
   assumption. *)
type candidate =
  {name : string, declaration : declaration, theorem : thm, elim : bool,
   opening : thm option}

fun main_candidate (declaration as {name, spec, info, ...} : declaration) =
  {name = name, declaration = declaration, theorem = #1 (#rl info),
   opening = NONE,
   elim =
     #kind spec = clasetRules.Elim orelse #kind spec = clasetRules.Dest}
  : candidate

fun swapped_candidate (declaration as {name, info, ...} : declaration) =
  Option.map
    (fn theorem =>
      {name = name ^ " (swapped)", declaration = declaration,
       theorem = theorem, elim = true, opening = opening (#1 (#rl info))}
      : candidate)
    (#2 (#rl info))

(* Use the same match and support check for scheduling and application.
   Matching the whole implication can miss an opening under a binder. *)
fun opening_match ctxt assumptions accept =
  let
    (* A local rule can be available in just one sibling. Check each
       opening before it can displace a supported fact in the batch. *)
    val support = Portable.HOLSusp.delay (fn () =>
      assumptions @ Context.Data.get clasetLib.assumed_hypotheses ctxt)
    fun match premise implication =
      case Lib.total (Drule.MATCH_MP implication) premise of
          NONE =>
            if can (find_term is_abs) (Thm.concl premise) then
              Lib.total (Drule.HO_MATCH_MP implication) premise
            else NONE
        | success => success
    fun apply premise implication =
      case match premise implication of
          NONE => NONE
        | SOME fact =>
            if not (accept (Thm.concl fact)) then NONE
            else if HOLset.isEmpty (Thm.hypset implication) then SOME fact
            else
              let
                val allowed = Portable.HOLSusp.force support
                val aligned = clasetNorm.align_goal
                  (allowed, Thm.concl fact) fact
              in
                if List.all (fn h => boolSyntax.tmem h allowed)
                     (Thm.hyp aligned)
                then SOME aligned else NONE
              end
  in
    apply
  end

(* Adds what these implications give for the goal's negated assumptions. *)
fun opening_tactic close implications (assumptions, conclusion) ctxt =
  let
    val apply = opening_match ctxt assumptions (K true)
    fun opened assumption =
      if boolSyntax.is_neg assumption then
        List.mapPartial (apply (Thm.ASSUME assumption)) implications
      else []
    fun add (fact, facts) =
      if List.exists (Term.aconv (Thm.concl fact))
           (map Thm.concl facts @ assumptions)
      then facts
      else fact :: facts
    val facts =
      List.rev (List.foldl add [] (List.concat (map opened assumptions)))
    val answer =
      if close then List.find (Term.aconv conclusion o Thm.concl) facts
      else NONE
  in
    case answer of
        SOME th => ([], fn _ => EQ_MP (ALPHA (Thm.concl th) conclusion) th)
      | NONE =>
          if null facts then raise ERR "opening_tactic" "no new assumption"
          else
            ([(map Thm.concl facts @ assumptions, conclusion)],
             fn theorems =>
               List.foldl
                 (fn (fact, th) =>
                    if HOLset.member (Thm.hypset th, Thm.concl fact)
                    then Drule.PROVE_HYP fact th else th)
                 (hd theorems) facts)
  end

(* Batch all the candidates of one percentage. Only an immediate proof
   should precede the swaps: adding assumptions first could fill the
   queue with forward consequences before a useful swap is made. *)
fun opening_rules ctxt {close, prefer} assumptions conclusion candidates =
  let
    fun implication ({declaration, opening, ...} : candidate) =
      Option.map (fn theorem => (declaration, theorem)) opening
    fun add ((declaration : declaration, implication), groups) =
      let val phase = phase_of_spec (#spec declaration)
      in
        case groups of
            (phase', implications) :: rest =>
              if phase = phase' then
                (phase, implication :: implications) :: rest
              else (phase', implications) ::
                   add ((declaration, implication), rest)
          | [] => [(phase, [implication])]
      end
    val groups = List.foldl add [] (List.mapPartial implication candidates)
    val proves = opening_match ctxt assumptions (Term.aconv conclusion)
    fun matches th =
      List.exists (fn assumption =>
        boolSyntax.is_neg assumption andalso
        isSome (proves (Thm.ASSUME assumption) th)) assumptions
    fun rule (phase, implications) : rule =
      {name = "negated assumptions", phase = phase, once = true,
       apply = RenderedTactic
         (NTactical.LIFT (opening_tactic close (List.rev implications)))}
    val (early, late) =
      if prefer then List.partition (List.exists matches o #2) groups
      else ([], groups)
  in
    (map rule early, map rule late)
  end

(* Retrieval may offer one candidate through several index entries.  Keep
   the first occurrence of each name, in retrieval order. *)
fun unique_candidates candidates =
  listUtil.distinct_by String.compare (#name : candidate -> string)
    candidates

(* Classifying and building rules uses canonical forms the claset
   already derived when the declarations were installed. *)
fun declaration_candidates budget claset negations conclusions assumptions
      qvars =
  let
    val checkpoint =
      case budget of
          NONE => listUtil.no_checkpoint
        | SOME meter =>
            fn () => searchBudget.charge meter searchBudget.Candidate
    fun target_rules q =
      clasetLib.aesop_target_rules claset {q = q, qvars = qvars}
    fun hypothesis assumption =
      clasetLib.aesop_hyp_rules_measured checkpoint claset
        {q = assumption, qvars = qvars,
         flexible_type = clasetMeta.is_tymeta}
    (* A negated assumption is a second conclusion: the introduction rules
       for what it negates apply to it in their swapped form, as in the
       classical tactics. *)
    fun swapped_rules assumption =
      case Lib.total boolSyntax.dest_neg assumption of
          SOME negated =>
            List.mapPartial swapped_candidate (target_rules negated)
        | NONE => []
    (* Swapping makes the negated goal an assumption. If a rule can
       use it as a major premise, merely adding the contrapositive
       to the assumptions does not offer that step. *)
    fun reads_goal t = not (null (hypothesis (boolSyntax.mk_neg t)))
    fun choices (major, candidates, types) =
      if null candidates then types
      else List.filter clasetMeta.is_tymeta (Term.type_vars_in_term major) @
           types
    (* An unbudgeted query of eight or more assumptions skips repeats of
       an assumption that already produced candidates; recording only
       those keeps unrelated assumptions cheap.  Shorter lists and
       budgeted queries visit every occurrence. *)
    val hypotheses =
      case (budget, assumptions) of
          (NONE, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _) =>
            let
              val seen = ref (HOLset.empty Term.compare)
              fun lookup assumption =
                if HOLset.member (!seen, assumption) then NONE
                else
                  case hypothesis assumption of
                      [] => NONE
                    | candidates =>
                        (seen := HOLset.add (!seen, assumption);
                         SOME candidates)
            in
              List.mapPartial lookup assumptions
            end
        | _ => map hypothesis assumptions
    val main =
      map main_candidate
        (List.concat (map target_rules conclusions @ hypotheses))
  in
    if negations then
      let
        val swapped = map swapped_rules assumptions
        val all = List.concat swapped
        val types =
          if not (HOLset.isEmpty qvars) orelse
             (List.exists (isSome o #opening) all andalso
              List.exists reads_goal conclusions) then NONE
          else SOME (ListPair.foldl choices [] (assumptions, swapped))
      in (unique_candidates (main @ all), false, types) end
    else
      (unique_candidates main,
       List.exists (not o null o swapped_rules) assumptions, NONE)
  end

fun candidate_rule_with select mode
      ({name, declaration = {spec, thm, ...}, theorem, elim, ...}
       : candidate) : rule =
  if #kind spec = clasetRules.Forward then
    forward_rule_with NONE
      {name = name, phase = phase_of_spec spec,
       theorem = thm, mode = mode}
  else
    {name = name, phase = phase_of_spec spec,
     apply =
       ContextualStep
         (select (supplied_step
           {theorem = theorem, elim = elim, mode = mode})),
     once = false}

fun candidate_rule mode = candidate_rule_with I mode

(* Even when there are no term unknowns, a swapped introduction can
   choose a type shared with a sibling. Keep those applications, not
   every application of the same declaration to a rigid assumption. *)
fun choosing_type types step ctxt meter input =
  let
    fun chosen (result as (_, node)) =
      if List.exists (isSome o clasetMeta.type_residue (clasetGoal.store node))
           types
      then SOME result else NONE
  in seq.mapPartial chosen (step ctxt meter input) end

fun candidate_classes candidates =
  let
    fun add (candidate as {declaration = {spec, info, ...}, ...}
               : candidate,
             classes as (safe0, safep, forwards, unsafe)) =
      if #kind spec = clasetRules.Norm then classes
      else if not (#safe spec) then
        (safe0, safep, forwards, candidate :: unsafe)
      else if #kind spec = clasetRules.Forward then
        (safe0, safep, candidate :: forwards, unsafe)
      else
        case clasetRules.safe_class_of spec info of
            SOME clasetRules.Safe0 =>
              (candidate :: safe0, safep, forwards, unsafe)
          | SOME clasetRules.SafeP =>
              (safe0, candidate :: safep, forwards, unsafe)
          | NONE => classes
    val (safe0, safep, forwards, unsafe) =
      List.foldl add ([], [], [], []) candidates
  in
    (List.rev safe0, List.rev safep, List.rev forwards, List.rev unsafe)
  end

(* The claset's basic rules that take a connective apart into several
   goals. *)
val connective_rules =
  map concl
    [boolTheory.AND_INTRO_THM, boolTheory.IMP_ANTISYM_AX,
     boolTheory.OR_ELIM_THM, clasetSeedTheory.IMP_CELIM_THM,
     clasetSeedTheory.IFF_CELIM_THM]

(* Ordinarily set apart only the trailing connective rules, preserving
   the declared order. A split can hide the whole formula from a later
   rule. Report this to the search, which can try that rule before the
   split if the first order did not yield a proof. *)
fun divide_connective_rules split_last candidates =
  let
    fun is_connective ({declaration = {thm, ...}, ...} : candidate) =
      List.exists (aconv (concl thm)) connective_rules
    (* Two introductions were both fetched for the conclusion. Two
       eliminations can have been fetched for unrelated assumptions. *)
    fun major_head ({theorem, ...} : candidate) =
      let val (_, implication) = boolSyntax.strip_forall (concl theorem)
      in #1 (strip_comb (boolSyntax.lhand implication)) end
    fun competes (split : candidate) (other : candidate) =
      #elim split = #elim other andalso not (is_connective other) andalso
      (not (#elim split) orelse
       let val head = major_head other
       in not (is_const head) orelse same_const head (major_head split) end)
    fun place (candidate, (declared, connective, missed)) =
      if (not split_last andalso missed) orelse not (is_connective candidate)
      then (candidate :: declared, connective, missed)
      else if null declared then (declared, candidate :: connective, missed)
      else if List.exists (competes candidate) declared then
        if split_last then (declared, candidate :: connective, missed)
        else (candidate :: declared, connective, true)
      else (candidate :: declared, connective, missed)
  in List.foldr place ([], [], false) candidates end

(* The other safe rules that the claset has for the connectives. *)
val basic_rules =
  connective_rules @
  map concl
    [boolTheory.EQ_REFL, boolTheory.IMP_F,
     clasetSeedTheory.CONJ_ELIM_THM, clasetSeedTheory.DISJ_CINTRO_THM,
     clasetSeedTheory.EXISTS_ELIM_THM, clasetSeedTheory.EX1_ELIM_THM,
     clasetSeedTheory.EX_EX1_INTRO_THM]

(* What the basic rules and the splits may lay open of a formula that is an
   assumption, or the conclusion. *)
datatype position = Assumed | Concluded

fun opposite Assumed = Concluded
  | opposite Concluded = Assumed

fun immediate_parts (position, tm) =
  let
    fun here part = (position, part)
    fun there part = (opposite position, part)
    fun both part = [here part, there part]
    fun arguments () = (boolSyntax.lhand tm, rand tm)
    fun body () = [here (#2 (dest_abs (rand tm)))]
  in
    if boolSyntax.is_neg tm then [there (rand tm)]
    else if boolSyntax.is_conj tm orelse boolSyntax.is_disj tm then
      let val (left, right) = arguments () in [here left, here right] end
    else if boolSyntax.is_imp_only tm then
      let val (left, right) = arguments () in [there left, here right] end
    else if boolSyntax.is_eq tm andalso type_of (rand tm) = Type.bool then
      let val (left, right) = arguments () in both left @ both right end
    else if boolSyntax.is_cond tm then
      let val (test, yes, no) = boolSyntax.dest_cond tm
      in both test @ [here yes, here no] end
    else if TypeBase.is_case tm then
      map (here o #2) (#3 (TypeBase.dest_case tm))
    else if (position = Assumed andalso
             (boolSyntax.is_exists tm orelse boolSyntax.is_exists1 tm))
            orelse position = Concluded andalso boolSyntax.is_forall tm
    then body () handle HOL_ERR _ => []
    else []
  end

fun parts_below formulas =
  let
    fun compare ((position, tm), (position', tm')) =
      if position = position' then Term.compare (tm, tm')
      else if position = Assumed then LESS
      else GREATER
    fun add (part, parts) =
      if HOLset.member (parts, part) then parts
      else below (part, HOLset.add (parts, part))
    and below (formula, parts) =
      List.foldl add parts (immediate_parts formula)
  in
    HOLset.listItems (List.foldl below (HOLset.empty compare) formulas)
  end

(* A simplification that splits a goal takes such a formula apart. *)
fun is_taken_apart tm =
  if boolSyntax.is_neg tm then is_taken_apart (rand tm)
  else
    boolSyntax.is_conj tm orelse boolSyntax.is_disj tm orelse
    boolSyntax.is_imp_only tm orelse boolSyntax.is_forall tm orelse
    boolSyntax.is_exists tm orelse boolSyntax.is_exists1 tm orelse
    (boolSyntax.is_eq tm andalso type_of (rand tm) = Type.bool) orelse
    can (find_term (fn part =>
           boolSyntax.is_cond part orelse TypeBase.is_case part)) tm

(* Whether the claset has a safe rule of its own for a formula inside the
   goal that the basic rules lay open.  What is concluded can become a
   negated assumption as well. *)
fun opens_for_a_rule claset conclusion assumptions qvars =
  let
    fun is_own ({declaration = {spec, thm, ...}, ...} : candidate) =
      #safe spec andalso #kind spec <> clasetRules.Norm andalso
      not (List.exists (aconv (concl thm)) basic_rules)
    fun applies conclusions assumptions =
      List.exists is_own
        (#1 (declaration_candidates NONE claset false conclusions assumptions
               qvars))
    fun has_rule (position, part) =
      is_taken_apart part andalso
      (case position of
           Assumed => applies [] [part]
         | Concluded =>
             applies [part]
               (if boolSyntax.is_neg part then []
                else [boolSyntax.mk_neg part]))
  in
    List.exists has_rule
      (parts_below
         ((Concluded, conclusion) ::
          map (fn assumption => (Assumed, assumption)) assumptions))
  end

fun unsafe_percent ({phase, ...} : rule) =
  case phase of
      RUnsafe percent => percent
    | RLate _ => 0
    | RDue _ => 100
    | _ => raise ERR "unsafe_percent" "not an unsafe rule"

(* Claset candidates and registered tactic rules share one ordering, so a
   rule's declared success percentage alone decides when it is tried.  The
   sort is stable and the tactic rules follow the claset candidates in its
   input, so equal percentages keep claset candidates -- which arrive in
   the claset's own candidate order -- ahead of tactic rules. *)
fun order_unsafe rules =
  let
    fun priority (left, right) =
      Int.compare (unsafe_percent right, unsafe_percent left)
    fun compare ((left_index, left), (right_index, right)) =
      case priority (left, right) of
          EQUAL => Int.compare (left_index, right_index)
        | order => order
  in
    if Listsort.sorted priority rules then rules
    else map #2 (Listsort.sort compare (Lib.enumerate 0 rules))
  end

fun claset_rules_core split_last
      {ctxt, claset, mode, conclusion, assumptions, qvars, negations, simp,
       budget} =
  let
    val (candidates, withheld, choices) =
      declaration_candidates budget claset negations [conclusion] assumptions
        qvars
    val (safe0_candidates, safep_candidates, forward_candidates,
         unsafe_candidates) = candidate_classes candidates
    val safe0 = map (candidate_rule mode) safe0_candidates
    val (declared, connective, missed) =
      divide_connective_rules split_last safep_candidates
    val forwards = map (candidate_rule mode) forward_candidates
    fun single (candidate as {opening, ...} : candidate) =
      case (opening, choices) of
          (SOME _, SOME []) => NONE
        | (SOME _, SOME types) =>
            SOME (candidate_rule_with (choosing_type types) mode candidate)
        | _ => SOME (candidate_rule mode candidate)
    (* Take a batch's proof even when there are no individual swaps.
       Adding the proved conclusion as an assumption instead can lose
       it to simplification, e.g. by opening an existential. Only look
       ahead for such a proof when it could precede individual swaps. *)
    val prefer = HOLset.isEmpty qvars andalso not (isSome choices)
    val close = prefer orelse choices = SOME []
    val (closing, opening) =
      opening_rules ctxt {close = close, prefer = prefer}
        assumptions conclusion unsafe_candidates
    val (first, later) =
      if null closing then (unsafe_candidates, [])
      else List.partition (not o isSome o #opening) unsafe_candidates
    val unsafe_claset =
      List.mapPartial single first @ closing @
      map (candidate_rule mode) later @ opening
    val norm_declarations =
      map (candidate_rule clasetUnify.Match o main_candidate)
        (clasetLib.norm_rules claset)
    val (simp_norm, simp_others) = List.partition is_norm simp
    val (simp_safe, simp_unsafe) =
      List.partition (fn rule => #phase rule = RSafe) simp_others
    (* A simplification that makes several goals does the work of the basic
       rules that split a connective, and of the splits below, so it comes
       before them.  It comes after the other rules of the claset: one of
       these may need the formula that it takes apart.  Where such a rule
       may need a formula that the basic rules lay open first, the
       simplification comes after these too. *)
    fun standing_back (rule as {name, phase, apply, once} : rule) =
      case apply of
          GuardedTactic (guard, tactic) =>
            {name = name, phase = phase, once = once,
             apply =
               GuardedTactic
                 (fn goal =>
                    guard goal andalso
                    not (opens_for_a_rule claset conclusion assumptions
                           qvars),
                  tactic)}
        | _ => rule
    val splits = split_rules ctxt
    val (norm_tactics, safe_tactics, unsafe_tactics) =
      tactic_rules_for (assumptions, conclusion)
    val safe =
      {closers = closers (),
       safe0_claset = safe0,
       safe_forward = forwards,
       safep_claset =
         map (candidate_rule mode) declared @ map standing_back simp_safe @
         map (candidate_rule mode) connective @ simp_safe,
       conclusion_splits = #conclusion splits,
       assumption_splits = #assumption splits @ safe_tactics}
  in
    {norm = norm_builtins_with simp_norm @ norm_declarations @ norm_tactics,
     safe = safe,
     unsafe = order_unsafe (unsafe_claset @ unsafe_tactics @ simp_unsafe),
     withheld = withheld orelse missed}
  end

fun claset_rules
      {ctxt, claset, mode, conclusion, assumptions, qvars, simp_args} =
  claset_rules_core false
    {ctxt = ctxt, claset = claset, mode = mode, conclusion = conclusion,
     assumptions = assumptions, qvars = qvars, negations = true,
     simp = [simp_rule simp_args], budget = NONE}

type query =
  {ctxt : Context.t, claset : clasetLib.claset, mode : clasetUnify.mode,
   conclusion : term, assumptions : term list, qvars : term HOLset.set,
   negations : bool, simp : rule list}

fun search_rules split_last budget
      {ctxt, claset, mode, conclusion, assumptions, qvars, negations,
       simp} =
  claset_rules_core split_last
    {ctxt = ctxt, claset = claset, mode = mode, conclusion = conclusion,
     assumptions = assumptions, qvars = qvars, negations = negations,
     simp = simp, budget = budget}

val claset_rules_with = search_rules false

end
