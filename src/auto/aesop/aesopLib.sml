structure aesopLib :> aesopLib =
struct

open Abbrev HolKernel

type aesop_config = aesopSearch.aesop_config
type rphase = aesopRule.rphase
type rule = aesopRule.rule

val default_config = aesopSearch.default_config
val ERR = mk_HOL_ERR "aesopLib"

fun check_config function_name
      ({max_rapps, max_depth} : aesop_config) =
  if max_rapps < 0 then
    raise ERR function_name "max_rapps must not be negative"
  else if max_depth < 0 then
    raise ERR function_name "max_depth must not be negative"
  else
    ()

fun qvars_of store ({asl, w, ...} : clasetGoal.cgoal) =
  let
    fun add (term, seen) =
      HOLset.addList (seen, clasetMeta.metas_of store term)
  in
    if clasetMeta.has_term_metas store then
      List.foldl add (add (w, Term.empty_tmset)) asl
    else Term.empty_tmset
  end

fun rule_source ctxt budget claset negations split_last simp
      ({mode, cgoal = cgoal as {asl, w, ...}, store} :
       {mode : clasetUnify.mode, cgoal : clasetGoal.cgoal,
        store : clasetMeta.store}) =
  aesopRule.search_rules split_last budget
    {ctxt = ctxt, claset = claset, mode = mode, conclusion = w,
     assumptions = asl, qvars = qvars_of store cgoal, negations = negations,
     simp = simp}

(* The goals that the next safe step of the search splits the goal into. *)
fun pieces ctxt claset negations split_last goal =
  let
    val node = clasetGoal.from_goal_in ctxt goal
    val {safe, ...} =
      rule_source ctxt NONE claset negations split_last []
        {mode = clasetUnify.Match, cgoal = hd (clasetGoal.goals node),
         store = clasetGoal.store node}
  in
    aesopSearch.safe_pieces ctxt (aesopRule.safe_rules safe) goal
  end

fun initial_tree ctxt goal =
  aesopTree.create
    {node = clasetGoal.from_goal_in ctxt goal, unsafe_cursor = []}

fun CS_AESOP_SESSION budget config claset simpset goal =
  let
    val _ = check_config "CS_AESOP_SESSION" config
    val ctxt = Context.snapshot ()
    val simp = aesopRule.simp_rule_with
      {simpset = simpset, controls = [], negations = false, anew = true,
       budgets = clasimpLib.whole_budgets (), whole = aesopRule.ByRule,
       pieces = pieces ctxt claset false false, spent = fn () => ()}
  in
    aesopSearch.new_choice_session_in ctxt budget config
      (fn owned => rule_source ctxt (SOME owned) claset false false simp)
      (initial_tree ctxt goal)
  end

(* Closes the goal by one search, with the rules for negated assumptions
   or without.  Where they might have helped the one without, it sets
   [missed]: it withheld one, or its simplifier may have taken turns with
   the negation introduction until the depth limit.  So it does where a
   simplification used up its work: the other search simplifies in another
   form.  The one without counts the uses of a Once or Ntimes rewrite for
   the whole search, so that a commutative law comes to an end, and the
   other for each simplification. *)
fun close_raw independent finish function_name config
      {negations, missed, budgets, by_parts, split_last}
      claset simpset simp_controls goal ctxt =
  let
    val _ = check_config function_name config
    val parts = pieces ctxt claset negations split_last
    val simp = aesopRule.simp_rule_with
      {simpset = simpset, controls = simp_controls, negations = negations,
       anew = negations, budgets = budgets, whole = aesopRule.ByRule,
       pieces = parts,
       spent = fn () => missed := true}
    fun source input =
      let
        (* With fresh uses for each goal, let a safe split give each
           conjunct its own simplification.  In particular, implication
           introduction can then precede a rewrite of the implication. *)
        val {asl, w, ...} : clasetGoal.cgoal = #cgoal input
        val split =
          by_parts andalso boolSyntax.is_conj w andalso
          not (null (parts (asl, w)))
        val rules = rule_source ctxt NONE claset negations split_last
                      (if split then [] else simp) input
      in
        if #withheld rules then missed := true else ();
        rules
      end
    (* Recovery must not spend the allowance of another reading, of
       the second search or of the final witness proof. At exhaustion
       of the last search, try that proof first and keep its answer. *)
    val finished = ref NONE
    fun other_search depth_limited =
      not split_last andalso
      (!missed orelse depth_limited orelse
       clasimpLib.counts_uses simpset simp_controls)
    fun permit depth_limited =
      independent andalso not (other_search depth_limited) andalso
      (case !finished of
           SOME _ => true
         | NONE =>
             let val answer = finish simpset goal ctxt
             in finished := SOME (fn () => answer); false end
             handle e as HOL_ERR _ =>
               (finished := SOME (fn () => raise e); true))
  in
    case aesopSearch.search_choices_in permit ctxt config source
           (initial_tree ctxt goal) of
        aesopSearch.SearchProved tree =>
          aesopSearch.REPLAY_TAC tree goal ctxt
      | aesopSearch.SearchFailed {depth_limited, ...} =>
          if other_search depth_limited then
            (missed := true; Tactical.NO_TAC goal ctxt)
          else case !finished of
              SOME answer => answer ()
            | NONE => finish simpset goal ctxt
  end

(* Ordinarily the rules for negated assumptions are left out at first:
   they might use up the rule applications of a proof that needs none of
   them.  A bounded fact, however, can be needed in several goals.  Try
   the search that renews its uses first: it also leaves the assumptions
   in place instead of repeatedly rebuilding and rewriting implications.
   The second search also tries declared rules on whole formulas before
   the basic rules split them, where the weights gave the split priority.
   Each reading of the supplied facts has its own two
   searches, so that the second is made only for a reading that missed
   something.  All the searches of a call take their long simplifications
   from its [budgets], and each may use some of them.  A simpset counts the
   uses of its Once and Ntimes rewrites, so the second search simplifies
   with [renewed ()] where the first may have used some up. *)
fun in_two_searches bounded budgets close (simpset, renewed) goal ctxt =
  let
    val missed = ref false
    fun search negations simpset goal ctxt =
      (clasimpLib.begin_search budgets;
       close {negations = negations, missed = missed, budgets = budgets,
              by_parts = bounded andalso negations, split_last = !missed}
         simpset goal ctxt)
  in
    search bounded simpset goal ctxt
    handle error as HOL_ERR _ =>
      if !missed then
        search (not bounded)
          (case renewed of SOME make => make () | NONE => simpset) goal ctxt
      else raise error
  end

fun singleton_replay store record =
  clasetReplay.REPLAY_TAC
    (clasetReplay.ground store
      (clasetReplay.append (clasetReplay.empty 1) record))

fun replay_records store records =
  Tactical.EVERY (map (singleton_replay store) records)

(* Safe search starts from a kernel goal without engine metavariables.
   Match-mode rules therefore produce a deterministic proof tree whose open
   leaves are genuine HOL goals.  Replay each local single-goal script and
   compose its child validations positionally. *)
fun safe_replay tree =
  let
    fun replay_goal id =
      let
        val goal = aesopTree.goal tree id
        val (norm_records, norm_store, norm_proved) =
          case #norm goal of
              aesopTree.Unnormalised =>
                ([], aesopTree.active_store goal, false)
            | aesopTree.Normalised {records, store, ...} =>
                (records, store, false)
            | aesopTree.NormProved {records, store} =>
                (records, store, true)
        val norm_tactic = replay_records norm_store norm_records
      in
        if norm_proved then
          norm_tactic
        else
          case aesopTree.child_rapps tree id of
              [] => norm_tactic
            | [rid] =>
                let
                  val rapp = aesopTree.rapp tree rid
                  val children = aesopTree.direct_children tree rid
                  val application =
                    replay_records (#store rapp) (#records rapp)
                  val descendants =
                    Tactical.THENL
                      (application, map replay_goal children)
                in
                  Tactical.THEN (norm_tactic, descendants)
                end
            | _ =>
                raise ERR "safe_replay"
                  "safe search committed more than one rule application"
      end
  in
    replay_goal (aesopTree.root tree)
  end

fun safe_raw function_name config claset simpset simp_controls goal ctxt =
  let
    val _ = check_config function_name config
    val source = rule_source ctxt NONE claset true false
      (aesopRule.simp_rule_with
         {simpset = simpset, controls = simp_controls, negations = true,
          anew = true, budgets = clasimpLib.whole_budgets (),
          whole = aesopRule.AtOnce, pieces = Lib.K [],
          spent = fn () => ()})
    val tree = initial_tree ctxt goal
  in
    case
      aesopSearch.safe_saturate_in ctxt
        {max_depth = #max_depth config, rules = source} tree
    of
        aesopSearch.SafeSaturated saturated =>
          safe_replay saturated goal ctxt
      | aesopSearch.SafeDepthLimit _ => Tactical.NO_TAC goal ctxt
      | aesopSearch.SafeNormalisationLimit _ => Tactical.NO_TAC goal ctxt
  end

fun changed tactic =
  NTactical.DETERM
    (NTactical.NCHANGED (NTactical.LIFT tactic))

fun aesop_marker theorem =
  case clasetLib.marker_of theorem of
      SOME {name="Norm",spec=SOME spec,
            payload=clasetLib.Theorem rule} => SOME (spec,rule)
    | SOME {name="Forward",spec=SOME spec,
            payload=clasetLib.Theorem rule} => SOME (spec,rule)
    | SOME {name="SForward",spec=SOME spec,
            payload=clasetLib.Theorem rule} => SOME (spec,rule)
    | _ => NONE

fun process_aesop_markers theorems claset =
  let
    fun process _ current rest [] = (current, List.rev rest)
      | process index current rest (theorem :: remaining) =
          case aesop_marker theorem of
              NONE =>
                process index current (theorem :: rest) remaining
            | SOME (spec, rule) =>
                let
                  val name =
                    clasetLib.fresh_rule_name
                      {prefix = "__aesop_marker_", from = index} current
                  val current' =
                    clasetLib.add_rule spec (name, rule) current
                in
                  process (index + 1) current' rest remaining
                end
  in
    process 0 claset [] theorems
  end

(* The claset and the simpset of a call, and how to make the simpset again
   if the call supplies a rewrite whose uses are counted. *)
fun extend_invocation
      {iff_prefix, simp_rules, iff_rules, claset, simpset = (base, _),
       context} =
  let
    fun extended () =
      clasimpLib.extend_invocation
        {iff_prefix = iff_prefix, simp_rules = simp_rules,
         iff_rules = iff_rules, claset = claset, simpset = base,
         context = context}
    val (invocation_cs, invocation_ss) = extended ()
    val renewed =
      if List.exists clasimpLib.is_bounded (simp_rules @ iff_rules) then
        SOME (fn () => #2 (extended ()))
      else NONE
  in
    (invocation_cs, (invocation_ss, renewed))
  end

fun process_args_with consumer
      body base_claset base_simpset =
  clasetLib.with_invocation_fact_env
    {iff_prefix="__aesop_iff_arg_",
     extra_markers=process_aesop_markers,
     consumer=consumer}
    (fn cs => fn simpset => fn controls => fn environment =>
      case simpset of
          SOME (ss, renewed) =>
            let
              (* Aesop's normalizer rewrites assumptions as well as the
                 target.  Propositional facts must remain there for safe
                 and forward rules; only equational views belong in this
                 phase.  Like the rewrites supplied
                 (clasimpLib.extend_invocation), the views withhold the
                 [clasimp_simp] rewrites they undo. *)
              val views =
                map #theorem
                  (clasetFacts.equational_views environment)
            in
              fn goal => fn ctxt =>
                let
                  val withhold =
                    clasimpLib.withhold_undone_clasimp_simps ctxt views
                in
                  body (null (clasetFacts.facts environment)) cs
                    (withhold ss,
                     Option.map (fn make => withhold o make) renewed)
                    (controls @ views) goal ctxt
                end
            end
        | NONE =>
            raise ERR "process_args" "simpset was not installed")
    base_claset
    (SOME {base=(base_simpset, NONE), extend=extend_invocation,
           steps=fn (ss, _) => clasimpLib.simpset_steps ss})

fun process_args body =
  process_args_with clasetLib.SearchFacts body
fun process_safe_args body =
  process_args_with clasetLib.SafeFacts (K body)

fun CS_AESOP_TAC config claset simpset goal ctxt =
  in_two_searches false (clasimpLib.whole_budgets ())
    (fn how => fn ss =>
      close_raw true (K Tactical.NO_TAC) "CS_AESOP_TAC" config how
        claset ss [])
    (simpset, NONE) goal ctxt

fun CS_AESOP_SAFE_TAC config claset simpset =
  changed (safe_raw "CS_AESOP_SAFE_TAC" config claset simpset [])

(* The invocation context is read inside the goal abstraction, as
   clasimpLib's entry points read theirs.  A tactic value bound before a
   declaration -- [val TAC = AESOP_TAC []] at the head of a script -- must
   still use the claset and the aesop simpset current where it is applied,
   not the ones current where it was bound. *)
fun AESOP_TAC theorems goal ctxt =
  let
    val budgets = if null theorems then clasimpLib.witness_budgets goal
                  else clasimpLib.whole_budgets ()
  in
    process_args
      (fn independent => fn claset => fn simpset => fn controls =>
        in_two_searches (List.exists clasimpLib.is_bounded controls) budgets
          (fn how => fn ss =>
            close_raw independent (clasimpLib.search_witness budgets claset)
              "AESOP_TAC" default_config how claset ss controls)
          simpset)
      (clasetLib.the_claset_of ctxt)
      (aesopData.aesop_ss_of ctxt)
      theorems goal ctxt
  end

fun AESOP_SAFE_TAC theorems goal ctxt =
  changed
      (process_safe_args
        (fn claset => fn (simpset, _) =>
          safe_raw "AESOP_SAFE_TAC" default_config claset simpset)
        (clasetLib.the_claset_of ctxt)
        (aesopData.aesop_ss_of ctxt)
        theorems) goal ctxt

fun augment_aesop {name, phase, tactic} =
  aesopRule.register_tactic_rule
    {name = name, phase = phase, tactic = tactic, index = NONE}

(* The registry holds tactic rules, so a prebuilt rule can enter it exactly
   when its action is a rendered tactic; the theorem-derived engine steps
   would need a rule-taking entry point of aesopRule's own.  A prebuilt
   rule already carries its retrieval index inside that tactic, so the
   registry entry adds none: an index here would only repeat the test the
   rule performs on itself. *)
fun augment_aesop_rule ({name, phase, apply, once} : rule) =
  case apply of
      aesopRule.RenderedTactic tactic =>
        if once then
          raise ERR "augment_aesop_rule"
            "a once-only rule cannot be registered as a tactic rule"
        else
          aesopRule.register_tactic_rule
            {name = name, phase = phase, tactic = tactic,
             index = NONE}
    | _ =>
        raise ERR "augment_aesop_rule"
          "only a rule whose action is a tactic can be registered"

val cases_rule_for = aesopRule.cases_rule_for

end
