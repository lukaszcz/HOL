structure aesopSearch :> aesopSearch =
struct

open Abbrev HolKernel

type cgoal = clasetGoal.cgoal
type store = clasetMeta.store
type tree = aesopTree.tree
type gid = aesopTree.gid

type aesop_config = {max_rapps : int, max_depth : int}
val default_config : aesop_config = {max_rapps = 200, max_depth = 30}

type rule_source =
  {mode : clasetUnify.mode, cgoal : cgoal, store : store} ->
  aesopRule.ruleset

datatype next_outcome =
    QueueEmpty of tree
  | ReadyForUnsafe of {goal : gid, tree : tree}
  | DepthLimit of {goal : gid, tree : tree}
  | NormalisationLimit of
      {goal : gid, tree : tree, iterations : int, rule : string}

datatype safe_outcome =
    SafeSaturated of tree
  | SafeDepthLimit of {goal : gid, tree : tree}
  | SafeNormalisationLimit of
      {goal : gid, tree : tree, iterations : int, rule : string}

datatype failure_reason =
    SearchExhausted
  | RappLimitReached
  | DepthLimitReached

datatype search_outcome =
    SearchProved of tree
  | SearchFailed of
      {tree : tree, safe_goals : unit -> (gid * cgoal) list,
       depth_limited : bool, reason : failure_reason}

datatype safe_phase =
    Committed of tree
  | Deferred of aesopTree.rapp_data list
  | CommitLimit of tree

exception SafeRappLimitReached of tree

datatype unsafe_candidate =
    Stored of aesopTree.rapp_data
  | Rule of aesopRule.rule

val ERR = mk_HOL_ERR "aesopSearch"
val postponed_percent = 90
val choice_percent = 1

fun charge NONE _ = ()
  | charge (SOME budget) kind = searchBudget.charge budget kind

(* The charger a search applies its rules with. *)
fun meter_of NONE = searchBudget.free_charger
  | meter_of (SOME budget) = searchBudget.charger budget

fun cgoal_string ({params, asl, w} : cgoal) =
  let
    val parameters =
      if null params then ""
      else
        "{" ^ String.concatWith ", " (map Parse.term_to_string params) ^
        "} "
    val assumptions =
      String.concatWith ", " (map Parse.term_to_string asl)
  in
    parameters ^ "[" ^ assumptions ^ "] ?- " ^ Parse.term_to_string w
  end

fun trace_goal level label (goal : aesopTree.goal) =
  traceUtil.trace level 3
    (fn () =>
      label ^ " goal " ^ Int.toString (#id goal) ^
      ", level=" ^ Int.toString (#level goal) ^
      ", priority=" ^ Real.toString (#prio goal) ^ ": " ^
      cgoal_string (aesopTree.active_cgoal goal))

fun application_data ({name, phase, ...} : aesopRule.rule)
      (records, next) forwarded : aesopTree.rapp_data =
  {rule = name, phase = phase, records = records, node = next,
   forwarded = forwarded}

(* The safe phase walks a rule's alternatives one at a time, so a rule that
   raises where the engine expects a sequence has to be read there as
   offering no further alternative.  Only the two exceptions the rule
   vocabulary uses to say "inapplicable" are read that way. *)
fun next_application alternatives =
  seq.cases alternatives
  handle HOL_ERR _ => NONE
       | Match => NONE

(* Engine and contextual steps charge the meter they are applied with;
   rendered tactics and multi-step rules are charged here before each
   alternative is forced, so a yield leaves the sequence at the same
   position. *)
fun charge_external_pull budget ({apply, ...} : aesopRule.rule) =
  case apply of
      aesopRule.EngineStep _ => ()
    | aesopRule.ContextualStep _ => ()
    | _ => charge budget searchBudget.Candidate

(* What a rule that only adds assumptions has added: they come before the
   parent's assumptions. *)
fun added_assumptions (parent : clasetGoal.cgoal) node =
  case clasetGoal.goals node of
      [{asl, ...}] =>
        List.take (asl, length asl - length (#asl parent))
    | _ => []

fun admissible_forward (goal : aesopTree.goal) (rule : aesopRule.rule) node =
  if not (#once rule) orelse null (clasetGoal.goals node) then SOME []
  else
    case List.filter
           (not o aesopRule.forward_duplicate
                    (clasetGoal.store node) (#forwarded goal))
           (added_assumptions (aesopTree.active_cgoal goal) node) of
        [] => NONE
      | added => SOME added

fun copies_in tree ids =
  List.foldl
    (fn (id, count) =>
      if Option.isSome (#copy_of (aesopTree.goal tree id)) then count + 1
      else count)
    0 ids

fun trace_install level (data : aesopTree.rapp_data)
    (result : {rapp : aesopTree.rid, goals : gid list, tree : tree}) =
  (traceUtil.trace level 2
     (fn () =>
       "installed " ^ #rule data ^ " below goal " ^
       Int.toString
       (#parent (aesopTree.rapp (#tree result) (#rapp result))) ^
       " with " ^ Int.toString (length (#goals result)) ^
       " child goal(s)");
   if not (traceUtil.enabled level 2) then ()
   else
     case copies_in (#tree result) (#goals result) of
         0 => ()
       | count =>
           traceUtil.trace level 2
             (fn () =>
               "copied " ^ Int.toString count ^
               " metavariable-coupled goal(s)"))

fun data_with_phase
      ({rule, records, node, forwarded, ...} : aesopTree.rapp_data)
      phase : aesopTree.rapp_data =
  {rule = rule, phase = phase, records = records, node = node,
   forwarded = forwarded}

fun install_committed level id data tree =
  let
    val installed = aesopTree.install_rapp id data tree
    val _ = trace_install level data installed
  in
    aesopTree.set_search_state id
      {safe_done = true, unsafe_cursor = [], postponed = []}
      (#tree installed)
  end

fun application_assigned goal node =
  clasetMeta.exists_new_binding
    {term = fn _ => true, ty = fn _ => true}
    (aesopTree.active_store goal) (clasetGoal.store node)

(* A forward rule neither consumes nor rewrites what it matched, and its
   alternatives are confluent: taking one leaves all the others available
   at the child goal, where the [once] duplicate filter offers exactly the
   conclusions not yet added.  Committing to the first admissible
   alternative therefore installs every alternative, one per safe step,
   along the single committed branch that the safe phase and its replay
   require -- where demanding determinism would silence the rule outright.
   For any other safe rule a second alternative is a genuine choice that
   the safe phase must not make, so such a rule applies only when it has
   exactly one. Tell the full search about the ambiguity on the second
   pull, without forcing any further alternatives. *)
fun safe_alternatives ctxt budget meter remember (rule : aesopRule.rule) node =
  (* Delayed, so that a rule which raises while producing its sequence at
     all is caught by the walk over that sequence. *)
  if #once rule then
    seq.delay (fn () => aesopTree.rule_results_in ctxt meter rule node)
  else if not (Option.isSome budget) then
    (* One pull decides uniqueness when the scan cannot yield. *)
    seq.delay
      (fn () =>
        case seq.cases (aesopTree.rule_results_in ctxt meter rule node) of
            NONE => seq.empty
          | SOME (result, rest) =>
              (case seq.cases rest of
                   NONE => seq.result result
                 | SOME _ => (remember rule result; seq.empty)))
  else
    let
      val remaining =
        ref (seq.delay (fn () =>
          aesopTree.rule_results_in ctxt meter rule node))
      val first = ref (NONE :
        (clasetReplay.step_record list * clasetGoal.node) option)
      val decided = ref (NONE :
        (clasetReplay.step_record list * clasetGoal.node)
          option option)
      fun finish answer =
        (decided := SOME answer;
         case answer of
             SOME result => seq.result result
           | NONE => seq.empty)
      fun unique () =
        case !decided of
            SOME answer =>
              (case answer of
                   SOME result => seq.result result
                 | NONE => seq.empty)
          | NONE =>
              ((charge_external_pull budget rule;
                case seq.cases (!remaining) of
                    NONE => finish (!first)
                  | SOME (result, rest) =>
                      (remaining := rest;
                       case !first of
                           NONE => (first := SOME result; unique ())
                         | SOME earlier =>
                             (remember rule earlier; finish NONE)))
               handle HOL_ERR _ => finish NONE
                    | Match => finish NONE)
    in
      seq.delay unique
    end

fun same_goal_context ctxt
      (previous : aesopTree.goal) (goal : aesopTree.goal) =
  #id previous = #id goal andalso
  Portable.pointer_eq
    (aesopTree.active_store previous,
     aesopTree.active_store goal) andalso
  (Portable.pointer_eq (aesopTree.active_cgoal previous,
                        aesopTree.active_cgoal goal) orelse
   clasetGoal.equal
     (aesopTree.child_node ctxt previous,
      aesopTree.child_node ctxt goal)) andalso
  (Portable.pointer_eq (#forwarded previous, #forwarded goal) orelse
   ListPair.allEq (fn (left, right) => Term.aconv left right)
     (#forwarded previous, #forwarded goal))

type safe_scan =
  {goal : aesopTree.goal,
   node : clasetGoal.node,
   resume_key : (int * aesopRule.rule list) option,
   remaining_rules : aesopRule.rule list ref,
   current :
     (aesopRule.rule *
      (clasetReplay.step_record list * clasetGoal.node) seq.seq)
       option ref,
   postponed : aesopTree.rapp_data list ref,
   choices : aesopRule.rule list ref}

(* A yielded goal goes back into the queue, so scans of equal-priority
   goals can remain suspended at the same time. *)
type safe_scan_cache =
  {scans : safe_scan Inttab.table ref, active : bool ref,
   recover : bool, pending : (gid * aesopRule.rule list) list ref,
   choosing : unit Inttab.table ref,
   retry : (unit -> tree option) option ref}

fun empty_safe_scan_cache recover : safe_scan_cache =
  {scans = ref Inttab.empty, active = ref false, recover = recover,
   pending = ref [], choosing = ref Inttab.empty, retry = ref NONE}

fun same_safe_rules (previous, rules) =
  let
    fun same (left : aesopRule.rule, right : aesopRule.rule) =
      #name left = #name right andalso #phase left = #phase right andalso
      #once left = #once right
  in
    Portable.pointer_eq (previous, rules) orelse
    ListPair.allEq same (previous, rules)
  end

fun new_safe_scan ctxt goal rules resume_key : safe_scan =
  {goal = goal, node = aesopTree.child_node ctxt goal,
   resume_key = resume_key, remaining_rules = ref rules,
   current = ref NONE,
   postponed = ref [], choices = ref []}

fun forget_safe_scan (cache : safe_scan_cache) id =
  (#scans cache := Inttab.delete_safe id (!(#scans cache));
   #active cache := false)

fun safe_pieces ctxt rules goal =
  let
    val node = clasetGoal.from_goal_in ctxt goal
    fun closes piece (rule : aesopRule.rule) =
      not (seq.null
             (aesopTree.rule_results_in ctxt searchBudget.free_charger rule
                (clasetGoal.from_goal_in ctxt piece)))
    fun is_open piece = not (List.exists (closes piece) (aesopRule.closers ()))
    fun scan [] = []
      | scan (rule :: rest) =
          if #phase (rule : aesopRule.rule) <> aesopRule.RSafe then
            scan rest
          else
            case next_application
                   (safe_alternatives ctxt NONE searchBudget.free_charger
                      (fn _ => fn _ => ()) rule node) of
                SOME ((_, next), _) =>
                  if aesopTree.changed node next then
                    if clasetGoal.goal_count next > 1 then
                      List.filter is_open (clasetGoal.render_goals next)
                    else []
                  else scan rest
              | NONE => scan rest
  in scan rules end

fun safe_phase ctxt level budget (cache : safe_scan_cache)
      max_rapps id rules tree =
  let
    val goal = aesopTree.goal tree id
    val scan =
      (* Only a charged scan can pause and reuse its remaining rules. *)
      case budget of
          NONE => new_safe_scan ctxt goal rules NONE
        | SOME _ =>
            let
              val generation = aesopRule.registry_generation ()
              fun matches
                    ({goal = previous,
                      resume_key = SOME (previous_generation, previous_rules),
                      ...} : safe_scan) =
                    previous_generation = generation andalso
                    same_goal_context ctxt previous goal andalso
                    same_safe_rules (previous_rules, rules)
                | matches _ = false
            in
              case Option.mapPartial (Option.filter matches)
                     (Inttab.lookup (!(#scans cache)) id) of
                  SOME saved => saved
                | NONE =>
                    let
                      val fresh =
                        new_safe_scan ctxt goal rules
                          (SOME (generation, rules))
                    in
                      #scans cache :=
                        Inttab.update (id, fresh) (!(#scans cache));
                      fresh
                    end
            end
    val node = #node scan
    val meter = meter_of budget
    val has_dependencies =
      not (aesopTree.dependencies_empty (#deps goal))
    (* The tree is fixed for the whole scan, so its budget is decided once
       rather than once per rule. *)
    val at_rapp_limit =
      case max_rapps of
          NONE => false
        | SOME limit => aesopTree.rapp_count tree >= limit

    (* Different assumptions can enable the same elimination or close
       with different witnesses. Keep the rule, not just its first two
       results. Retry eliminations only in Match mode, not the broader
       unifying search. Only when ordinary search runs out of work
       will the unsafe scan retry it, charging and resuming as usual
       and installing all its alternatives together. Do not immediately
       branch again on the same rule: that enumerates permutations of
       the remaining assumptions. A unique application at the child
       still commits as usual. *)
    fun remember ({name, apply, ...} : aesopRule.rule) ([record], _) =
          let
            val eligible =
              case (apply, clasetReplay.kind_of record) of
                  (aesopRule.ContextualStep _,
                   clasetReplay.RuleApplication {elim = true, ...}) =>
                    not has_dependencies
                | (aesopRule.EngineStep _,
                   clasetReplay.Assumption _) => true
                | (aesopRule.EngineStep _,
                   clasetReplay.Contradiction _) => true
                | _ => false
            fun repeated () =
              case #parent goal of
                  NONE => false
                | SOME rid => #rule (aesopTree.rapp tree rid) = name
          in
            if #recover cache andalso eligible andalso not (repeated ())
            then
              #choices scan :=
                {name = name, apply = apply, once = false,
                 phase = aesopRule.RUnsafe choice_percent} ::
                !(#choices scan)
            else ()
          end
      | remember _ _ = ()

    fun next_candidate () =
      case !(#current scan) of
          SOME (rule, alternatives) =>
            (case (if #once rule then
                     charge_external_pull budget rule else ();
                   next_application alternatives) of
                 NONE =>
                   (#current scan := NONE; next_candidate ())
               | SOME (result, remaining) =>
                   (#current scan := SOME (rule, remaining);
                    SOME (rule, result)))
        | NONE =>
            (case !(#remaining_rules scan) of
                 [] => NONE
               | rule :: rest =>
                   (#remaining_rules scan := rest;
                    if #phase rule = aesopRule.RSafe then
                      #current scan :=
                        SOME
                          (rule,
                           safe_alternatives ctxt budget meter remember
                             rule node)
                    else ();
                    next_candidate ()))

    fun search () =
      (#active cache := true;
       case next_candidate () of
           NONE =>
             let
               val postponed = List.rev (!(#postponed scan))
               val _ = forget_safe_scan cache id
               val _ =
                 case !(#choices scan) of
                     [] => ()
                   | choices =>
                       #pending cache :=
                         (id, List.rev choices) :: !(#pending cache)
             in
               Deferred postponed
             end
         | SOME (rule, result as (_, next)) =>
             if not (aesopTree.changed node next) then search ()
             else
               case admissible_forward goal rule next of
                   NONE => search ()
                 | SOME added =>
                     let val data = application_data rule result added
                     in
                       if has_dependencies andalso
                          application_assigned goal next
                       then
                         (#postponed scan :=
                            data :: !(#postponed scan);
                          search ())
                       else if at_rapp_limit then
                         (forget_safe_scan cache id;
                          CommitLimit tree)
                       else
                         (charge budget searchBudget.Application;
                          forget_safe_scan cache id;
                          Committed (install_committed level id data tree))
                     end)
  in
    search ()
  end

fun rule_input mode goal =
  {mode = mode, cgoal = aesopTree.active_cgoal goal,
   store = aesopTree.active_store goal}

fun selected_mode (goal : aesopTree.goal) =
  if aesopTree.dependencies_empty (#deps goal) then
    clasetUnify.Match
  else
    clasetUnify.Unify

(* Building a ruleset retrieves candidates for the conclusion and for every
   assumption, so a goal expansion shares the one build across the phases
   whose inputs coincide.  [source] is a function of that input record, and
   the three inputs differ: normalisation sees the goal before it is
   normalised and always matches, the safe phase sees it afterwards and
   unifies once the goal has dependencies, and the unsafe cursor always
   unifies.  Normalisation leaving the goal alone is exactly [iterations =
   0], and the safe phase then agrees with it whenever it too matches. *)
fun phase_rules source initial_rules initial_iterations goal mode =
  case (initial_iterations, mode, initial_rules) of
      (0, clasetUnify.Match, SOME rules) => rules
    | _ => source (rule_input mode goal)

fun unsafe_cursor_rules source (rules : aesopRule.ruleset) goal mode =
  #unsafe
    (if mode = clasetUnify.Unify then rules
     else source (rule_input clasetUnify.Unify goal))

fun next_safe_with ctxt level include_irrelevant pop_goal
      (config as {max_depth, max_rapps, rules = source,
                  budget, safe_cache : safe_scan_cache,
                  checkpoint_ready, checkpoint_progress}) tree =
  case pop_goal tree of
      (NONE, remaining) => QueueEmpty remaining
    | (SOME id, remaining) =>
        let
          val initial_goal = aesopTree.goal remaining id
          val _ = traceUtil.trace level 2
            (fn () => "expanding goal " ^ Int.toString id)
          val _ = trace_goal level "candidate" initial_goal
        in
          if #level initial_goal >= max_depth then
            DepthLimit {goal = id, tree = remaining}
          else if Inttab.defined (!(#choosing safe_cache)) id then
            (* Reopened cursors are normalised and complete. In particular
               do not repeat a charged source lookup on each resumption. *)
            ReadyForUnsafe {goal = id, tree = remaining}
          else
            let
              (* A normalised goal has no normalisation work left, so an
                 unbudgeted search builds no rules for it here.  A
                 budgeted search builds them anyway, as [source] charges
                 for the candidate lookup. *)
              val initial_rules =
                if not (Option.isSome budget) andalso
                   aesopTree.is_normalised initial_goal then NONE
                else SOME (source (rule_input clasetUnify.Match initial_goal))
              val norm_rules =
                case initial_rules of
                    NONE => []
                  | SOME rules => #norm rules
            in
              case
                aesopNorm.normalise_in ctxt (meter_of budget)
                  {max_depth = max_depth, rules = norm_rules}
                  id remaining
              of
                  aesopNorm.IterationLimit
                    {tree = limited, iterations, rule} =>
                      NormalisationLimit
                        {goal = id, tree = limited,
                         iterations = iterations, rule = rule}
                | aesopNorm.Complete {tree = normalised, iterations} =>
                    let val goal = aesopTree.goal normalised id
                    in
                      if
                        #state goal <> aesopTree.Unknown orelse
                        (* The queue already checked the ancestry. With
                           no rewrite, normalisation only records that
                           the goal is ready and may exhaust it. *)
                        (iterations <> 0 andalso
                         not include_irrelevant andalso
                         aesopTree.goal_irrelevant normalised id)
                      then
                        next_safe_with ctxt level include_irrelevant pop_goal
                          config normalised
                      else if #safe_done goal then
                        ReadyForUnsafe {goal = id, tree = normalised}
                      else
                        let
                          val mode = selected_mode goal
                          val rules =
                            phase_rules source initial_rules iterations
                              goal mode
                          val safe = aesopRule.safe_rules (#safe rules)
                          val _ = checkpoint_ready id normalised
                        in
                          case safe_phase ctxt level budget safe_cache
                            max_rapps id safe
                            normalised of
                              Committed installed =>
                                (checkpoint_progress installed;
                                 next_safe_with ctxt level include_irrelevant
                                   pop_goal config installed)
                            | CommitLimit limited =>
                                raise SafeRappLimitReached limited
                            | Deferred postponed =>
                                ReadyForUnsafe
                                  {goal = id,
                                   tree =
                                     aesopTree.set_search_state id
                                       {safe_done = true,
                                        unsafe_cursor =
                                          unsafe_cursor_rules source
                                            rules goal mode,
                                        postponed = postponed}
                                       normalised}
                        end
                    end
            end
        end

fun next_safe_including_irrelevant ctxt level {max_depth, rules} tree =
  next_safe_with ctxt level true aesopTree.pop_goal_including_irrelevant
    {max_rapps = NONE, max_depth = max_depth, rules = rules,
     budget = NONE, safe_cache = empty_safe_scan_cache false,
     checkpoint_ready = fn _ => fn _ => (),
     checkpoint_progress = fn _ => ()}
    tree

fun safe_saturate_in ctxt config tree =
  let
    val level = traceUtil.level_of aesopData.tracer ctxt
    fun saturate current =
      case next_safe_including_irrelevant ctxt level config current of
          QueueEmpty saturated => SafeSaturated saturated
        | ReadyForUnsafe {tree = remaining, ...} =>
            saturate remaining
        | DepthLimit result => SafeDepthLimit result
        | NormalisationLimit result =>
            SafeNormalisationLimit result
  in
    saturate tree
  end

fun safe_frontier tree =
  let
    (* Leaves may share long parent paths. Cache only the ancestors
       reached in this report, using the application's actual parent. *)
    val ancestors = ref (Redblackmap.mkDict Int.compare)
    fun remember proved [] = proved
      | remember proved pending =
          (ancestors :=
             List.foldl
               (fn (id, table) => Redblackmap.insert (table, id, proved))
               (!ancestors) pending;
           proved)
    fun proved_ancestor (goal : aesopTree.goal) pending =
      case #parent goal of
          NONE => remember false pending
        | SOME parent =>
            let
              val parent_id = #parent (aesopTree.rapp tree parent)
              val parent_goal = aesopTree.goal tree parent_id
            in
              if #state (aesopTree.cluster tree (#cluster goal)) =
                   aesopTree.Proved orelse
                 #state parent_goal = aesopTree.Proved
              then remember true pending
              else
                case Redblackmap.peek (!ancestors, parent_id) of
                    SOME proved => remember proved pending
                  | NONE => proved_ancestor parent_goal (parent_id :: pending)
            end
    fun frontier_goal (goal : aesopTree.goal) =
      #safe_done goal andalso
      not (aesopTree.has_child_rapps tree (#id goal)) andalso
      (case #norm goal of
           aesopTree.NormProved _ => false
         | _ => not (proved_ancestor goal []))
  in
    List.mapPartial
      (fn goal =>
        if frontier_goal goal then
          SOME (#id goal,
                aesopTree.cgoal_under (aesopTree.active_store goal)
                  (aesopTree.active_cgoal goal))
        else NONE)
      (aesopTree.goals tree)
  end

fun choose_unsafe (goal : aesopTree.goal) =
  case (#unsafe_cursor goal, #postponed goal) of
      ([], []) => NONE
    | ([], stored :: postponed) =>
        SOME
          (Stored stored, [], postponed)
    | (rule :: unsafe, []) =>
        SOME
          (Rule rule, unsafe, [])
    | (rule :: unsafe, stored :: postponed) =>
        if aesopRule.unsafe_percent rule >= postponed_percent then
          SOME
            (Rule rule, unsafe, stored :: postponed)
        else
          SOME
            (Stored stored, rule :: unsafe, postponed)

type unsafe_scan =
  {goal : aesopTree.goal,
   rule : aesopRule.rule,
   node : clasetGoal.node,
   registry_generation : int,
   remaining : (clasetReplay.step_record list * clasetGoal.node)
     seq.seq ref,
   reversed : aesopTree.rapp_data list ref, collected : int ref}

type scan_cache =
  {scans : unsafe_scan Inttab.table ref, active : unsafe_scan option ref}

fun empty_scan_cache () : scan_cache =
  {scans = ref Inttab.empty, active = ref NONE}

fun new_unsafe_scan ctxt meter generation goal rule : unsafe_scan =
  let
    val node = aesopTree.child_node ctxt goal
  in
    {goal = goal, rule = rule, node = node,
     registry_generation = generation,
     remaining =
       ref (seq.delay (fn () =>
         aesopTree.rule_results_in ctxt meter rule node)),
     reversed = ref [], collected = ref 0}
  end

fun finish_unsafe_scan budget room
      ({goal, rule, node, remaining, reversed, collected, ...} : unsafe_scan) =
  let
    fun prepare (result as (_, next)) =
      if not (aesopTree.changed node next) then NONE
      else
        Option.map (application_data rule result)
          (admissible_forward goal rule next)
    (* Elimination steps charge their own majors. The closers have no
       meter, so pay for each pull of a recovered closer here. Stop as
       soon as the batch cannot fit, keeping one excess application as
       evidence for the ordinary all-or-nothing cap check. *)
    fun pull () =
      case (room, #apply rule) of
          (SOME _, aesopRule.EngineStep _) =>
            charge budget searchBudget.Candidate
        | _ => charge_external_pull budget rule
    fun over NONE = false
      | over (SOME n) = !collected > n
    fun scan () =
      if over room then List.rev (!reversed)
      else
        case (pull (); next_application (!remaining)) of
            NONE => List.rev (!reversed)
          | SOME (result, rest) =>
              (remaining := rest;
               (case prepare result of
                    NONE => ()
                  | SOME data =>
                      (reversed := data :: !reversed;
                       collected := !collected + 1));
               scan ())
  in
    scan ()
  end

fun forget_unsafe_scan (cache : scan_cache) id =
  (#scans cache := Inttab.delete_safe id (!(#scans cache));
   #active cache := NONE)

fun resumable_unsafe_applications ctxt budget room
      (cache : scan_cache) goal rule =
  let
    val generation = aesopRule.registry_generation ()
    (* Restarted rule assembly makes a fresh closure, so pointer identity
       does not identify it.  The store, rendered node and tactic-registry
       generation identify a resumable rule scan. *)
    fun matches
          ({goal = previous_goal, rule = previous_rule,
            registry_generation = previous_generation, ...} :
           unsafe_scan) =
      same_goal_context ctxt previous_goal goal andalso
      previous_generation = generation andalso
      #name previous_rule = #name rule andalso
      #phase previous_rule = #phase rule andalso
      #once previous_rule = #once rule
    val scan =
      case Option.mapPartial (Option.filter matches)
             (Inttab.lookup (!(#scans cache)) (#id goal)) of
          SOME saved => saved
        | NONE =>
            let
              val fresh =
                new_unsafe_scan ctxt (meter_of budget) generation goal rule
            in
              #scans cache :=
                Inttab.update (#id goal, fresh) (!(#scans cache));
              fresh
            end
    val _ = #active cache := SOME scan
    val offered = finish_unsafe_scan budget room scan
    val _ = forget_unsafe_scan cache (#id goal)
  in
    offered
  end
  handle HOL_ERR _ => (forget_unsafe_scan cache (#id goal); [])
       | Match => (forget_unsafe_scan cache (#id goal); [])

fun unsafe_applications ctxt budget room cache goal rule =
  case budget of
      NONE =>
        (finish_unsafe_scan NONE room
           (new_unsafe_scan ctxt searchBudget.free_charger
              (aesopRule.registry_generation ()) goal rule)
         handle HOL_ERR _ => []
              | Match => [])
    | SOME _ =>
        resumable_unsafe_applications ctxt budget room cache goal rule

fun stored_application data =
  [data_with_phase data (aesopRule.RUnsafe postponed_percent)]

fun install_alternatives level budget id data tree =
  let
    fun install (application, current) =
      let
        val _ = charge budget searchBudget.Application
        val result = aesopTree.install_rapp id application current
        val _ = trace_install level application result
      in
        #tree result
      end
  in
    List.foldl install tree data
  end

datatype unsafe_outcome =
    UnsafeContinue of tree
  | UnsafeRappSkipped of tree

datatype bounded_safe_outcome =
    BoundedSafe of next_outcome
  | BoundedSafeRappLimit of tree

fun bounded_safe_phase ctxt level budget safe_cache
      checkpoint_ready checkpoint_progress
      max_rapps max_depth rules tree =
  BoundedSafe
    (next_safe_with ctxt level false aesopTree.pop_goal
      {max_depth = max_depth, max_rapps = SOME max_rapps,
       rules = rules, budget = budget,
       safe_cache = safe_cache,
       checkpoint_ready = checkpoint_ready,
       checkpoint_progress = checkpoint_progress} tree)
  handle SafeRappLimitReached limited =>
    BoundedSafeRappLimit limited

(* Whether [holds] is true of a goal from which other rules than the late
   rule [name] made the goal [id]. *)
fun made_before_late name holds tree id =
  case #parent (aesopTree.goal tree id) of
      NONE => false
    | SOME rid =>
        let val {rule, parent, ...} = aesopTree.rapp tree rid
        in
          rule <> name andalso
          (holds parent orelse made_before_late name holds tree parent)
        end

fun waits_for name tree id =
  List.exists (fn rule : aesopRule.rule => #name rule = name)
    (#unsafe_cursor (aesopTree.goal tree id))

(* A goal waits longest for a late rule while an earlier goal of its branch
   still waits for it.  What is left there gets the rules that made the
   branch as well, and the late rule would mostly do the same work in
   both. *)
val repeated_late_percent = 1

fun left_before_late name tree =
  made_before_late name (waits_for name tree) tree

(* The goal [id] has had the late rule [name] and is still open.  The goals
   that other rules made of it need not wait for it any longer: the rule
   may well close one of them, where here it left hundreds of goals. *)
fun wait_no_longer name percent id tree =
  let
    fun is_due ({name = other, phase = aesopRule.RDue _, ...}
                 : aesopRule.rule) = other = name
      | is_due _ = false
    fun is_left (goal : aesopTree.goal) =
      #state goal = aesopTree.Unknown andalso
      List.exists is_due (#unsafe_cursor goal) andalso
      made_before_late name (fn earlier => earlier = id) tree (#id goal)
      andalso not (left_before_late name tree (#id goal))
  in
    List.foldl
      (fn (goal : aesopTree.goal, tree) =>
        if is_left goal then
          aesopTree.enqueue_goal_at percent (#id goal) tree
        else tree)
      tree (aesopTree.goals tree)
  end

(* Even a very low priority can preempt an ordinary proof, spending
   the last applications before a long branch is finished. Wait for
   the queue to drain instead. Never replace an ordinary cursor: a goal
   set aside as irrelevant can still have work on it. Reopening a stuck
   goal may also bring such siblings back into play, so queue all open
   work again and let the usual relevance check decide what to pursue.
   Only these newly supplied cursors are subject to the width test. *)
fun retry_choices budget
      ({pending, choosing, retry, ...} : safe_scan_cache) tree =
  let
    fun drained (goal : aesopTree.goal) =
      #safe_done goal andalso null (#unsafe_cursor goal) andalso
      null (#postponed goal)
    fun exhausted (id, _) = drained (aesopTree.goal tree id)
    fun reopen ((id, choices), current) =
      (choosing := Inttab.update (id, ()) (!choosing);
       aesopTree.set_search_state id
         {safe_done = true, unsafe_cursor = choices, postponed = []}
         current)
    fun enqueue (goal : aesopTree.goal, current) =
      if #state goal <> aesopTree.Unknown orelse drained goal then current
      else if Inttab.defined (!choosing) (#id goal) then
        aesopTree.enqueue_goal_at choice_percent (#id goal) current
      else aesopTree.enqueue_goal (#id goal) current
    (* Pay once per pending entry inspected, and once per goal before
       materialising the list. A yield leaves the tree unchanged and
       retains the first unpaid operation, even under one-unit slices. *)
    fun pay resume =
      charge budget searchBudget.Candidate
      handle exn as searchBudget.LimitReached _ =>
        (retry := SOME resume; raise exn)
    fun fund 0 ready waiting =
          let val next = List.foldl reopen tree (List.rev ready)
          in
            pending := List.rev waiting;
            SOME (List.foldl enqueue next (aesopTree.goals next))
          end
      | fund n ready waiting =
          (pay (fn () => fund n ready waiting);
           fund (n - 1) ready waiting)
    fun scan [] [] _ = NONE
      | scan [] ready waiting =
          fund (if isSome budget then aesopTree.goal_count tree else 0)
            ready waiting
      | scan (items as item :: rest) ready waiting =
          (pay (fn () => scan items ready waiting);
           if exhausted item then scan rest (item :: ready) waiting
           else scan rest ready (item :: waiting))
  in
    case !retry of
        SOME resume => (retry := NONE; resume ())
      | NONE => scan (!pending) [] []
  end

(* Each of n competing eliminations may face the n - 1 other matches
   again. And for a split, simplification can expand the whole product
   of cases in each alternative. Only try the batch when both estimates
   fit the search limit. Divide the allowance rather than multiply the
   case counts. This is an admission heuristic, not a meter charge. *)
fun wide_choice max_rapps needed candidate offered =
  case (candidate, offered) of
      (Rule {apply = aesopRule.ContextualStep _, ...},
       ({records = [record], ...} : aesopTree.rapp_data) :: _) =>
        let
          fun reserve ({node, ...} : aesopTree.rapp_data, left) =
            left div Int.max (1, clasetGoal.goal_count node)
        in
          needed > 1 andalso
          (case clasetReplay.kind_of record of
               clasetReplay.RuleApplication {elim = true, ...} =>
                 let val share = max_rapps div needed
                 in
                   needed - 1 > share orelse
                   List.foldl reserve share offered = 0
                 end
             | _ => false)
        end
    | _ => false

(* A choice of witness may copy a whole cluster of dependent goals.
   When the product is too wide, admit the batch only if a binding
   also matches an assumption at a sibling. This is a hint, not a
   proof: install every alternative together and replay as usual. The
   session has its own meter and does not make this extra inspection. *)
fun wide_copies tree (goal : aesopTree.goal) max_rapps needed offered =
  let
    fun linked id =
      if id = #id goal then false
      else
        let
          val sibling = aesopTree.goal tree id
          fun compatible () =
            let
              val {asl,w,...} = aesopTree.active_cgoal sibling
              val known = HOLset.addList (Term.empty_tmset,asl)
              fun meets ({node,...} : aesopTree.rapp_data) =
                HOLset.member (known,
                  clasetMeta.instantiate (clasetGoal.store node) w)
            in List.exists meets offered end
        in
          case #norm sibling of
              aesopTree.NormProved _ => true
            | _ => compatible ()
        end
  in
    needed > 1 andalso needed - 1 > max_rapps div needed andalso
    isSome (#parent goal) andalso
    (case #goals (aesopTree.cluster tree (#cluster goal)) of
         ids as _ :: _ :: _ => not (List.exists linked ids)
       | _ => false)
  end

fun unsafe_phase ctxt level budget cache choosing
    (config as {max_rapps, ...} : aesop_config) id tree =
  let
    val goal = aesopTree.goal tree id
    val room =
      if choosing then SOME (max_rapps - aesopTree.rapp_count tree)
      else NONE
  in
    if Option.getOpt (room, 1) <= 0 then
      UnsafeRappSkipped (aesopTree.exhaust_goal id tree)
    else case choose_unsafe goal of
        NONE =>
          (* ReadyForUnsafe already marks the normalised goal safe-done. *)
          UnsafeContinue tree
      | SOME (Rule (rule as {name, phase = aesopRule.RLate percent, apply,
                             once}), unsafe, postponed) =>
          let
            fun left rules =
              aesopTree.set_search_state id
                {safe_done = #safe_done goal, unsafe_cursor = rules,
                 postponed = postponed} tree
            val due =
              {name = name, phase = aesopRule.RDue percent, apply = apply,
               once = once}
          in
            if aesopTree.rule_is_for rule (aesopTree.child_node ctxt goal) then
              UnsafeContinue
                (aesopTree.enqueue_goal_at
                   (if left_before_late name tree id then
                      repeated_late_percent
                    else percent)
                   id (left (due :: unsafe)))
            else unsafe_phase ctxt level budget cache choosing
                   config id (left unsafe)
          end
      | SOME (candidate, unsafe, postponed) =>
          let
            val (name, offered) =
              case candidate of
                  Stored data =>
                    (#rule data ^ " (postponed)",
                     stored_application data)
                | Rule rule =>
                    (#name rule,
                     unsafe_applications ctxt budget room cache goal rule)
            val needed = length offered
            val _ =
              traceUtil.trace level 2
                (fn () =>
                  "unsafe rule " ^ name ^ " produced " ^
                  (if needed > Option.getOpt (room, needed) then "at least "
                   else "") ^ Int.toString needed ^ " rapp(s)")
            (* The cap is global and the tree only grows, so a rule whose
               alternatives do not all fit now never fits later either.
               Installing a prefix of them would make the search silently
               incomplete in a way that depends on their order, so the rule
               is skipped here as inapplicable and the next candidate is
               tried.  The skip is reported, and the search blames the cap
               only if no rule closes the goal. *)
            val skipped =
              needed > 0 andalso
              needed > max_rapps - aesopTree.rapp_count tree
            val _ =
              if not skipped then ()
              else
                traceUtil.trace level 2
                  (fn () =>
                    "unsafe rule " ^ name ^ " skipped: its " ^
                    Int.toString needed ^ " rapp(s) exceed the limit of " ^
                    Int.toString max_rapps)
            val wide =
              choosing andalso not skipped andalso
              (wide_choice max_rapps needed candidate offered orelse
               (case (budget,candidate) of
                    (NONE,Rule {apply=aesopRule.EngineStep _,...}) =>
                      wide_copies tree goal max_rapps needed offered
                  | _ => false))
            val _ =
              if wide then
                traceUtil.trace level 2
                  (fn () => "skipped wide choice of assumptions for " ^ name)
              else ()
            val applications = if skipped orelse wide then [] else offered
            val extended =
              install_alternatives level budget id applications tree
            val installed =
              aesopTree.set_search_state id
                {safe_done = #safe_done goal,
                 unsafe_cursor = unsafe, postponed = postponed}
                extended
            val is_open =
              #state (aesopTree.goal installed id) = aesopTree.Unknown
            val released =
              case candidate of
                  Rule {phase = aesopRule.RDue percent, name = late, ...} =>
                    if is_open then
                      wait_no_longer late percent id installed
                    else installed
                | _ => installed
            val queued =
              if is_open andalso
                 (not (null unsafe) orelse not (null postponed))
              then aesopTree.enqueue_goal id released
              else released
          in
            if skipped then UnsafeRappSkipped queued
            else UnsafeContinue queued
          end
  end

fun safe_completion ctxt level budget {max_depth, rules} tree =
  let
    val safe_cache = empty_safe_scan_cache false
    fun complete current =
      case
        next_safe_with ctxt level true aesopTree.pop_goal_including_irrelevant
          {max_depth = max_depth, max_rapps = NONE,
           rules = rules, budget = budget,
           safe_cache = safe_cache,
           checkpoint_ready = fn _ => fn _ => (),
           checkpoint_progress = fn _ => ()}
          current
      of
          QueueEmpty saturated => saturated
        | ReadyForUnsafe {tree = remaining, ...} =>
            complete remaining
        | DepthLimit {goal, tree = limited} =>
            complete (aesopTree.exhaust_goal goal limited)
        | NormalisationLimit {goal, tree = limited, ...} =>
            complete (aesopTree.exhaust_goal goal limited)
  in
    complete tree
  end

fun reason_string SearchExhausted = "search exhausted"
  | reason_string RappLimitReached = "rapp limit reached"
  | reason_string DepthLimitReached = "depth limit reached"

(* The frontier is a whole second search, so do not force the thunk unless
   the trace that consumes it will actually print. *)
fun report_failure level reason frontier =
  if not (traceUtil.enabled level 1) then ()
  else
    let
      val safe_goals = frontier ()
    in
      traceUtil.trace level 1
        (fn () =>
          reason_string reason ^ "; " ^
          Int.toString (length safe_goals) ^ " safe goal(s)");
      List.app
        (fn (id, cgoal) =>
          traceUtil.trace level 1
            (fn () =>
              "safe goal " ^ Int.toString id ^ ": " ^
              cgoal_string cgoal))
        safe_goals
    end

type search_checkpoint =
  {tree : tree, depth_limited : bool, rapp_limited : bool}

type budget_session =
  {context : Context.t,
   budget : searchBudget.budget,
   config : aesop_config,
   rules : rule_source,
   registry_generation : int ref,
   initial : tree,
   checkpoint : search_checkpoint ref,
   cache : scan_cache,
   safe_cache : safe_scan_cache,
   finished : search_outcome option ref,
   terminal : bool ref}

datatype resume_outcome =
    ResumedFinished of search_outcome
  | ResumedYielded of
      {kind : searchBudget.kind, usage : searchBudget.usage,
       session : budget_session}
  | ResumedLimitReached of
      {kind : searchBudget.kind, usage : searchBudget.usage}

fun search_core_with permit ctxt budget
      (config as {max_rapps, max_depth} : aesop_config)
      rules initial checkpoint cache safe_cache =
  if max_rapps < 0 then
    raise ERR "search" "max_rapps must not be negative"
  else if max_depth < 0 then
    raise ERR "search" "max_depth must not be negative"
  else
    let
      (* The trace level is read from the context the search runs in, so
         trace_tac sets it for a proof and the search reads no ambient
         flag. *)
      val level = traceUtil.level_of aesopData.tracer ctxt
      (* [initial], not [tree]: the report is deliberately the safe-only
         frontier of the original goal, unpolluted by unsafe rapps and
         exhausted branches. *)
      fun failed {depth_limited, rapp_limited = _} reason tree =
        let
          fun frontier () =
            safe_frontier
              (safe_completion ctxt level budget
                 {max_depth = max_depth, rules = rules}
                 initial)
          (* A budgeted search runs the failure report's second search
             before returning, so the budget accounts for it; an
             unbudgeted one leaves it lazy. *)
          val safe_goals =
            case budget of
                NONE => frontier
              | SOME _ =>
                  let val cached = frontier ()
                  in fn () => cached end
          val _ = report_failure level reason safe_goals
        in
          SearchFailed
            {tree = tree, safe_goals = safe_goals,
             depth_limited = depth_limited, reason = reason}
        end

      (* An exhausted search that had to step around a limit did not
         exhaust the rules.  The rapp cap bounds the whole search where the
         depth limit bounds one branch, so it is reported first. *)
      fun exhausted_reason {depth_limited, rapp_limited} =
        if rapp_limited then RappLimitReached
        else if depth_limited then DepthLimitReached
        else SearchExhausted

      fun save {depth_limited, rapp_limited} tree =
        case budget of
            NONE => ()
          | SOME _ =>
              checkpoint :=
                {tree = tree, depth_limited = depth_limited,
                 rapp_limited = rapp_limited}

      fun save_queued limits id tree =
        case budget of
            NONE => ()
          | SOME _ => save limits (aesopTree.enqueue_goal id tree)

      fun retry limited tree =
        if null (!(#pending safe_cache)) orelse not (permit limited) then NONE
        else retry_choices budget safe_cache tree

      fun loop (limits as {depth_limited, rapp_limited}) tree =
        let val _ = save limits tree
        in
        if
          #state (aesopTree.goal tree (aesopTree.root tree)) =
          aesopTree.Proved
        then
          (traceUtil.trace level 1
             (fn () =>
               "search proved the root with " ^
               Int.toString (aesopTree.rapp_count tree) ^
               " rapp(s)");
           SearchProved tree)
        else
          case
            bounded_safe_phase ctxt level budget safe_cache
              (save_queued limits)
              (save limits)
              max_rapps max_depth rules tree
          of
              BoundedSafeRappLimit limited =>
                failed limits RappLimitReached limited
            | BoundedSafe (QueueEmpty exhausted) =>
                if
                  #state
                    (aesopTree.goal exhausted
                      (aesopTree.root exhausted)) =
                  aesopTree.Proved
                then loop limits exhausted
                else
                  (save limits exhausted;
                   case retry depth_limited exhausted of
                       NONE =>
                         failed limits (exhausted_reason limits) exhausted
                     | SOME next => loop limits next)
            | BoundedSafe (DepthLimit {goal, tree = limited}) =>
                (traceUtil.trace level 2
                   (fn () =>
                     "depth limit stopped goal " ^
                     Int.toString goal);
                 loop {depth_limited = true, rapp_limited = rapp_limited}
                   (aesopTree.exhaust_goal goal limited))
            | BoundedSafe
                (NormalisationLimit
                  {goal, tree = limited, iterations, rule}) =>
                (traceUtil.trace level 2
                   (fn () =>
                     "normalisation limit stopped goal " ^
                     Int.toString goal ^ " after " ^
                     Int.toString iterations ^
                     " iteration(s), next rule " ^ rule);
                 loop {depth_limited = true, rapp_limited = rapp_limited}
                   (aesopTree.exhaust_goal goal limited))
            | BoundedSafe (ReadyForUnsafe {goal, tree = ready}) =>
                let
                  (* The ready goal has been popped.  A suspended scan
                     resumes from this same goal/rule generation. *)
                  val _ = save_queued limits goal ready
                in
                  case unsafe_phase ctxt level budget cache
                         (Inttab.defined (!(#choosing safe_cache)) goal)
                         config goal ready of
                      UnsafeContinue next => loop limits next
                    | UnsafeRappSkipped next =>
                        loop
                          {depth_limited = depth_limited,
                           rapp_limited = true}
                          next
                end
        end
      (* Rule applications are the engine's unit of work; charge the shared
         meter with the count the finished tree carries. *)
      fun charge tree =
        searchWork.note_rule_applications (aesopTree.rapp_count tree)
      val {tree = starting, depth_limited, rapp_limited} = !checkpoint
      val outcome =
        loop
          {depth_limited = depth_limited,
           rapp_limited = rapp_limited} starting
      val _ =
        case outcome of
            SearchProved tree => charge tree
          | SearchFailed {tree, ...} => charge tree
    in
      outcome
    end

fun search_core recover permit ctxt budget config rules initial =
  search_core_with permit ctxt budget config rules initial
    (ref
      {tree = initial, depth_limited = false,
       rapp_limited = false})
    (empty_scan_cache ()) (empty_safe_scan_cache recover)

fun search_in ctxt config rules initial =
  search_core false (K false) ctxt NONE config rules initial

fun search_choices_in permit ctxt config rules initial =
  search_core true permit ctxt NONE config rules initial

fun new_session recover ctxt budget config make_rules initial :
      budget_session =
  {context = ctxt, budget = budget, config = config,
   rules = make_rules budget,
   registry_generation = ref (aesopRule.registry_generation ()),
   initial = initial,
   checkpoint =
     ref
       {tree = initial, depth_limited = false,
        rapp_limited = false},
   cache = empty_scan_cache (),
   safe_cache = empty_safe_scan_cache recover,
   finished = ref NONE,
   terminal = ref false}

val new_budget_session_in = new_session false
val new_choice_session_in = new_session true

fun new_budget_session budget config make_rules initial =
  new_budget_session_in (Context.snapshot ()) budget config
    make_rules initial

fun resume_budget_session
      (session as {context, budget, config, rules, initial,
                   registry_generation,
                   checkpoint, cache, safe_cache,
                   finished, terminal} : budget_session) =
  (if !terminal then
     raise ERR "resume_budget_session"
       "a terminal work limit cannot be resumed"
   else case !finished of
       SOME outcome => ResumedFinished outcome
     | NONE =>
         let
           val level = traceUtil.level_of aesopData.tracer context
           val current_generation =
             aesopRule.registry_generation ()
           val _ =
             if current_generation = !registry_generation then ()
             else
               (* Tree cursors also hold rules, so invalidate the whole
                  search state.  Keep the budget: repeated work is charged
                  rather than silently reset after a registry change. *)
               (registry_generation := current_generation;
                checkpoint :=
                  {tree = initial, depth_limited = false,
                   rapp_limited = false};
                #scans cache := Inttab.empty;
                #scans safe_cache := Inttab.empty;
                #retry safe_cache := NONE;
                #pending safe_cache := [];
                #choosing safe_cache := Inttab.empty;
                traceUtil.trace level 2
                  (fn () =>
                    "registered tactic rules changed; " ^
                    "restarting budgeted search"))
           val _ = #active cache := NONE
           val _ = #active safe_cache := false
           val outcome =
             search_core_with (K true) context (SOME budget) config rules
               initial checkpoint cache safe_cache
           val _ = finished := SOME outcome
         in
           ResumedFinished outcome
         end)
  handle searchBudget.LimitReached (kind, usage) =>
    if kind = searchBudget.Candidate andalso
       (Option.isSome (!(#active cache)) orelse
        isSome (!(#retry safe_cache)) orelse !(#active safe_cache))
    then
      ResumedYielded
        {kind = kind, usage = usage, session = session}
    else
      (terminal := true;
       ResumedLimitReached {kind = kind, usage = usage})

fun selected_goal selection original =
  case Redblackmap.peek (selection, original) of
      SOME actual => actual
    | NONE =>
        raise ERR "extract"
          ("winning forest has no proof of goal " ^
           Int.toString original)

fun selected_rapp rapp_selection actual =
  case Redblackmap.peek (rapp_selection, actual) of
      SOME rid => rid
    | NONE =>
        raise ERR "extract"
          ("winning forest has no application for goal " ^
           Int.toString actual)

fun append_records records script =
  List.foldl
    (fn (record, current) =>
      if clasetReplay.target_of record = 1 then
        clasetReplay.append current record
      else
        raise ERR "extract"
          "a recorded single-goal action does not target position 1")
    script records

fun extract tree =
  let
    val (selection, rapp_selection, final_stores) =
      case aesopTree.winning_forest tree of
          SOME forest => forest
        | NONE => raise ERR "extract" "no compatible proof of the root"
    val root = aesopTree.root tree
    val root_store = #store (aesopTree.goal tree root)
    val covering_store =
      clasetMeta.absorb
        {base = root_store, extensions = final_stores}

    fun linearise original ancestors script =
      let
        val actual = selected_goal selection original
        val _ =
          if Lib.mem actual ancestors then
            raise ERR "extract" "cycle in the winning forest"
          else ()
        val current = aesopTree.goal tree actual
        val with_norm =
          case #norm current of
              aesopTree.Unnormalised => script
            | aesopTree.Normalised {records, ...} =>
                append_records records script
            | aesopTree.NormProved {records, ...} =>
                append_records records script
      in
        case #norm current of
            aesopTree.NormProved _ => with_norm
          | _ =>
              let
                val rid = selected_rapp rapp_selection actual
                val application = aesopTree.rapp tree rid
                val with_application =
                  append_records (#records application) with_norm
              in
                List.foldl
                  (fn (child, accumulated) =>
                    linearise child (actual :: ancestors) accumulated)
                  with_application (aesopTree.direct_children tree rid)
              end
      end

    val script =
      linearise root [] (clasetReplay.empty 1)
  in
    clasetReplay.ground covering_store script
  end

fun REPLAY_TAC tree goal ctxt =
  let
    val grounded = extract tree
    val result as (goals, _) = clasetReplay.REPLAY_TAC grounded goal ctxt
    val _ =
      if null goals then ()
      else
        raise ERR "REPLAY_TAC"
          "kernel replay of a proved search tree left open goals"
  in
    result
  end
  (* Every way replay can fail is an engine bug, so the diagnostic is
     deliberately a catch-all -- except for an interrupt, which is the
     user's and belongs to the proof they stopped, not to the engine. *)
  handle Portable.Interrupt => raise Portable.Interrupt
       | error =>
           raise ERR "REPLAY_TAC"
             ("kernel replay of a proved search tree failed; this is an " ^
              "aesop engine bug: " ^ Feedback.exn_to_string error)

end
