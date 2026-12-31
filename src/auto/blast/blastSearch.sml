structure blastSearch :> blastSearch =
struct

(* Search port of Isabelle's src/Provers/blast.ML.  Beyond it: assumption
   tokens for exact replay, contraposition of tokenless goals, an extra
   level charged for a guessed shape, and retrying a split with another
   premise leading.  Line numbers refer to the Isabelle2025-2 file.

   Branches and initialization map lines 93--99 and 1179--1184.
   Equality maps lines 692--790; closers map lines 797--815.
   Child md flags map lines 817--826.  Backtracking and pruning map
   lines 829--874; addTrackedLit maps lines 876--894; the penalty and
   recursive check map lines 897--915.

   The five prv clauses map lines 938--940, 941--1064, 1065--1072,
   1073--1174, and 1175--1176.  Within clause 2, safe expansion maps
   lines 953--1006, closing maps lines 1008--1031, and the committed
   equality/close/safe/defer cascade maps lines 1032--1063.  Clause 3's
   level merge maps lines 1065--1072.  Clause 4's children, gamma
   requeue, recursive-level sharing, penalty, mayUndo, and kill-all map
   lines 1082--1160; its literal fallback maps lines 1167--1173.
   Replay-failure re-entry maps lines 1254--1277.  tableauLib.BLAST_TAC
   maps the DEEPEN call at lines 1284--1292.
*)

open blastTerm listUtil

infix 9 $

type pterm = blastTerm.term
type var = blastTerm.var
type goal = Abbrev.goal
type claset = clasetLib.claset
type tableau_rule = blastRule.tableau_rule

type level =
  (pterm * bool) list * (pterm * bool) list

type branch =
  {pairs : level list,
   lits : pterm list,
   vars : var list,
   lim : int}

datatype script_step =
    HypSubst of
      {equality : int, changed : bool list,
       side : clasetStep.hyp_subst_side}
  | CloseAssume of {assumption : int}
  | CloseContradiction of {negative : int, positive : int}
  | SafeRule of
      {rule : tableau_rule, updated : bool, duplicate : bool,
       major : int option}
  | DeferGoal
  | UnsafeRule of
      {rule : tableau_rule, updated : bool, duplicate : bool,
       major : int option}

type script = script_step list

type proof =
  {script : script,
   trace : branch list list,
   depth : int,
   branches_created : int,
   branches_closed : int,
   choices_pruned : int,
   goal_frees : (string, Term.term) Redblackmap.dict}

type phase_statistics =
  {emergency_cleanup_assignments : int,
   cooperative_checkpoints : int,
   candidate_rules_enumerated : int,
   candidate_conversions_attempted : int,
   safe_rule_attempts : int,
   unsafe_rule_attempts : int,
   rule_unification_attempts : int,
   rule_unification_successes : int,
   equality_substitution_attempts : int,
   equality_substitution_successes : int,
   literal_close_attempts : int,
   literal_close_successes : int}

type statistics =
  {configured_depth : int,
   maximum_resource_cost : int,
   inferences_performed : int,
   branches_created : int,
   branches_closed : int,
   choices_pruned : int,
   cut_by_depth : bool,
   rule_cache_hits : int,
   rule_templates_taken : int,
   remaining_trail_assignments : int,
   phase : phase_statistics}

datatype completion = Completed | Interrupted

type 'a measured_result =
  {completion : completion,
   fullTrace : branch list list,
   result : 'a option,
   statistics : statistics}

type debug_result =
  {fullTrace : branch list list,
   result : proof option}

val depth_limit = ref 20

exception PROOF_FAILED
exception PROVE
exception DEST_EQ
exception NEWBRANCHES

(* Assumption tokens are local to one [runGoal] invocation.  Search queues
   may rotate, partition, normalize and deduplicate formulae, so neither a
   queue position nor term equality identifies a typed assumption occurrence.
   Every queued formula therefore carries its occurrence token, while each
   internal branch separately carries the exact ordered model of the typed
   goal's assumptions.  Goal formulae have no token until DeferGoal performs
   ccontr.  Tokens are never exported: recorded script positions are resolved
   against the model at the committing transition. *)
type assumption_token = int
type assumption_model = (assumption_token * pterm) list

(* An [Opened] formula stays on its branch to close it, and is not to be
   opened again ([once] in the search).  A [Taken] one was opened by a safe
   rule.  What the rule asks for may be closed with it, but it closes with
   others only as it stands, binding no unknown: a safe rule costs no depth,
   so one that chains facts would otherwise try them in every order.
     The steps that its branch was not charged for are [spent]: a rule can
   be applied to the formula only within the depth that this leaves of the
   branch's [lim].  All that comes from one formula shares its [turns], how
   often a formula of them was opened so.  They are not taken back when the
   search is, as they decide nothing but which formula is opened first.
     A formula also has the terms that safe rules opened on the way to it:
   in [safe] those since a rule brought an unknown, each with the rules
   that come after, and in [earlier] those before.  The rules that opened
   the terms in [asked] ask for it. *)
type opening = {opened : pterm, others : blastRule.template seq.seq}
type account =
  {spent : int, turns : int ref, safe : opening list, earlier : pterm list,
   asked : pterm list}

datatype role = Whole | Opened | Taken

datatype tracked_formula =
  Tracked of
    {term : pterm, token : assumption_token option, role : role,
     account : account}

type tracked_level =
  (tracked_formula * bool) list * (tracked_formula * bool) list

(* What a branch holds where it opens a formula of its queue: its
   literals, how many they are, and the queue. *)
type branch_state =
  {count : int, lits : tracked_formula list,
   queue : (tracked_formula * bool) list}

type search_branch =
  {pairs : tracked_level list,
   lits : tracked_formula list,
   vars : var list,
   lim : int,
   assumptions : assumption_model,
   states : branch_state list}

fun trackedTerm (Tracked {term, ...}) = term
fun trackedToken (Tracked {token, ...}) = token
fun isOpened (Tracked {role, ...}) = role = Opened
fun isTaken (Tracked {role, ...}) = role = Taken
fun accountOf (Tracked {account, ...}) = account
fun spentOn formula = #spent (accountOf formula)
fun turnsOf formula = !(#turns (accountOf formula))

val untouched : account =
  {spent = 0, turns = ref 0, safe = [], earlier = [], asked = []}

(* The account of what an opened formula adds. *)
fun chargeTo ({spent, turns, safe, earlier, asked} : account) : account =
  let
    val turns =
      if spent = 0 then ref 1 else (turns := !turns + 1; turns)
  in
    {spent = spent + 1, turns = turns, safe = safe, earlier = earlier,
     asked = asked}
  end

(* The account of what a rule that opens [formula] asks for. *)
fun askedFor formula ({spent, turns, safe, earlier, asked} : account) =
  {spent = spent, turns = turns, safe = safe, earlier = earlier,
   asked = trackedTerm formula :: asked} : account

fun withTrackedTerm term (Tracked {token, role, account, ...}) =
  Tracked {term = term, token = token, role = role, account = account}

fun unopened account (term, token) =
  Tracked {term = term, token = token, role = Whole, account = account}

fun withAccount account (Tracked {term, token, role, ...}) =
  Tracked {term = term, token = token, role = role, account = account}

fun withRole role (Tracked {term, token, account, ...}) =
  Tracked {term = term, token = token, role = role, account = account}

fun provenanceError function message =
  raise Fail ("blastSearch." ^ function ^ ": " ^ message)

fun tokenPosition function token assumptions =
  let
    fun find _ [] =
          provenanceError function
            "an assumption token is absent from the branch model"
      | find position ((current, _) :: rest) =
          if current = token then position else find (position + 1) rest
  in
    find 1 assumptions
  end

fun trackedPosition function formula assumptions =
  case trackedToken formula of
      NONE =>
        provenanceError function
          "an assumption formula has no provenance token"
    | SOME token => tokenPosition function token assumptions

fun deleteToken function token assumptions =
  let
    fun remove [] =
          provenanceError function
            "an eliminated assumption token is absent from the branch model"
      | remove ((entry as (current, _)) :: rest) =
          if current = token then rest else entry :: remove rest
  in
    remove assumptions
  end

fun moveTokenLast function token assumptions =
  let
    fun move [] =
          provenanceError function
            "an assumption token is absent from the branch model"
      | move ((entry as (current, _)) :: rest) =
          if current = token then rest @ [entry] else entry :: move rest
  in
    move assumptions
  end

fun projectPair (formula, md) = (trackedTerm formula, md)

fun projectBranch
      ({pairs, lits, vars, lim, ...} : search_branch) : branch =
  {pairs = map (fn (safe, unsafe) =>
                  (map projectPair safe, map projectPair unsafe)) pairs,
   lits = map trackedTerm lits, vars = vars, lim = lim}

fun projectBranches branches = map projectBranch branches

datatype choice = Choice of int * int * exn

val not_name = {Thy = "bool", Name = "~"}
val equality_name = {Thy = "min", Name = "="}

fun negate formula = Const (not_name, []) $ formula

fun isNot (Const (name, _) $ _) = name = not_name
  | isNot _ = false

(* Whether all that a rule gives are parts of the formula it opens, as
   with the rules for the connectives. *)
fun givesParts ({pattern = Var _, ...} : tableau_rule) = false
  | givesParts {premises, ...} =
      let
        fun part (Var (ref (SOME _), _)) = true
          | part term =
              (isGoal term orelse isNot term) andalso part (rand term)
      in List.all (List.all part) premises end

(* The account of what a safe [rule] makes of [formula], which it opens
   [again] or for the first time on this way; [others] come after the rule.
   A formula that comes back does so by way of one that some rule made more
   than parts of, so only those are kept. *)
fun safelyOpened {rule, others, again, brings_unknown} formula : account =
  let
    val {spent, turns, safe, earlier, asked} = accountOf formula
    val safe =
      if givesParts rule then safe
      else {opened = trackedTerm formula, others = others} :: safe
    val (safe, earlier) =
      if brings_unknown then ([], map #opened safe @ earlier)
      else (safe, earlier)
  in
    {spent = if again then spent + 1 else spent, turns = turns,
     safe = safe, earlier = earlier, asked = asked}
  end

fun negOfGoal formula =
  if isGoal formula then negate (rand formula) else formula

fun negOfTracked formula =
  withTrackedTerm (negOfGoal (trackedTerm formula)) formula

fun negOfTrackedPair (formula, md) = (negOfTracked formula, md)

(* A goal formula is the branch's conclusion, not one of its assumptions,
   so its negation has no occurrence to cite.  A rule whose premises carry
   a goal negates the goals the branch already holds, and contraposing
   those goals first is what gives the negations an occurrence.  Only the
   branch's own conclusion can be moved this way, so the formula the rule
   is about to consume is left alone. *)
fun tokenlessGoal (Tracked {term, token = NONE, ...}) = isGoal term
  | tokenlessGoal _ = false

fun tokenlessGoalPair (formula, _) = tokenlessGoal formula

fun branchHasTokenlessGoal checkpoint (lits, pairs) =
  let
    fun inLevel (safe, unsafe) =
      existsMeasured checkpoint tokenlessGoalPair safe orelse
      existsMeasured checkpoint tokenlessGoalPair unsafe
  in
    existsMeasured checkpoint tokenlessGoal lits orelse
    existsMeasured checkpoint inLevel pairs
  end

fun contraposeGoals checkpoint fresh (lits, pairs, assumptions) =
  let
    val added = ref ([] : (assumption_token * pterm) list)
    fun contrapose formula =
      if tokenlessGoal formula then
        let
          val token = fresh ()
          val term = negOfGoal (trackedTerm formula)
        in
          added := (token, term) :: !added;
          unopened (accountOf formula) (term, SOME token)
        end
      else formula
    fun contraposePair (formula, md) = (contrapose formula, md)
    fun contraposeLevel (safe, unsafe) =
      (mapMeasured checkpoint contraposePair safe,
       mapMeasured checkpoint contraposePair unsafe)
    val lits' = mapMeasured checkpoint contrapose lits
    val pairs' = mapMeasured checkpoint contraposeLevel pairs
  in
    (lits', pairs',
     foldl (fn (entry, model) => entry :: model) assumptions (!added))
  end

(* Every search worker below has one checkpoint-parameterized body.  The
   plain entry point instantiates it with a no-op callback, while the
   measured entry point passes the run's checkpoint. *)

fun negOfTrackedGoalsMeasured checkpoint pairs =
  let
    val negate_pairs = mapMeasured checkpoint negOfTrackedPair
    fun negate_level (safe, unsafe) = (negate_pairs safe, unsafe)
  in
    mapMeasured checkpoint negate_level pairs
  end

fun negOfTrackedGoals pairs =
  negOfTrackedGoalsMeasured (fn () => ()) pairs

fun joinTrackedMdMeasured checkpoint md formulas =
  let
    fun has term =
      (checkpoint ();
       case term of
           Skolem _ => true
         | Abs (_, body) => has body
         | left $ right => has left orelse has right
         | _ => false)
    fun join formula = (formula, has (trackedTerm formula) orelse md)
  in
    mapMeasured checkpoint join formulas
  end

fun joinTrackedMd md formulas =
  if md then map (fn formula => (formula, true)) formulas
  else joinTrackedMdMeasured (fn () => ()) false formulas

fun lengthMeasured checkpoint values =
  let
    fun count [] n = n
      | count (_ :: rest) n =
          (checkpoint (); count rest (n + 1))
  in
    count values 0
  end

(* A premise of a rule, whose formulas get [account]. *)
fun trackPremise fresh account premise =
  let
    fun track [] = ([], [])
      | track (term :: rest) =
          if isGoal term then
            let val (tracked, entries) = track rest
            in
              (unopened account (term, NONE) :: tracked, entries)
            end
          else
            let
              val token = fresh ()
              val (tracked, entries) = track rest
            in
              (unopened account (term, SOME token) :: tracked,
               (token, term) :: entries)
            end
  in
    track premise
  end

fun addHiddenAssumption fresh hidden entries =
  case hidden of
      NONE => entries
    | SOME index =>
        let
          val token = fresh ()
          val term = negate False
          val entry = (token, term)
          fun insert 0 rest = entry :: rest
            | insert _ [] =
                provenanceError "addHiddenAssumption"
                  "hidden elimination antecedent index is out of range"
            | insert n (item :: rest) =
                item :: insert (n - 1) rest
        in
          insert index entries
        end

fun ruleIsElim ({origin, ...} : tableau_rule) =
  case origin of
      blastRule.Stored {is_elim, ...} => is_elim
    | _ => false

(* Formulae constructed by switching tableau goals are deliberately
   tokenless: they do not name an assumption occurrence in the replay goal.
   A stored elimination rule must therefore never select one as its major.
   Conversely, introduction rules apply only to the tokenless goal side. *)
fun ruleHasCompatibleMajor rule formula =
  ruleIsElim rule = Option.isSome (trackedToken formula)

(* Callers have checked [ruleHasCompatibleMajor rule formula]. *)
fun ruleMajor function rule formula assumptions =
  if ruleIsElim rule then
    SOME (trackedPosition function formula assumptions)
  else NONE

fun childAssumptions function rule duplicate formula assumptions =
  let
    val inherited =
      if not (ruleIsElim rule) then assumptions
      else
        case trackedToken formula of
            NONE =>
              provenanceError function
                "an elimination rule selected a goal formula"
          | SOME token =>
              if duplicate then moveTokenLast function token assumptions
              else deleteToken function token assumptions
  in
    fn introduced => List.revAppend (introduced, inherited)
  end

fun sameVarsWith checkpoint ([], []) = true
  | sameVarsWith checkpoint (left :: lefts, right :: rights) =
      (checkpoint ();
       left = right andalso sameVarsWith checkpoint (lefts, rights))
  | sameVarsWith checkpoint _ = false

fun log4 n = if n < 4 then 0 else 1 + log4 (n div 4)

fun instantiationPenalty n = 1 + log4 n

(* An instantiating step that leaves one of the branch's unknowns bound
   to a term with a rigid head has not answered the formula: it has
   chosen a shape for it, out of as many shapes as the claset has rules
   to offer there.  Isabelle's charge reads that supply off a
   library-wide claset, where the same choice costs a level more than it
   does under a per-theory one; the choice itself is what is dear, so
   charge the level here instead of inheriting it from a rule count.
   Assignments to the rule's own variables are how a rule is matched,
   not how a formula is guessed, and are not charged. *)
fun chosenShapeWith checkpoint rule_vars =
  let
    fun rigid term =
      (checkpoint ();
       case head_of term of
           Var (assignment, _) =>
             (case !assignment of
                  NONE => false
                | SOME body => rigid body)
         | _ => true)

    fun chosen variable =
      (checkpoint ();
       not (mem_var (variable, rule_vars)) andalso
       (case !variable of
            NONE => false
          | SOME body => rigid body))
  in
    chosen
  end

fun guessedShapeWith checkpoint {assigned, rule_vars} =
  existsMeasured checkpoint (chosenShapeWith checkpoint rule_vars) assigned

fun guessedShape query = guessedShapeWith (fn () => ()) query

fun assignedSinceWith checkpoint state mark =
  let
    fun take (_, 0) = []
      | take ([], _) = []
      | take (variable :: rest, remaining) =
          (checkpoint (); variable :: take (rest, remaining - 1))
  in
    take (trailVars state, trailSize state - mark)
  end

fun guessedAt checkpoint state mark rule_vars =
  guessedShapeWith checkpoint
    {assigned = assignedSinceWith checkpoint state mark,
     rule_vars = rule_vars}

fun guessedAtPlain state mark rule_vars =
  let
    val chosen = chosenShapeWith listUtil.no_checkpoint rule_vars
    fun scan _ 0 = false
      | scan [] _ = false
      | scan (variable :: rest) remaining =
          chosen variable orelse scan rest (remaining - 1)
  in
    scan (trailVars state) (trailSize state - mark)
  end

fun recursivePremiseMeasured checkpoint pattern premise =
  let
    fun matches (Var _) _ = (checkpoint (); true)
      | matches Goal (Const (name, _)) =
          (checkpoint (); name = not_name)
      | matches (Const (name, _)) Goal =
          (checkpoint (); name = not_name)
      | matches (Const (a, ats)) (Const (b, bts)) =
          (checkpoint ();
           a = b andalso match_lists (ats, bts))
      | matches (Fvar (a, _)) (Fvar (b, _)) = (checkpoint (); a = b)
      | matches Goal Goal = (checkpoint (); true)
      | matches False False = (checkpoint (); true)
      | matches (Bound i) (Bound j) = (checkpoint (); i = j)
      | matches (Abs (_, left)) (Abs (_, right)) =
          (checkpoint (); matches left right)
      | matches (f $ x) (g $ y) =
          (checkpoint (); matches f g andalso matches x y)
      | matches _ _ = (checkpoint (); false)
    and match_lists ([], []) = true
      | match_lists (left :: lefts, right :: rights) =
          (checkpoint ();
           matches left right andalso match_lists (lefts, rights))
      | match_lists _ = false
  in
    existsMeasured checkpoint (matches pattern) premise
  end

fun recursivePremise pattern premise =
  recursivePremiseMeasured (fn () => ()) pattern premise

fun requeueTrackedGammaMeasured checkpoint
      (formula, md) remaining duplicate =
  if not duplicate then remaining
  else appendMeasured checkpoint remaining [(negOfTracked formula, md)]

fun requeueTrackedGamma pair remaining duplicate =
  requeueTrackedGammaMeasured (fn () => ()) pair remaining duplicate

fun requeueGamma (formula, md) remaining duplicate =
  let
    fun untracked (term, flag) = (unopened untouched (term, NONE), flag)
  in
    map projectPair
      (requeueTrackedGamma (untracked (formula, md))
         (map untracked remaining) duplicate)
  end

(* The search's own step for a universal or an implication to prove. *)
fun own_step (rule : tableau_rule) =
  case #origin rule of
      blastRule.Stored _ => false
    | _ => true

fun killsAllAlternatives limit prems =
  limit < 0 andalso not (null prems)

fun mayUndoMeasured checkpoint {other_rules, updated, old_vars, new_vars} =
  other_rules orelse updated orelse
  sameVarsWith checkpoint (old_vars, new_vars)

fun mayUndo arguments = mayUndoMeasured (fn () => ()) arguments

(* The trail is newest first.  As in blast.ML:831--838, assignments in
   instantiations of next_vars count as clashes too. *)
fun clashVar [] _ = false
  | clashVar vars (n, trail) =
      let
        fun clash (0, _) = false
          | clash (_, []) = false
          | clash (left, variable :: variables) =
              List.exists
                (fn next => varOccur variable (Var (next, untyped)))
                vars orelse
              clash (left - 1, variables)
      in
        clash (n, trail)
      end

(* The measured clash test polls once per trail entry and once per next
   variable.  It therefore cannot take clashVar's shortcut on an empty
   next_vars without losing those checkpoints, so the clash test stays a
   parameter of the shared pruning body below. *)
fun clashVarMeasured checkpoint vars (n, trail) =
  let
    fun occurs_in variable =
      existsMeasured checkpoint
        (fn next =>
           varOccurMeasured checkpoint variable (Var (next, untyped)))
    fun clash (0, _) = false
      | clash (_, []) = false
      | clash (left, variable :: variables) =
          (checkpoint ();
           occurs_in variable vars orelse clash (left - 1, variables))
  in
    clash (n, trail)
  end

fun dropWith checkpoint (0, values) = values
  | dropWith checkpoint (_, []) = []
  | dropWith checkpoint (n, _ :: values) =
      (checkpoint (); dropWith checkpoint (n - 1, values))

fun pruneChoicesWith checkpoint clashes project
      {branches, next_vars, trail_mark, trail, choices} =
  if branches = 1 then (choices, 0)
  else
    let
      (* Newer choices from other branches are only discarded when a
         choice for this branch can be discarded too. *)
      fun scan (last, _, _, _, []) = last
        | scan (last, visited, mark, current, choice :: older) =
            let
              val _ = checkpoint ()
              val (oldmark, oldbrs) = project choice
            in
              if oldbrs < branches then last
              else if oldbrs > branches then
                scan (last, visited + 1, mark, current, older)
              else if clashes next_vars (mark - oldmark, current) then
                last
              else
                scan ((older, visited + 1), visited + 1, oldmark,
                      dropWith checkpoint (mark - oldmark, current), older)
            end
    in
      scan ((choices, 0), 0, trail_mark, trail, choices)
    end

(* Pure projection of prune, exported so its clash/no-clash boundary can be
   regression-tested without manufacturing exception values. *)
fun prunePlan arguments =
  #1 (pruneChoicesWith (fn () => ()) clashVar Lib.I arguments)

fun choiceMark (Choice (mark, branches, _)) = (mark, branches)

fun pruneWith checkpoint clashes state pruned
      (branches, next_vars, choices) =
  if branches = 1 then choices
  else
    let
      (* Poll once per choice before the scan. *)
      val _ = appMeasured checkpoint (fn _ => ()) choices
      val (remaining, _) =
        pruneChoicesWith checkpoint clashes choiceMark
          {branches = branches,
           next_vars = next_vars,
           trail_mark = trailSize state,
           trail = trailVars state,
           choices = choices}
      val removed =
        lengthMeasured checkpoint choices -
        lengthMeasured checkpoint remaining
      val _ = pruned := !pruned + removed
    in
      dropWith checkpoint (removed, choices)
    end

fun prune state pruned (branches, next_vars, choices) =
  if branches = 1 then choices
  else
    let
      val (remaining, removed) =
        pruneChoicesWith (fn () => ()) clashVar choiceMark
          {branches = branches,
           next_vars = next_vars,
           trail_mark = trailSize state,
           trail = trailVars state,
           choices = choices}
    in
      pruned := !pruned + removed;
      remaining
    end

fun pruneMeasured checkpoint state pruned arguments =
  pruneWith checkpoint (clashVarMeasured checkpoint) state pruned
    arguments

fun nextVars ({vars, ...} : search_branch) = vars

(* Whether an unknown occurs in a term, through the values of the
   unknowns assigned. *)
fun reaches unknown =
  let
    fun inVar variable =
      variable = unknown orelse
      (case !variable of SOME value => inTerm value | NONE => false)
    and inTerm term =
      case term of
          Var (variable, _) => inVar variable
        | Skolem (_, variables, _) => List.exists inVar variables
        | Const (_, terms) => List.exists inTerm terms
        | Abs (_, body) => inTerm body
        | left $ right => inTerm left orelse inTerm right
        | _ => false
  in
    inTerm
  end

(* The open unknowns whose value a formula needs before the search can do
   all with it that it could with the value.  An open unknown unifies with
   whatever its value would, and the nets retrieve for it every rule they
   retrieve for the value.  But an equation substitutes a side that is a
   Skolem term or a free variable, never an unknown, and only if no
   unknown in the other side may yet be given that side; a formula headed
   by an unknown takes no rules; and a membership in an unknown set only
   closes. *)
fun unknownsNeeded formula =
  let
    fun unknown (Var (variable, _)) = [variable]
      | unknown _ = []
    fun inAtom term =
      case term of
          (Const ({Thy = "bool", Name = "IN"}, _) $ _) $ set => unknown set
        | Const ({Thy = "bool", Name = "~"}, _) $ body => inAtom body
        | _ => unknown (head_of term)
  in
    case formula of
        (Const ({Thy = "min", Name = "="}, _) $ left) $ right =>
          add_terms_vars ([left, right], [])
      | Goal $ body => inAtom body
      | _ => inAtom formula
  end

(* A split that may be retried, being attempted with its premises in
   order, until its follower begins, and whether searching the leader
   showed that a value of an unknown they share could serve it better
   than the unknown open.  It does if the search met one of these:
   - a formula that needs the value ([unknownsNeeded]);
   - a unification that failed for its unknowns ([noteRefused]);
   - a rule step that instantiated the unknown and opened branches, at a
     price in depth that a value given would have saved;
   - an equation substituted with the unknown open.  Substituting [z] for
     [c] turns the value [c] into [z] in the leader's branch, and only
     there; the unknown, left open, can no longer be given [c], which its
     siblings may need. *)
type attempted_split =
  {follower : search_branch, leader : pterm list,
   siblings : pterm list list, value_serves : bool ref,
   retried :
     {led : term option ref list, copied : pterm list list -> bool} option,
   mark : int,
   finish : search_branch list}

fun splitShares ({leader, siblings, ...} : attempted_split) unknown =
  List.exists (reaches unknown) leader andalso
  List.exists (List.exists (reaches unknown)) siblings

fun openShared (leader :: siblings) =
      let val vars = List.foldl add_terms_vars [] siblings
      in
        List.filter (fn variable => mem_var (variable, vars))
          (add_terms_vars (leader, []))
      end
  | openShared [] = []

fun sharesOpen ({leader, siblings, ...} : attempted_split) =
  not (null (openShared (leader :: siblings)))

(* The open unknowns of [old] paired with those in their places in [new],
   added to [pairs], if the terms differ in no more than those. *)
fun renaming (old, new, pairs) =
  let
    fun value (term as Var (variable, _)) =
          (case !variable of SOME body => value body | NONE => term)
      | value term = term
    fun pair (left, right, pairs) =
      case List.find (fn (variable, _) => variable = left) pairs of
          SOME (_, other) => if other = right then SOME pairs else NONE
        | NONE => SOME ((left, right) :: pairs)
    fun all ([], [], pairs) = SOME pairs
      | all (old :: olds, new :: news, pairs) =
          Option.mapPartial (fn pairs => all (olds, news, pairs))
            (renaming (old, new, pairs))
      | all _ = NONE
    fun fixed (variables, pairs) =
      List.foldl
        (fn (variable, found) =>
           Option.mapPartial (fn pairs => pair (variable, variable, pairs))
             found)
        (SOME pairs) (vars_in_vars variables)
  in
    case (value old, value new) of
        (Var (left, left_type), Var (right, right_type)) =>
          Option.mapPartial
            (fn pairs => renaming (left_type, right_type, pairs))
            (pair (left, right, pairs))
      | (Const (left, olds), Const (right, news)) =>
          if left = right then all (olds, news, pairs) else NONE
      | (Skolem (left, variables, _), Skolem (right, _, _)) =>
          if left = right then fixed (variables, pairs) else NONE
      | (Abs (_, old), Abs (_, new)) => renaming (old, new, pairs)
      | (left $ old, right $ new) =>
          Option.mapPartial (fn pairs => renaming (old, new, pairs))
            (renaming (left, right, pairs))
      | (old, new) => if aconv (old, new) then SOME pairs else NONE
  end

(* Whether a split with the premises [new] is a copy of one with the
   premises [old], but for unknowns that occur in no formula beside the
   latter, in its [branches].  If the copy has no formula to use that is
   made from the old split, the values that close it close the old split
   without it. *)
fun copiesSplit (old, branches) new =
  let
    fun premises ([], [], pairs) = SOME pairs
      | premises ((old :: olds) :: olds', (new :: news) :: news', pairs) =
          Option.mapPartial
            (fn pairs => premises (olds :: olds', news :: news', pairs))
            (renaming (old, new, pairs))
      | premises ([] :: olds, [] :: news, pairs) =
          premises (olds, news, pairs)
      | premises _ = NONE
    fun beside variable ({pairs, lits, ...} : search_branch) =
      let
        fun inFormula formula = reaches variable (trackedTerm formula)
        fun inLevel (safe, unsafe) =
          List.exists (inFormula o #1) safe orelse
          List.exists (inFormula o #1) unsafe
      in
        List.exists inLevel pairs orelse List.exists inFormula lits
      end
  in
    case premises (old, new, []) of
        NONE => false
      | SOME pairs =>
          List.all
            (fn (left, right) =>
               left = right orelse
               not (List.exists (beside left) branches))
            pairs
  end

(* A split retried, while the search is on for its new leader and has not
   used it: [led] are the unknowns the leader shares, and [copied] is
   [copiesSplit] of the split. *)
fun retriedSplit (premises, branches) (leader :: siblings) =
      let val led = openShared (leader :: siblings)
      in
        if List.all
             (fn formula => List.exists (fn v => reaches v formula) led)
             leader
        then
          SOME {led = led, copied = copiesSplit (premises, branches)}
        else NONE
      end
  | retriedSplit _ [] = NONE

(* A rule, a closing or a substitution uses [formulas].  A formula made
   from the leader of a retried split mentions an unknown the leader
   shares until it is used, so what the search has made without the
   leader is recognised by mentioning none. *)
fun useLeaders formulas splits =
  let
    fun uses ({retried = SOME {led, ...}, ...} : attempted_split) =
          List.exists
            (fn formula => List.exists (fn v => reaches v formula) led)
            formulas
      | uses _ = false
    fun mark
          (split as {follower, leader, siblings, value_serves, retried = _,
                     mark, finish} : attempted_split) =
      if uses split then
        {follower = follower, leader = leader, siblings = siblings,
         value_serves = value_serves, retried = NONE, mark = mark,
         finish = finish}
      else split
  in
    if List.exists uses splits then map mark splits else splits
  end

fun noteSubstitution splits =
  List.app
    (fn split as {value_serves, ...} : attempted_split =>
       if !value_serves then ()
       else value_serves := sharesOpen split)
    splits

(* A split whose siblings are being searched, with the unknowns the leader
   decided: an equation substituted there reorders the branch, which it
   may not have done with an unknown open. *)
fun noteDecided state splits =
  List.app
    (fn split as {value_serves, mark, ...} : attempted_split =>
       if !value_serves then ()
       else
         value_serves :=
           List.exists (splitShares split)
             (List.take (trailVars state, trailSize state - mark)))
    splits

fun noteValueServes splits unknowns =
  List.app
    (fn split as {value_serves, ...} : attempted_split =>
       if !value_serves then ()
       else value_serves := List.exists (splitShares split) unknowns)
    splits

(* Whether what the search meets can still tell anything of [splits]. *)
val undecided =
  List.exists
    (fn {value_serves, ...} : attempted_split => not (!value_serves))

(* Two terms that failed to unify, though not for their rigid structure:
   given values, their unknowns might let them. *)
fun noteRefused splits terms =
  if undecided splits then
    noteValueServes splits (add_terms_vars (terms, []))
  else ()

fun remainingVars [] = []
  | remainingVars (branch :: _) = nextVars branch

fun backtrack [] = raise PROVE
  | backtrack (Choice (_, _, jump) :: _) = raise jump

fun addTrackedLitWith checkpoint equal (original, lits) =
  let
    val original_term = trackedTerm original
    fun ins formula =
      if existsMeasured checkpoint
           (fn other =>
              (isTaken formula orelse not (isTaken other)) andalso
              equal (trackedTerm formula, trackedTerm other)) lits
      then lits
      else formula :: lits
  in
    case original_term of
        Goal $ formula =>
          let
            fun bad lit =
              case trackedTerm lit of
                  Goal $ _ => true
                | Const (head, _) $ other =>
                    head = not_name andalso equal (formula, other)
                | _ => false
            fun change lit =
              case trackedTerm lit of
                  Goal $ other =>
                    if equal (formula, other) then NONE
                    else SOME (withTrackedTerm (negate other) lit)
                | Const (head, _) $ other =>
                    if head = not_name andalso equal (formula, other) then
                      NONE
                    else SOME lit
                | _ => SOME lit
            val rest =
              if existsMeasured checkpoint bad lits then
                mapPartialMeasured checkpoint change lits
              else lits
          in
            unopened (accountOf original)
              (Goal $ formula, trackedToken original) :: rest
          end
      | _ => ins original
  end

fun addTrackedLit arguments =
  addTrackedLitWith (fn () => ()) aconv arguments

fun addTrackedLitMeasured checkpoint arguments =
  addTrackedLitWith checkpoint (aconvMeasured checkpoint) arguments

fun substAtomicWith checkpoint (old, replacement) =
  let
    val plain = Portable.pointer_eq (checkpoint, listUtil.no_checkpoint)
    fun subst value =
      (checkpoint ();
       case value of
           Var (variable, _) =>
             (case !variable of
                  SOME assigned => subst assigned
                | NONE =>
                    if aconv (value, old) then replacement else value)
         | Abs (name, body) =>
             let val body' = subst body
             in
               if Portable.pointer_eq (body', body) then value
               else Abs (name, body')
             end
         | left $ right =>
             let
               val left' = subst left
               val right' =
                 if plain andalso Portable.pointer_eq (left, left') andalso
                    sharedArgument left right
                 then right else subst right
             in
               if Portable.pointer_eq (left', left) andalso
                  Portable.pointer_eq (right', right) then value
               else left' $ right'
             end
         | _ => if aconv (value, old) then replacement else value)
  in
    subst
  end

val substAtomic = substAtomicWith listUtil.no_checkpoint

(* Eta-contraction, the occurs check and the Skolem/Fvar orientation of
   blast.ML:692--790, as one body. *)
fun destEqWith checkpoint equal term =
  let
    val member_zero = existsMeasured checkpoint (fn i => i = 0)
    val loose = loose_bnos_measured checkpoint
    val decrement = incr_boundvars_measured checkpoint ~1
    fun contract original =
      (checkpoint ();
       case original of
           Abs (name, body) =>
             (case contract2 body of
                  f $ Bound 0 =>
                    if member_zero (loose f) then original
                    else contract (decrement f)
                | _ => original)
         | _ => original)
    and contract2 (left $ right) =
          (checkpoint (); left $ contract right)
      | contract2 term = (checkpoint (); contract term)

    fun occurs target =
      let
        val plain = Portable.pointer_eq (checkpoint, listUtil.no_checkpoint)
        val allowed =
          case target of Skolem (_, variables, _) => variables | _ => []
        fun member variable =
          existsMeasured checkpoint (fn item => variable = item)
        fun occursEqual value =
          equal (target, value) orelse visit value
        and visit value =
          (checkpoint ();
           case value of
               Var (variable, _) =>
                 (case !variable of
                      SOME assigned => occursEqual assigned
                    | NONE => not (member variable allowed))
             | Abs (_, body) => occursEqual body
             | left $ right =>
                 (not (plain andalso sharedArgument left right) andalso
                  occursEqual right) orelse occursEqual left
             | _ => false)
      in
        occursEqual
      end

    fun checked (old, replacement) =
      if occurs old replacement then raise DEST_EQ
      else (old, replacement)

    (* The eliminated side is reported, not left to be recomputed: by the
       time the script is replayed a metavariable in the equality may have
       been instantiated, making the other side substitutable too. *)
    fun eliminate_left (left, right) =
      let val (old, replacement) = checked (left, right)
      in (clasetStep.EliminateLeft, old, replacement) end
    fun eliminate_right (left, right) =
      let val (old, replacement) = checked (right, left)
      in (clasetStep.EliminateRight, old, replacement) end

    fun orient (left, right) =
      case (left, right) of
          (Skolem _, _) => eliminate_left (left, right)
        | (_, Skolem _) => eliminate_right (left, right)
        | (Fvar _, _) => eliminate_left (left, right)
        | (_, Fvar _) => eliminate_right (left, right)
        | _ => raise DEST_EQ
  in
    checkpoint ();
    case term of
        Const (name, _) $ left0 $ right0 =>
          if name = equality_name then
            let
              val left = contract left0
              val right = contract right0
            in
              orient (left, right)
            end
          else raise DEST_EQ
      | _ => raise DEST_EQ
  end

(* Whether [term] is an equation to substitute with. *)
fun substitutes checkpoint term =
  (destEqWith checkpoint aconv term; true) handle DEST_EQ => false

fun initSearchBranchWith checkpoint addVars fresh last_first (formulas, lim) :
      search_branch =
  let
    fun make [] = ([], [])
      | make (term :: rest) =
          let
            val _ = checkpoint ()
            val (tracked, assumptions) = make rest
          in
            if isGoal term then
              (unopened untouched (term, NONE) :: tracked,
               assumptions)
            else
              let val token = fresh ()
              in
                (unopened untouched (term, SOME token) :: tracked,
                 (token, term) :: assumptions)
              end
          end
    val (tracked, assumptions) = make formulas
    val (goals, others) = List.partition (not o isSome o trackedToken) tracked
    val (equations, others) =
      List.partition (substitutes checkpoint o trackedTerm) others
    val vars = addVars (formulas, [])
  in
    (* The queue takes a goal's assumptions the oldest first, as
       [blastRule.initialBranch] lists them, but first the equations to
       substitute with: a rule that comes before one may take the formula
       from the branch that closes it afterwards.  The model, which recorded
       positions refer to, keeps the goal's own order. *)
    {pairs =
       [(map (fn formula => (formula, true))
           (goals @ equations @ (if last_first then rev others else others)),
         [])],
     lits = [], vars = vars, lim = lim, assumptions = List.rev assumptions,
     states = []}
  end

fun initSearchBranch fresh last_first arguments =
  initSearchBranchWith (fn () => ()) add_terms_vars fresh last_first arguments

fun initSearchBranchMeasured checkpoint fresh last_first arguments =
  initSearchBranchWith checkpoint (add_terms_vars_measured checkpoint)
    fresh last_first arguments

(* The projection drops the tokens, so they need not be fresh. *)
fun initBranch arguments =
  projectBranch (initSearchBranch (fn () => 0) false arguments)

fun equalTrackedSubstWith checkpoint equal function
      (formula,
       {pairs, lits, vars, lim, assumptions, states} : search_branch) =
  let
    val (side, old, replacement) =
      destEqWith checkpoint equal (trackedTerm formula)
    val token =
      case trackedToken formula of
          SOME token => token
        | NONE =>
            provenanceError function
              "an assumption formula has no provenance token"
    val subst = substAtomicWith checkpoint (old, replacement)
    (* The assumption model mirrors terms already polled in the search
       queues, so it is substituted without polling: provenance bookkeeping
       does not change the measured checkpoint count. *)
    val model_subst = substAtomic (old, replacement)
    fun substitute tracked =
      let val result = withTrackedTerm (subst (trackedTerm tracked)) tracked
      in if isTaken tracked then result else withRole Whole result end
    fun subForm ((item, md), (changed, unchanged)) =
      let
        val _ = checkpoint ()
        val result = substitute item
      in
        if equal (trackedTerm result, trackedTerm item) then
          (changed, (item, md) :: unchanged)
        else ((result, md) :: changed, unchanged)
      end
    fun subFrame ((safe, unsafe), (changed, frames)) =
      let
        val _ = checkpoint ()
        val (changed', safe') = List.foldr subForm (changed, []) safe
        val (changed'', unsafe') =
          List.foldr subForm (changed', []) unsafe
      in
        (changed'', (safe', unsafe') :: frames)
      end
    fun subLit (lit, (changed, unchanged)) =
      let
        val _ = checkpoint ()
        val result = substitute lit
      in
        if equal (trackedTerm result, trackedTerm lit) then
          (changed, result :: unchanged)
        else ((result, true) :: changed, unchanged)
      end
    fun subEntry
          ((entry as (_, term)), (mask, changed, unchanged)) =
      let val result = model_subst term
      in
        if aconv (result, term) then
          (false :: mask, changed, entry :: unchanged)
        else
          (true :: mask, (#1 entry, result) :: changed, unchanged)
      end
    val equality = ref 0
    fun subEntries _ [] =
          provenanceError function
            "an assumption token is absent from the branch model"
      | subEntries position ((entry as (current, _)) :: rest) =
          if current = token then
            (equality := position; List.foldr subEntry ([], [], []) rest)
          else subEntry (entry, subEntries (position + 1) rest)
    val (changed_mask, changed_assumptions, unchanged_assumptions) =
      subEntries 1 assumptions
    val (changed, lits') = List.foldr subLit ([], []) lits
    val (changed', pairs') = List.foldr subFrame (changed, []) pairs
    val _ = checkpoint ()
  in
    (!equality, changed_mask, side,
     {pairs = (changed', []) :: pairs', lits = lits', vars = vars,
      lim = lim,
      assumptions = changed_assumptions @ unchanged_assumptions,
      states = states})
  end

fun equalTrackedSubst arguments =
  equalTrackedSubstWith listUtil.no_checkpoint aconv "equalTrackedSubst"
    arguments

fun equalTrackedSubstMeasured checkpoint arguments =
  equalTrackedSubstWith checkpoint (aconvMeasured checkpoint)
    "equalTrackedSubstMeasured" arguments

fun closeStep function assumptions (formula, literal) =
  let
    val formula_term = trackedTerm formula
    val literal_term = trackedTerm literal
    fun assumption tracked =
      trackedPosition function tracked assumptions
    fun contradiction negative positive =
      CloseContradiction
        {negative = assumption negative, positive = assumption positive}
  in
    if isGoal formula_term then
      CloseAssume {assumption = assumption literal}
    else if isGoal literal_term then
      CloseAssume {assumption = assumption formula}
    else if isNot formula_term then contradiction formula literal
    else if isNot literal_term then contradiction literal formula
    else
      provenanceError function
        "a successful literal close has no supported polarity"
  end

(* The two terms that must unify for a formula and a literal to close a
   branch. *)
fun contradictory onGoal onNot miss (formula, literal) =
  let
    val left = trackedTerm formula
    val right = trackedTerm literal
  in
    if isGoal left then onGoal literal (rand left, right)
    else if isGoal right then onGoal formula (left, rand right)
    else if isNot left then onNot (rand left, right)
    else if isNot right then onNot (left, rand right)
    else miss
  end

(* [Incompatible] means [mightClose] would also fail. Polarity depends
   only on the outer constructors. A clash follows the function spines
   down to distinct rigid heads or arities, just as [mightUnify] would:
   neither spine is flexible or a membership, so neither can reduce or
   unfold, and the operands are never reached. A missing assumption
   position, on the other hand, says nothing about the terms. *)
datatype closing = Incompatible | Missed | Closed of script_step

fun tryTrackedCloseWith charge unifier function assumptions
      (formula, literal) =
  let
    fun positioned tracked = Option.isSome (trackedToken tracked)
    fun clash terms =
      case charge of
          NONE => false
        | SOME pay =>
            (case clashCost terms of
                 NONE => false
               | SOME units => (pay units; true))
    fun close eligible (terms as (left, right)) =
      if not eligible then Missed
      else if clash terms then Incompatible
      else if unifier ([], left, right) then
        Closed (closeStep function assumptions (formula, literal))
      else Missed
    fun goal tracked = close (positioned tracked)
    fun neg terms = close (positioned formula andalso positioned literal) terms
  in
    contradictory goal neg Incompatible (formula, literal)
  end

(* Whether the two could close a branch once their unknowns have values. *)
fun mightClose arguments =
  contradictory (fn _ => mightUnify) mightUnify false arguments

fun tryTrackedClose state =
  tryTrackedCloseWith (SOME (fn _ => ())) (unify state) "tryTrackedClose"

fun foldPremVarsWith checkpoint addVars prems vars =
  let
    fun fold [] accumulated = accumulated
      | fold (premise :: rest) accumulated =
          (checkpoint (); fold rest (addVars (premise, accumulated)))
  in
    fold (rev prems) vars
  end

fun foldPremVars prems vars =
  foldPremVarsWith (fn () => ()) add_terms_vars prems vars

fun foldPremVarsMeasured checkpoint prems vars =
  foldPremVarsWith checkpoint (add_terms_vars_measured checkpoint)
    prems vars

(* The lead positions worth retrying a split with these premises from.
   Only a variable still unbound after the rule fired can carry one
   branch's decision into its siblings, so a split whose premises share
   none of them has no order to reconsider. *)
fun sharedLeads (prems as _ :: _ :: _) =
      let
        fun shared _ [] = false
          | shared seen (premise :: rest) =
              let val vars = foldPremVars [premise] []
              in
                List.exists (fn variable => mem_var (variable, seen)) vars
                orelse shared (vars @ seen) rest
              end
      in
        if shared [] prems then
          List.tabulate (length prems - 1, fn lead => lead + 1)
        else []
      end
  | sharedLeads _ = []

fun termString term =
  case term of
      Const (name, []) => KernelSig.name_toString name
    | Const (name, args) =>
        KernelSig.name_toString name ^ "{" ^
        String.concatWith "," (map termString args) ^ "}"
    | Skolem (name, variables, _) =>
        name ^ "[" ^ Int.toString (length variables) ^ "]"
    | Fvar (name, _) => name
    | Goal => "*Goal*"
    | False => "*False*"
    | Var (variable, _) =>
        (case !variable of
             SOME value => termString value
           | NONE => "?")
    | Bound index => "B" ^ Int.toString index
    | Abs (name, body) => "(\\" ^ name ^ ". " ^ termString body ^ ")"
    | left $ right =>
        "(" ^ termString left ^ " " ^ termString right ^ ")"

fun pairString (formula, md) =
  termString formula ^ (if md then "+" else "-")

fun levelString (safe, unsafe) =
  "S[" ^ String.concatWith ", " (map pairString safe) ^ "] U[" ^
  String.concatWith ", " (map pairString unsafe) ^ "]"

fun branchString ({pairs, lits, vars, lim} : branch) =
  "{lim=" ^ Int.toString lim ^ ", vars=" ^
  Int.toString (length vars) ^ ", lits=[" ^
  String.concatWith ", " (map termString lits) ^ "], levels=[" ^
  String.concatWith "; " (map levelString pairs) ^ "]}"

(* [branches] is forced only when the trace is printed. *)
fun traceState level depth branches =
  traceUtil.trace level 3
    (fn () =>
       "Blast trace at depth " ^ Int.toString depth ^ ":\n" ^
       String.concatWith "\n" (map branchString (branches ())))

datatype checkpoints =
    Poll of unit -> bool
  | Charge of searchBudget.turn * (unit -> int)

datatype instrumentation =
    Stats
  | On of {debug : bool, checks : checkpoints}

datatype 'a budget_outcome =
    BudgetFinished of {result : 'a option, statistics : statistics}
  | BudgetYielded of
      {kind : searchBudget.kind, usage : searchBudget.usage,
       trail_assignments : int,
       resume : unit -> 'a budget_outcome}

(* Only [step] can pause a run for the scheduler. *)
exception TURN_OVER

datatype 'a run_outcome =
    RunDone of 'a measured_result
  | RunPaused of unit -> 'a run_outcome
  | RunYielded of
      {kind : searchBudget.kind, usage : searchBudget.usage,
       trail_assignments : int,
       resume : unit -> 'a run_outcome}

val zero_phase_statistics : phase_statistics =
  {emergency_cleanup_assignments = 0,
   cooperative_checkpoints = 0,
   candidate_rules_enumerated = 0,
   candidate_conversions_attempted = 0,
   safe_rule_attempts = 0,
   unsafe_rule_attempts = 0,
   rule_unification_attempts = 0,
   rule_unification_successes = 0,
   equality_substitution_attempts = 0,
   equality_substitution_successes = 0,
   literal_close_attempts = 0,
   literal_close_successes = 0}

datatype interruption_cleanup = Restore | AbandonOwned

(* In the [LastFirst] order the unsafe assumptions that the safe steps have
   left a branch with are opened the last one first.  In [OwnLastFirst] only
   the goal's own assumptions are taken so, and what comes from them as it
   comes.  Formulas that come from one another and are opened at their own
   cost can be as many as 2 ** depth.  In the other orders all formulas that
   bring an unknown wait for them, in [OwnLastFirst] only until there were
   more of them than the depth. *)
datatype order = Usual | LastFirst | OwnLastFirst | Introduce

(* What a search tells before each step: whether the order made a difference
   in a branch so far, how many branches are open, and whether safe steps
   alone have led to the one in front. *)
type front = {orders_differ : bool, open_branches : int, only_safe : bool}

(* [step] is called before each step of the search. *)
fun runGoal {trace_level, keep_history, resumable, order, step, reportWork,
             blocked}
    rule_cache cleanup_policy instrumentation claset depth translate cont =
  let
    exception INTERRUPTED
    exception STOP_EXCEPTION of exn
    exception YIELDED
    datatype 'a move = Next of unit -> 'a move | Done of 'a
    val suspended = ref NONE
    fun suspend limit next =
      (suspended := SOME (limit, next); raise YIELDED)
    val state = newState ()
    val closed = ref 0
    val created = ref 1
    val pruned = ref 0
    val cut = ref false
    val had_order = ref false
    val own_last_first = order = OwnLastFirst
    (* The negated conclusions, by their tokens. *)
    val negated = ref (Redblackset.empty Int.compare)
    fun isNegated (formula, _) =
      case trackedToken formula of
          SOME token => Redblackset.member (!negated, token)
        | NONE => false
    fun orders_differ queue =
      case List.filter (not o isNegated) queue of
          _ :: _ :: _ => true
        | _ => false
    (* A branch without [states] has opened no unsafe formula yet.  Also in
       [LastFirst] a negated conclusion comes before the assumptions. *)
    fun queued append states waiting others =
      if order = LastFirst andalso null states then
        let
          val (goals, rest) = List.partition isNegated waiting
          val (goals', rest') = List.partition isNegated others
        in goals @ goals' @ rest' @ rest end
      else append waiting others
    (* The splits whose leader is being searched, and those whose siblings
       are, innermost first.  A split's follower begins only once every
       branch its leader opened has closed, so its split is the innermost
       one attempted then.  Backtracking into a leader puts back both
       lists as they were there. *)
    val attempted = ref ([] : attempted_split list)
    val followed = ref ([] : attempted_split list)
    val next_token = ref 0
    fun freshToken () =
      (next_token := !next_token + 1; !next_token)
    val safeRuleOrigin = "safe rule"
    val safeChildOrigin = "safe child"
    val unsafeRuleOrigin = "unsafe rule"
    val unsafeChildOrigin = "unsafe child"
    (* The search workers come as two aligned records, one plain and one
       measured, selected once per run: [Stats] takes the plain one, [On]
       the measured one.  [prv] has a single body that closes
       over the selected components as ordinary free variables, so the
       production and the measured search cannot drift apart.  The phase
       counters and the cooperative checkpoint exist only in the [On] arm;
       every plain counterpart is inert.

       Workers whose measured variant polls the checkpoint -- and so may
       have to roll the trail back before propagating an interruption --
       take the current search step's trail mark as their leading
       argument.  Binding the components once here, rather than passing a
       worker record through [prv]'s mutual recursion, is deliberate: the
       recursion must stay free of record construction and field
       selection. *)
    val plainWorkers =
      let
        val noop = fn () => ()
        val unifyPlain = unify state
        val tryClose = tryTrackedClose state
        val prunePlain = prune state pruned
        val negLits = map negOfTracked
        val existsGoal = List.exists isGoal
        val appendPlain = fn left => fn right => left @ right
        val pairUnflagged = map (fn item => (item, false))
      in
        {checkpointAt=fn _ => (),
         rollbackAt=fn mark => clearTo state mark,
         noteSafeRuleAttempt=noop,
         noteUnificationSuccess=noop,
         noteEqualityAttempt=noop,
         noteEqualitySuccess=noop,
         noteLiteralAttempt=noop,
         noteLiteralSuccess=noop,
         addVarsAt=fn _ => add_term_vars,
         varsInVarsAt=fn _ => vars_in_vars,
         foldPremVarsAt=fn _ => foldPremVars,
         unifyAt=fn _ => unifyPlain,
         mightUnifyAt=fn _ => mightUnify,
         chosenAt=guessedAtPlain state,
         tryCloseAt=fn _ => tryClose,
         pruneAt=fn _ => prunePlain,
         equalSubstAt=fn _ => equalTrackedSubst,
         joinMdAt=fn _ => joinTrackedMd,
         negGoalsAt=fn _ => negOfTrackedGoals,
         mapNegLitsAt=fn _ => negLits,
         existsGoalAt=fn _ => existsGoal,
         addTrackedLitAt=fn _ => addTrackedLit,
         appendUnsafeAt=fn _ => appendPlain,
         safeRulesFor=blastRule.safeRules rule_cache claset,
         unsafeRulesFor=blastRule.unsafeRules rule_cache claset,
         hasUnsafeRulesFor=blastRule.hasUnsafeRules rule_cache claset,
         noteUnsafeRuleAttempt=noop,
         mapPairAt=fn _ => pairUnflagged,
         requeueGammaAt=fn _ => requeueTrackedGamma,
         recursivePremiseAt=fn _ => recursivePremise,
         mayUndoAt=fn _ => mayUndo,
         normAt=fn _ => norm,
         mergeUnsafe=appendPlain,
         initialFormulas=fn () => translate listUtil.no_checkpoint rule_cache,
         initialBranchOf=initSearchBranch freshToken own_last_first,
         cleanupRun=fn _ => ()}
      end

    val (instrumentEntry, noteInference, noteRuleInference,
         instrumentationResult, searchWorkers) =
      case instrumentation of
          Stats =>
            let
              val inferences = ref 0
              val maximum_resource_cost = ref 0
              fun inference () = inferences := !inferences + 1
              fun ruleInference lim =
                (inferences := !inferences + 1;
                 maximum_resource_cost :=
                   Int.max (!maximum_resource_cost, depth - lim))
              fun result () =
                (!inferences, !maximum_resource_cost, [],
                 zero_phase_statistics)
            in
              (fn brs =>
                 traceState trace_level depth (fn () => projectBranches brs),
               inference, ruleInference, result, plainWorkers)
            end
        | On {debug, checks} =>
            let
              val inferences = ref 0
              val maximum_resource_cost = ref 0
              val fullTrace = ref ([] : branch list list)
              val checkpoints = ref 0
              val candidates = ref 0
              val conversions = ref 0
              val safe_attempts = ref 0
              val unsafe_attempts = ref 0
              val unify_attempts = ref 0
              val unify_successes = ref 0
              val equality_attempts = ref 0
              val equality_successes = ref 0
              val literal_attempts = ref 0
              val literal_successes = ref 0
              val emergency_cleanups = ref 0

              (* Budgeted searches have no stop predicate. Pick the
                 callbacks once, keeping its exception handler out of
                 their innermost loops. *)
              val (checkpoint, normalize, apply) =
                case checks of
                    Poll stop =>
                      let
                        fun poll () =
                          (checkpoints := !checkpoints + 1;
                           if stop () handle exn => raise STOP_EXCEPTION exn
                           then raise INTERRUPTED else ())
                      in (poll, poll, fn () => ()) end
                  | Charge ({poll, ...}, _) =>
                      let
                        val {candidate, normalization, application} = poll
                      in
                        (candidate, normalization, application)
                      end

              fun entry brs =
                (checkpoint ();
                 if debug then
                    let val projected = projectBranches brs
                    in
                      fullTrace := projected :: !fullTrace;
                      traceState trace_level depth (fn () => projected)
                    end
                 else
                   traceState trace_level depth
                     (fn () => projectBranches brs))
              fun inference () =
                (apply ();
                 inferences := !inferences + 1)
              fun ruleInference lim =
                (apply ();
                 inferences := !inferences + 1;
                 maximum_resource_cost :=
                   Int.max (!maximum_resource_cost, depth - lim))

              fun candidate () =
                candidates := !candidates + 1
              fun conversion () =
                conversions := !conversions + 1
              val rule_monitor : blastRule.monitor =
                {candidate = candidate, conversion = conversion,
                 checkpoint = checkpoint}

              fun ruleAttempt attempts () =
                (attempts := !attempts + 1;
                 unify_attempts := !unify_attempts + 1)
              fun unificationSuccess () =
                unify_successes := !unify_successes + 1
              fun equalityAttempt () =
                equality_attempts := !equality_attempts + 1
              fun equalitySuccess () =
                equality_successes := !equality_successes + 1
              fun literalAttempt () =
                literal_attempts := !literal_attempts + 1
              fun literalSuccess () =
                literal_successes := !literal_successes + 1

              fun emergencyCleanup () =
                emergency_cleanups := !emergency_cleanups + 1

              (* Only INTERRUPTED may abandon state, and only because the
                 goal entry point created every prototerm reachable from the
                 search.  Predicate and continuation exceptions restore. *)
              fun cleanupException exn cleanup_state mark =
                case exn of
                    INTERRUPTED =>
                      (case cleanup_policy of
                           Restore =>
                             clearToWith emergencyCleanup cleanup_state mark
                         | AbandonOwned => ())
                  | _ =>
                      clearToWith emergencyCleanup cleanup_state mark

              fun checkpointRollbackWith check mark =
                check () handle exn =>
                  (cleanupException exn state mark; raise exn)

              val checkpointRollback = checkpointRollbackWith checkpoint

              fun phaseResult () : phase_statistics =
                {emergency_cleanup_assignments = !emergency_cleanups,
                 cooperative_checkpoints =
                   (case checks of
                        Poll _ => !checkpoints
                      | Charge (_, count) => count ()),
                 candidate_rules_enumerated = !candidates,
                 candidate_conversions_attempted = !conversions,
                 safe_rule_attempts = !safe_attempts,
                 unsafe_rule_attempts = !unsafe_attempts,
                 rule_unification_attempts = !unify_attempts,
                 rule_unification_successes = !unify_successes,
                 equality_substitution_attempts = !equality_attempts,
                 equality_substitution_successes = !equality_successes,
                 literal_close_attempts = !literal_attempts,
                 literal_close_successes = !literal_successes}
              fun result () =
                (!inferences, !maximum_resource_cost,
                 if debug then rev (!fullTrace) else [], phaseResult ())

              (* The workers below read the trail or, for unification,
                 restore the assignments they make on an exception.
                 Only assignments made earlier in this step still need
                 rolling back to its mark. *)
              fun at mark =
                if trailSize state = mark then checkpoint
                else fn () => checkpointRollback mark

              (* Branch variable lists are sets: initSearchBranch and
                 foldPremVars insert each variable at most once. With no
                 assignments vars_in_vars_measured simply reverses the
                 list. It polls once for the list cell, once for Var,
                 once per earlier variable and once for the dummy type.
                 Charge those polls together only if all fit. Otherwise
                 keep the exact point of refusal and rollback. *)
              fun live mark vars =
                let
                  fun ordinary () = vars_in_vars_measured (at mark) vars
                  fun batch (turn : searchBudget.turn) =
                    let
                      val left = #left turn ()
                      fun cost n total [] = SOME total
                        | cost n total (v :: vs) =
                            if isSome (!v) orelse
                               (case left of SOME k => k - total < n
                                           | NONE => false)
                            then NONE
                            else cost (n + 1) (total + n) vs
                    in
                      case cost 3 0 vars handle Overflow => NONE of
                          NONE => ordinary ()
                        | SOME total =>
                            (#candidates turn total;
                             List.rev vars)
                    end
                in
                  case checks of
                      Poll _ => ordinary ()
                    | Charge (turn, _) =>
                        if null vars then [] else batch turn
                end

              (* A stop predicate observes every poll. For a budget,
                 charge_many stops at exactly the first refused unit. *)
              fun close mark =
                let
                  val unify =
                    unifyMeasuredWith cleanupException (at mark) state
                  fun charge (turn : searchBudget.turn) units =
                    #candidates turn units
                    handle exn => (cleanupException exn state mark; raise exn)
                  val batch =
                    case checks of
                        Poll _ => NONE
                      | Charge (turn, _) => SOME (charge turn)
                in
                  tryTrackedCloseWith batch unify "tryTrackedCloseMeasured"
                end

              val measuredWorkers =
                {checkpointAt=checkpointRollback,
                 rollbackAt=fn mark =>
                   clearToMeasuredWith cleanupException checkpoint state
                     mark,
                 noteSafeRuleAttempt=ruleAttempt safe_attempts,
                 noteUnificationSuccess=unificationSuccess,
                 noteEqualityAttempt=equalityAttempt,
                 noteEqualitySuccess=equalitySuccess,
                 noteLiteralAttempt=literalAttempt,
                 noteLiteralSuccess=literalSuccess,
                 addVarsAt=fn mark =>
                   add_term_vars_measured (at mark),
                 varsInVarsAt=live,
                 foldPremVarsAt=fn mark =>
                   foldPremVarsMeasured (at mark),
                 unifyAt=fn mark =>
                   unifyMeasuredWith cleanupException (at mark) state,
                 mightUnifyAt=fn mark => mightUnifyMeasured (at mark),
                 (* Keep the polls for the whole prefix before examining
                    assignment shapes. *)
                 chosenAt=fn mark => guessedAt (at mark) state mark,
                 tryCloseAt=close,
                 pruneAt=fn mark =>
                   pruneMeasured (at mark) state pruned,
                 equalSubstAt=fn mark =>
                   equalTrackedSubstMeasured
                     (fn () => checkpointRollbackWith normalize mark),
                 joinMdAt=fn mark =>
                   joinTrackedMdMeasured (at mark),
                 negGoalsAt=fn mark =>
                   negOfTrackedGoalsMeasured (at mark),
                 mapNegLitsAt=fn mark =>
                   mapMeasured (at mark) negOfTracked,
                 existsGoalAt=fn mark =>
                   existsMeasured (at mark) isGoal,
                 addTrackedLitAt=fn mark =>
                   addTrackedLitMeasured (at mark),
                 appendUnsafeAt=fn mark =>
                   appendMeasured (at mark),
                 safeRulesFor=blastRule.safeRulesMeasured
                   rule_monitor rule_cache claset,
                 unsafeRulesFor=blastRule.unsafeRulesMeasured
                   rule_monitor rule_cache claset,
                 hasUnsafeRulesFor=blastRule.hasUnsafeRulesMeasured
                   rule_monitor rule_cache claset,
                 noteUnsafeRuleAttempt=ruleAttempt unsafe_attempts,
                 mapPairAt=fn mark =>
                   mapMeasured (at mark) (fn item => (item, false)),
                 requeueGammaAt=fn mark =>
                   requeueTrackedGammaMeasured (at mark),
                 recursivePremiseAt=fn mark =>
                   recursivePremiseMeasured (at mark),
                 mayUndoAt=fn mark =>
                   mayUndoMeasured (at mark),
                 normAt=fn mark =>
                   normMeasured
                     (fn () => checkpointRollbackWith normalize mark),
                 mergeUnsafe=appendMeasured checkpoint,
                 (* The search polls once per formula it takes in. *)
                 initialFormulas=fn () =>
                   mapMeasured checkpoint Lib.I
                     (translate checkpoint rule_cache),
                 initialBranchOf=initSearchBranchMeasured
                   checkpoint freshToken own_last_first,
                 cleanupRun=fn exn => cleanupException exn state 0}
            in
              (entry, inference, ruleInference, result, measuredWorkers)
            end

    val {checkpointAt,rollbackAt,noteSafeRuleAttempt,
         noteUnificationSuccess,noteEqualityAttempt,noteEqualitySuccess,
         noteLiteralAttempt,noteLiteralSuccess,addVarsAt,varsInVarsAt,
         foldPremVarsAt,unifyAt,mightUnifyAt,chosenAt,tryCloseAt,pruneAt,
         equalSubstAt,
         joinMdAt,negGoalsAt,mapNegLitsAt,existsGoalAt,addTrackedLitAt,
         appendUnsafeAt,safeRulesFor,unsafeRulesFor,hasUnsafeRulesFor,
         noteUnsafeRuleAttempt,
         mapPairAt,requeueGammaAt,recursivePremiseAt,mayUndoAt,normAt,
         mergeUnsafe,initialFormulas,initialBranchOf,
         cleanupRun} = searchWorkers

    val measured = case instrumentation of Stats => false | On _ => true

    (* Pruning and the inference that closes the branch restart together.
       A refusal in either must leave the count as it was on entry. *)
    fun closeBranch mark input infer =
      let val before_prune = !pruned
      in
        (pruneAt mark input before (infer (); closed := !closed + 1))
        handle exn as searchBudget.LimitReached _ =>
          (pruned := before_prune; raise exn)
      end

    fun lengthAt mark values =
      if measured then
        lengthMeasured (fn () => checkpointAt mark) values
      else List.length values

    (* The safe [rules] for a formula that they have not been tried on yet
       on the way to it, since the last of them that brought an unknown.
       What a rule before gave is on the branch: it gave the formula back,
       and would go on for ever. *)
    fun rulesLeft mark formula rules =
      let
        val checkpoint = fn () => checkpointAt mark
        fun left [] = rules
          | left ({opened, others} :: rest) =
              (checkpoint ();
               if aconvMeasured checkpoint (opened, trackedTerm formula)
               then others
               else left rest)
      in
        if seq.null rules then rules
        else left (#safe (accountOf formula))
      end

    fun among mark terms formula =
      let val checkpoint = fn () => checkpointAt mark
      in
        existsMeasured checkpoint (fn term =>
            aconvMeasured checkpoint (term, trackedTerm formula)) terms
      end
    (* Whether safe rules opened the formula before that. *)
    fun openedEarlier mark formula =
      among mark (#earlier (accountOf formula)) formula
    (* Whether the rule that opened [literal] asks for [formula]. *)
    fun asksFor mark literal formula =
      among mark (#asked (accountOf formula)) literal

    (* The same literals and the same queue, read through what the unknowns
       are bound to, with the same formulas to duplicate, and with no less
       spent on any of them in the first.  A branch that meets a state of
       its own again has gained nothing since: whatever closes it now would
       have closed it there, with no less depth left and no unknown bound
       that was not. *)
    fun sameState mark
          ({count = count1, lits = lits1, queue = queue1} : branch_state)
          ({count = count2, lits = lits2, queue = queue2} : branch_state) =
      let
        val checkpoint = fn () => checkpointAt mark
        fun same (formula1, formula2) =
          (checkpoint ();
           spentOn formula1 >= spentOn formula2 andalso
           aconv (negOfGoal (trackedTerm formula1),
                  negOfGoal (trackedTerm formula2)))
        fun queued ((formula1, md1), (formula2, md2)) =
          md1 = (md2 : bool) andalso same (formula1, formula2)
      in
        count1 = count2 andalso
        ListPair.allEq queued (queue1, queue2) andalso
        List.all
          (fn lit => List.exists (fn other => same (lit, other)) lits2) lits1
      end

    fun openedBefore mark lits formula =
      existsMeasured (fn () => checkpointAt mark)
        (fn lit =>
           isOpened lit andalso spentOn lit <= spentOn formula andalso
           aconv (trackedTerm lit, trackedTerm formula))
        lits

    fun applicableRules mark term rules =
      seq.filter
        (fn template =>
           mightUnifyAt mark
             (blastRule.templatePattern template, term))
        rules

    fun onlyOne rules = length (seq.take 2 rules) = 1

    (* Whether the formulas of [premise], added to a branch, only stand
       there beside the others: none of them, and nothing that the safe
       rules or an instance make of them in up to [levels] steps, splits
       the branch or is an equation, which would rewrite the others.  Rules
       that give several formulas each could make that a search of its own;
       one that is not over after 50 formulas counts as a no, which only
       charges the branch for the step. *)
    fun standBeside mark vars levels premise =
      let
        val left = ref 50
        fun stands levels term =
          !left > 0 andalso
          let
            val _ = left := !left - 1
            val _ = checkpointAt mark
            val here = trailSize state
            val term = normAt mark term
            val equation = substitutes (fn () => checkpointAt mark) term
            (* Lookahead can change the order before a depth cutoff
               in the search itself. A bounded introduction turn may
               then run out of polls before reaching the cheaper rule. *)
            fun plain premise =
              if levels > 0 then List.all (stands (levels - 1)) premise
              else (if order = Introduce then cut := true else (); false)
            fun disturbs concerns copy template =
              let
                val rule : tableau_rule = copy template
                val pattern = #pattern rule
                val disturbing =
                  unifyAt mark (addVarsAt mark (pattern, []), pattern, term)
                  andalso concerns rule andalso
                  (case #premises rule of
                       [] => false
                     | [premise] => not (plain premise)
                     | _ => true)
              in
                rollbackAt here; disturbing
              end
            fun undisturbed concerns {rules, copy} =
              seq.null
                (seq.filter (disturbs concerns copy)
                   (applicableRules mark term rules))
            fun instantiates (rule : tableau_rule) =
              let val old_vars = varsInVarsAt mark vars
              in
                not (sameVarsWith (fn () => checkpointAt mark)
                       (old_vars,
                        foldPremVarsAt mark (#premises rule) old_vars))
              end
          in
            not equation andalso
            undisturbed (fn _ => true) (safeRulesFor vars term) andalso
            undisturbed instantiates (unsafeRulesFor vars term)
          end
      in
        List.all (stands levels) premise
      end

    (* Whether the unsafe step on [formula] would bind no unknown, bring
       none and only add formulas, with no other rule to try. *)
    fun opensAlone mark vars levels formula =
      let
        val formula =
          withTrackedTerm (normAt mark (trackedTerm formula)) formula
        val {rules, copy} = unsafeRulesFor vars (trackedTerm formula)
        val applicable = applicableRules mark (trackedTerm formula) rules
      in
        onlyOne applicable andalso
        let
          val rule : tableau_rule = copy (seq.hd applicable)
          val pattern = #pattern rule
          val old_vars = varsInVarsAt mark vars
          val opens =
            ruleHasCompatibleMajor rule formula andalso
            unifyAt mark
              (addVarsAt mark (pattern, []), pattern, trackedTerm formula)
            andalso trailSize state = mark andalso
            sameVarsWith (fn () => checkpointAt mark)
              (old_vars, foldPremVarsAt mark (#premises rule) old_vars)
            andalso
            (case #premises rule of
                 [] => true
               | [premise] =>
                   standBeside mark vars levels premise
               | _ => false)
        in
          rollbackAt mark; opens
        end
      end

    (* The instantiation penalty counts a formula's rules, which converts
       them all; an ordinary search counts them only when a rule binds a
       variable.  Measured search counts at once, polling at each. *)
    fun ruleCountAt mark rules =
      if measured then
        let
          fun count items total =
            case seq.cases items of
                NONE => total
              | SOME (_, rest) => (checkpointAt mark; count rest (total + 1))
          val total = count rules 0
        in
          fn () => total
        end
      else
        let val count = Portable.HOLSusp.delay (fn () => seq.length rules)
        in fn () => Portable.HOLSusp.force count end

    (* Measured search polls at each pending branch while counting them. *)
    val branchCountAt =
      case instrumentation of
          Stats => (fn _ => fn count => fn _ => count)
        | On _ => (fn mark => fn _ => fn branches => lengthAt mark branches)

    (* Siblings inherit the same branch lists.  Unmeasured search computes
       them once for all premises; measured search recomputes them for each
       premise, polling every time. *)
    fun shareForPremises prems compute =
      case (instrumentation, prems) of
          (Stats, _ :: _ :: _) =>
            let val shared = Portable.HOLSusp.delay compute
            in fn () => Portable.HOLSusp.force shared end
        | _ => compute

    val prepared =
      SOME (initialFormulas ())
      handle INTERRUPTED => NONE
           | STOP_EXCEPTION exn => (cleanupRun exn; raise exn)
           | exn => (cleanupRun exn; raise exn)

    fun remember branches history =
      if keep_history then branches :: history else history

    fun proofOf (tacs, trace) =
      {script = rev tacs,
       trace = map projectBranches (rev trace),
       depth = depth,
       branches_created = !created,
       branches_closed = !closed,
       choices_pruned = !pruned,
       goal_frees = blastRule.goalFrees rule_cache}

    (* Every alternative is in tail position. Keep its failure handler
       here rather than on the ML stack: a proof with many siblings can
       have thousands of handlers around the last one, even at depth 1.
       A yield keeps them all; backtracking pops them to the one that
       takes the exception. *)
    val pending = ref []
    fun protect action =
      let
        fun recover exn =
          case !pending of
              [] => raise exn
            | handler :: rest =>
                (pending := rest;
                 case handler exn of
                     SOME work => Next work
                   | NONE => recover exn)
        fun loop work =
          case work () handle YIELDED => raise YIELDED | exn => recover exn of
              Next next => loop next
            | Done result => result
      in loop action end

    (* A budget limit reached between two prv calls has rolled the trail
       back to the entry mark. Restart that action with precisely the
       assignments with which it was started. Its recovery runs outside
       the handler, with the assignments at the time of recovery. *)
    fun restartable mark work () =
      let
        val assignments =
          if trailSize state = mark then [] else assignmentsSince state mark
      in
        work ()
        handle searchBudget.LimitReached limit =>
          suspend (SOME limit) (fn () =>
            (restoreAssignments state (mark, assignments);
             restartable mark work ()))
      end

    (* A phase needs a restart point, but only an alternative needs a
       handler on the backtracking stack. *)
    fun phase mark action =
      if resumable then Next (restartable mark action) else action ()

    fun preserve mark handler action =
      let
        val recover =
          if resumable then Option.map (restartable mark) o handler
          else handler
      in
        pending := recover :: !pending;
        phase mark action
      end

    (* The rule loop both expansion arms share.  [fire] receives each rule
       that unified with [formula]; [limAfter unchanged] is the child's
       depth bound, [unchanged] when the unifier bound nothing, and [next]
       rolls back and tries the remaining rules. *)
    fun tryRules {mark, formula, lim, rule_count, copy, noteAttempt, fire} =
      let
        (* A copy is made only of a rule whose pattern could unify with
           the formula: most candidates fail at once, and copying them
           would be most of the search's work. *)
        fun deeper rules =
          case seq.cases rules of
              NONE => raise NEWBRANCHES
            | SOME (template, other) =>
                if not (mightUnifyAt mark
                          (blastRule.templatePattern template,
                           trackedTerm formula))
                then (noteAttempt (); deeper other)
                else
                let
                  val rule : tableau_rule = copy template
                  val _ = checkpointAt mark
                  val pattern = #pattern rule
                  val compatible = ruleHasCompatibleMajor rule formula
                  (* Measured attempts collect the pattern's variables,
                     polling, even when the major cannot match. *)
                  val rule_vars =
                    if compatible orelse measured then
                      addVarsAt mark (pattern, [])
                    else []
                  val _ = checkpointAt mark
                  val _ = noteAttempt ()
                in
                  if not compatible then
                    deeper other
                  else if not
                       (unifyAt mark
                          (rule_vars, pattern, trackedTerm formula)) then
                    (noteRefused (!attempted) [trackedTerm formula];
                     deeper other)
                  else
                    let
                      val _ = noteUnificationSuccess ()
                      val _ = checkpointAt mark
                      val updated = mark < trailSize state
                      val _ =
                        if updated andalso not (null (#premises rule))
                           andalso not (null (!attempted)) then
                          noteValueServes (!attempted)
                            (List.take
                               (trailVars state, trailSize state - mark))
                        else ()
                      fun limAfter unchanged =
                        if updated then
                          lim - instantiationPenalty (rule_count ()) -
                          (if chosenAt mark rule_vars then 1 else 0)
                        else unchanged
                    in
                      fire {rule = rule, other = other, updated = updated,
                            limAfter = limAfter,
                            next = fn () => (rollbackAt mark; deeper other)}
                    end
                end
      in
        deeper
      end

    (* A premise's tracked formulae and the assumptions it introduces. *)
    fun premiseChild mark account (premise, hidden) =
      let
        val _ = checkpointAt mark
        val (tracked, visible_introduced) =
          trackPremise freshToken account premise
      in
        (tracked, addHiddenAssumption freshToken hidden visible_introduced)
      end

    fun premiseBranches (rule : tableau_rule) child brs prems =
      let
        fun make (premise :: rest) (hidden :: more) =
              child (premise, hidden) :: make rest more
          | make _ _ = brs
      in
        make prems (#hidden_assumptions rule)
      end

    fun contraposing mark formula prems (lits, levels) =
      let val checkpoint = fn () => checkpointAt mark
      in
        not (isGoal (trackedTerm formula)) andalso
        existsMeasured checkpoint (existsGoalAt mark) prems andalso
        branchHasTokenlessGoal checkpoint (lits, levels)
      end

    (* Contrapose before the rule fires rather than after: ccontr moves the
       conclusion, and the conclusion is this branch's goal only until the
       rule replaces it.  [restore] puts the expanded formula back, so
       restarting on the result re-selects this same rule. *)
    fun contraposedBranch mark
          {lits, levels, restore, vars, lim, assumptions, states} :
          search_branch =
      let
        val (lits', levels', assumptions') =
          contraposeGoals (fn () => checkpointAt mark) freshToken
            (lits, levels, assumptions)
        val pairs' = restore levels'
        val _ = rollbackAt mark
      in
        {pairs = pairs', lits = lits', vars = vars, lim = lim,
         assumptions = assumptions',
         states = states}
      end

    (* Two positive assumptions cannot close a branch. A rule can add
       many such literals at the front of the same list. Remember where
       that prefix ended, so the next positive formula need only look at
       the new literals. Like [contradictory], inspect the outer constructor
       only: assignments and backtracking cannot change it. Measured runs
       still poll and count every attempt. *)
    val last_prefix = ref ([], [])
    fun closingAgainst formula lits =
      let
        fun positive f =
          let val term = trackedTerm f
          in not (isGoal term orelse isNot term) end
        val (last, after) = !last_prefix
        fun skip [] = []
          | skip (items as lit :: rest) =
              if Portable.pointer_eq (items, last) then after
              else if positive lit then skip rest else items
      in
        if measured orelse not (positive formula) then lits
        else
          let val remaining = skip lits
          in last_prefix := (lits, remaining); remaining end
      end

    fun prv input =
      if not resumable then advance 0 (!attempted) (!followed) input
      else Next (fn () =>
        let
          val entry_mark = trailSize state
          val entry_attempted = !attempted
          val entry_followed = !followed
        in
          advance entry_mark entry_attempted entry_followed input
          handle searchBudget.LimitReached limit =>
                   (clearTo state entry_mark;
                    suspend (SOME limit) (fn () =>
                      (attempted := entry_attempted;
                       followed := entry_followed;
                       prv input)))
               | TURN_OVER =>
                   (* [step] has not changed the tableau. *)
                   suspend NONE (fn () => prv input)
        end)
    and advance entry_mark entry_attempted entry_followed
          (tacs, trace, choices, open_count, brs) =
      let
        (* The splits whose last sibling has not yet closed. *)
        fun leave (stack as ({finish, ...} : attempted_split) :: rest) =
              (case (finish, brs) of
                   (next :: _, current :: _) =>
                     if Portable.pointer_eq (next, current) then leave rest
                     else stack
                 | _ => stack)
          | leave [] = []
      in
      (step
         {orders_differ = !had_order, open_branches = open_count,
          only_safe =
            case brs of
                ({states, ...} : search_branch) :: _ => null states
              | [] => false};
       instrumentEntry brs;
       (if null entry_followed then () else followed := leave entry_followed);
       (case (entry_attempted, brs) of
            ((split as {follower, ...}) :: rest, current :: _) =>
              if Portable.pointer_eq (follower, current) then
                (attempted := rest; followed := split :: !followed)
              else ()
          | _ => ());
       case brs of
          [] =>
            preserve entry_mark
              (fn PROOF_FAILED =>
                    SOME (fn () =>
                      (traceUtil.trace trace_level 1
                         (fn () =>
                            "PROOF FAILED for depth " ^ Int.toString depth);
                       backtrack choices))
                | _ => NONE)
              (fn () => Done (cont (proofOf (tacs, trace))))
        | brs0 as
            ({pairs = (((formula, md) :: safe, unsafe) :: pairs),
              lits, vars, lim, assumptions, states} : search_branch) :: brs =>
            let
              exception PRV
              val mark = trailSize state
              val branches = branchCountAt mark open_count brs0
              val next_vars = remainingVars brs
              val taken = isTaken formula
              val formula =
                withRole (if taken then Taken else Whole)
                  (withTrackedTerm (normAt mark (trackedTerm formula)) formula)
              val {rules, copy} =
                if order = Introduce andalso
                   blastRule.has_pseudo_rules true (trackedTerm formula)
                then blastRule.introductions (fn () => checkpointAt mark)
                       rule_cache vars (trackedTerm formula)
                else safeRulesFor vars (trackedTerm formula)
              val rules =
                if taken then seq.empty else rulesLeft mark formula rules
              (* With other values for the unknowns in between they may
                 give more, but each time is charged. *)
              val has_rules = not (seq.null rules)
              val again = has_rules andalso openedEarlier mark formula
              val rule_count = ruleCountAt mark rules

              val spent = spentOn formula

              fun child assumptionsFor negated duplicate lits account
                    (vars', lim')
                    (premise, hidden) =
                let
                  val asked = existsGoalAt mark premise
                  val account =
                    if duplicate andalso asked then askedFor formula account
                    else account
                  val (tracked, introduced) =
                    premiseChild mark account (premise, hidden)
                  val joined = joinMdAt mark md tracked
                  val child_assumptions = assumptionsFor introduced
                in
                  if asked then
                    let val (negated_pairs, negated_lits) = negated ()
                    in
                      {pairs = (joined, []) :: negated_pairs,
                       lits = negated_lits, vars = vars', lim = lim',
                       assumptions = child_assumptions,
                       states = states}
                    end
                  else
                    {pairs =
                       (joined, []) :: (safe, unsafe) :: pairs,
                     lits = lits, vars = vars', lim = lim',
                     assumptions = child_assumptions,
                     states = states}
                end

              fun fire {rule : tableau_rule, other, updated, limAfter, next} =
                let
                  val prems = #premises rule
                  val unified = trailSize state
                  val lim' = limAfter lim
                  val vars0 = varsInVarsAt mark vars
                  val choices' = Choice (mark, branches, PRV) :: choices
                  val major =
                    ruleMajor safeRuleOrigin rule formula assumptions
                  val contraposing =
                    contraposing mark formula prems
                      (lits, (safe, unsafe) :: pairs)

                  fun restore ((safe', unsafe') :: rest) =
                        ((formula, md) :: safe', unsafe') :: rest
                    | restore [] = []

                  (* The splits attempted around this one, and whether a
                     value would have served this one's leader. *)
                  val around = !attempted
                  val around_followed = !followed
                  val value_serves = ref false
                  val leads = if contraposing then [] else sharedLeads prems
                  val within = useLeaders [trackedTerm formula] around

                  fun descend limit variant =
                    let
                      val prems' = #premises variant
                      val vars' = foldPremVarsAt mark prems' vars0
                      (* The branch may close with the assumption the rule
                         takes, as it stands or once an equation has changed
                         it, but not where the rule only takes a connective
                         apart. *)
                      val duplicate =
                        ruleIsElim variant andalso not (givesParts variant)
                      val tacs' =
                        SafeRule
                          {rule = variant, updated = updated,
                           duplicate = duplicate, major = major} :: tacs
                    in
                      if null prems' then
                        let
                          val choices'' =
                            closeBranch mark (branches, next_vars, choices')
                              (fn () => noteRuleInference (limit - spent))
                        in
                          attempted := within;
                          prv (tacs', remember brs0 trace, choices'',
                               branches - 1, brs)
                        end
                      else if limit < spent then
                        (cut := true; rollbackAt mark; raise NEWBRANCHES)
                      else
                        let
                          val assumptionsFor =
                            childAssumptions safeChildOrigin variant duplicate
                              formula assumptions
                          val brings_unknown =
                            updated orelse
                            not (sameVarsWith (fn () => checkpointAt mark)
                                   (vars0, vars'))
                          val lits_beside =
                            if duplicate then
                              addTrackedLitAt mark
                                (withRole Taken formula, lits)
                            else lits
                          val negated = shareForPremises prems' (fn () =>
                            (negGoalsAt mark ((safe, unsafe) :: pairs),
                             mapNegLitsAt mark lits_beside))
                          val children =
                            premiseBranches variant
                              (child assumptionsFor negated duplicate
                                 lits_beside
                                 (safelyOpened
                                    {rule = variant, others = other,
                                     again = again,
                                     brings_unknown = brings_unknown}
                                    formula)
                                 (vars', limit))
                              brs prems'
                          val count = lengthAt mark prems'
                          val _ =
                            case (leads, prems', children) of
                                (_ :: _, leader :: siblings,
                                 _ :: follower :: _) =>
                                  attempted :=
                                    {follower = follower, leader = leader,
                                     siblings = siblings,
                                     value_serves = value_serves,
                                     mark = unified, finish = brs,
                                     retried =
                                       if Portable.pointer_eq
                                            (variant, rule)
                                       then NONE
                                       else
                                         retriedSplit
                                           (prems,
                                            {pairs = (safe, unsafe) :: pairs,
                                             lits = lits, vars = vars,
                                             lim = lim,
                                             assumptions = assumptions,
                                             states = states}
                                            :: brs)
                                           prems'}
                                    :: within
                              | _ => attempted := within
                        in
                          noteRuleInference (limit - spent);
                          created := !created + count - 1;
                          prv (tacs', remember brs0 trace, choices',
                               branches + count - 1, children)
                        end
                    end

                  (* A safe rule that instantiated nothing is not taken
                     back, except where it was used for a universal or an
                     implication the goal starts with: [CC ==> !w. Bb w]
                     may ask for what has no proof where the search's own
                     step leads to one, [!x. Bb x] being a rule or an
                     assumption.  Below another step the alternatives of
                     nested universals would multiply. *)
                  fun other_way () =
                    updated orelse
                    not (own_step rule) andalso
                    blastRule.has_pseudo_rules true
                      (trackedTerm formula) andalso
                    (List.all
                       (fn SafeRule {rule, ...} => own_step rule
                         | _ => false) tacs orelse
                     (blocked := true; false))

                  fun exhausted () =
                    (attempted := around; followed := around_followed;
                     if other_way () then next () else backtrack choices)

                  (* Sibling branches that share an unbound variable are
                     not independent: whichever is attempted first decides
                     the variable and the other inherits that decision.
                     Both orders are equally safe, so which sibling leads
                     is a genuine choice, and on failure the split is
                     retried with each of the others leading.

                     It is retried only if a value of the unknown could
                     have served the leader better than the unknown open
                     ([value_serves]).  Otherwise the leader, searched on
                     with the unknown open after each closing the
                     follower failed, has tried all that a retry would
                     try with a value, and retrying would repeat that
                     search under every split nested in it, which
                     Isabelle's blast, retrying no split, never does:
                     [z IN A /\ (!y. y IN A ==> y = c ==> c IN B) ==>
                     ?x. x IN B /\ x = c] took 55 s to depth 20 against
                     Isabelle's 0.2 s.

                     Nor is it retried if it only copies a split that is
                     being retried ([copiesSplit]) and whose new leader is
                     searched on, not yet used ([retriedSplit]): the values
                     that would close this one then close that one, which is
                     still to be tried with them at no less depth. *)
                  fun retry _ [] = exhausted ()
                    | retry retry_lim (index :: rest) =
                        (* Rotation constructs a kernel theorem. *)
                        case (blastRule.forget rule_cache;
                              blastRule.rotatePremises index rule) of
                            NONE => retry retry_lim rest
                          | SOME variant =>
                              (rollbackAt unified;
                               attempted := around;
                               followed := around_followed;
                               preserve entry_mark
                                 (fn PRV =>
                                       SOME (fn () => retry retry_lim rest)
                                   | _ => NONE)
                                 (fn () => descend retry_lim variant))

                  (* A branch pays for reordering out of its remaining
                     depth, at the same price as an instantiating safe
                     rule. *)
                  fun retry_split () =
                    let
                      val retry_lim =
                        lim' - instantiationPenalty (rule_count ())
                    in
                      rollbackAt unified;
                      if not (!value_serves) orelse
                         List.exists
                           (fn {retried = SOME {copied, ...}, ...}
                                 : attempted_split => copied prems
                             | _ => false) within then
                        exhausted ()
                      else if retry_lim < spent then
                        (cut := true; exhausted ())
                      else retry retry_lim leads
                    end
                in
                  if contraposing then
                    prv
                      (DeferGoal :: tacs, remember brs0 trace, choices,
                       open_count,
                       contraposedBranch mark
                         {lits = lits, levels = (safe, unsafe) :: pairs,
                          restore = restore, vars = vars, lim = lim,
                          assumptions = assumptions,
                          states = states} :: brs)
                  else
                    preserve entry_mark
                      (fn PRV => SOME retry_split
                        | _ => NONE)
                      (fn () => descend lim' rule)
                end

              fun deeper () =
                tryRules
                  {mark = mark, formula = formula, lim = lim,
                   rule_count = rule_count, copy = copy,
                   noteAttempt = noteSafeRuleAttempt, fire = fire} rules

              (* The formula closes against each literal in turn, then
                 against each formula queued at each level, safe before
                 unsafe; when all are tried, the rules follow.  A closing
                 that the search backtracks over resumes with the next
                 candidate.  A resumable search restarts a suspended
                 phase from its start, so the levels and the rules are
                 each a phase of their own. *)
              val close = tryCloseAt mark assumptions
              fun attempt literal =
                (checkpointAt mark;
                 noteLiteralAttempt ();
                 case close (formula, literal) of
                     Incompatible => NONE
                   | Missed =>
                       (if undecided (!attempted) andalso
                           mightClose (formula, literal)
                        then
                          noteRefused (!attempted)
                            [trackedTerm formula, trackedTerm literal]
                        else ();
                        NONE)
                   | Closed step =>
                       if (taken orelse isTaken literal)
                          andalso mark < trailSize state
                          andalso not (asksFor mark literal formula)
                       then
                         (noteRefused (!attempted)
                            [trackedTerm formula, trackedTerm literal];
                          rollbackAt mark; NONE)
                       else SOME step)

              fun closedBy (literal, step) resume =
                let
                  val around = !attempted
                  val around_followed = !followed
                  val _ = noteLiteralSuccess ()
                  val _ = checkpointAt mark
                  val choices' =
                    closeBranch mark
                      (branches, next_vars,
                       Choice (mark, branches, PRV) :: choices)
                      noteInference
                in
                  attempted :=
                    useLeaders [trackedTerm formula, trackedTerm literal]
                      around;
                  preserve entry_mark
                    (fn PRV =>
                          SOME (fn () =>
                            (rollbackAt mark; attempted := around;
                             followed := around_followed; resume ()))
                      | _ => NONE)
                    (fn () =>
                      prv
                        (step :: tacs, remember brs0 trace, choices',
                         branches - 1, brs))
                end

              fun closeLits [] =
                    phase entry_mark
                      (fn () => closeLevels ((safe, unsafe) :: pairs))
                | closeLits (literal :: rest) =
                    case attempt literal of
                        NONE => closeLits rest
                      | SOME step =>
                          closedBy (literal, step)
                            (fn () => closeLits rest)

              and closeLevels [] =
                    if has_rules then
                      preserve entry_mark
                        (fn NEWBRANCHES => SOME fallback | _ => NONE)
                        deeper
                    else phase entry_mark fallback
                | closeLevels ((level_safe, level_unsafe) :: rest) =
                    (checkpointAt mark;
                     closeSafe level_safe level_unsafe rest)

              and closeSafe [] level_unsafe rest =
                    closeUnsafe level_unsafe rest
                | closeSafe ((queued, _) :: items) level_unsafe rest =
                    (case attempt queued of
                         NONE => closeSafe items level_unsafe rest
                       | SOME step =>
                           closedBy (queued, step)
                             (fn () => closeSafe items level_unsafe rest))

              and closeUnsafe [] rest = closeLevels rest
                | closeUnsafe ((queued, _) :: items) rest =
                    (case attempt queued of
                         NONE => closeUnsafe items rest
                       | SOME step =>
                           closedBy (queued, step)
                             (fn () => closeUnsafe items rest))

              and fallback () =
                if taken orelse
                   not (hasUnsafeRulesFor vars (trackedTerm formula))
                then
                  prv
                    (tacs, remember brs0 trace, choices, open_count,
                     {pairs = (safe, unsafe) :: pairs,
                      lits = addTrackedLitAt mark (formula, lits),
                      vars = vars, lim = lim,
                      assumptions = assumptions,
                      states = states} :: brs)
                else
                  let
                    val goal_formula = isGoal (trackedTerm formula)
                    val (deferred, assumptions') =
                      if goal_formula then
                        let
                          val token = freshToken ()
                          val term = negOfGoal (trackedTerm formula)
                          val _ = negated := Redblackset.add (!negated, token)
                        in
                          (unopened (accountOf formula) (term, SOME token),
                           (token, term) :: assumptions)
                        end
                      else (negOfTracked formula, assumptions)
                  in
                    prv
                      ((if goal_formula then DeferGoal :: tacs
                        else tacs),
                       remember brs0 trace, choices, open_count,
                       {pairs =
                          (safe,
                           if openedBefore mark lits deferred then unsafe
                           else
                             queued (appendUnsafeAt mark) states unsafe
                               [(deferred, md)]) :: pairs,
                        lits = lits, vars = vars, lim = lim,
                        assumptions = assumptions',
                        states = states} :: brs)
                  end

              fun cascade () =
                let
                  val _ = checkpointAt mark
                  val _ =
                    if undecided (!attempted) then
                      noteValueServes (!attempted)
                        (unknownsNeeded (trackedTerm formula))
                    else ()
                  val _ = noteEqualityAttempt ()
                  val result =
                    SOME (equalSubstAt mark
                      (formula,
                       {pairs = (safe, unsafe) :: pairs,
                        lits = lits, vars = vars, lim = lim,
                        assumptions = assumptions, states = states}))
                    handle DEST_EQ => NONE
                in
                  case result of
                      NONE =>
                        phase entry_mark
                          (fn () => closeLits (closingAgainst formula lits))
                    | SOME (equality, changed, side, substituted) =>
                        (attempted :=
                           useLeaders [trackedTerm formula] (!attempted);
                         noteSubstitution (!attempted);
                         noteDecided state (!followed);
                         noteEqualitySuccess ();
                         noteInference ();
                         prv
                           (HypSubst
                              {equality = equality, changed = changed,
                               side = side} :: tacs,
                            remember brs0 trace, choices, open_count,
                            substituted :: brs))
                end
            in
              if lim < 0 then (cut := true; backtrack choices)
              else phase entry_mark cascade
            end
        | ({pairs = ([], unsafe) :: (safe, unsafe') :: pairs,
            lits, vars, lim, assumptions, states} : search_branch) :: brs =>
            let
              val merged = queued mergeUnsafe states unsafe unsafe'
            in
              prv
                (tacs, trace, choices, open_count,
                 {pairs = (safe, merged) :: pairs,
                  lits = lits, vars = vars, lim = lim,
                  assumptions = assumptions,
                  states = states} :: brs)
            end
        | brs0 as
            ({pairs = [([], (formula, md) :: unsafe)],
              lits, vars, lim, assumptions, states} : search_branch) :: brs =>
            let
              exception PRV
              val mark = trailSize state
              val formula =
                withTrackedTerm (normAt mark (trackedTerm formula)) formula
              val spent = spentOn formula
              val state_here =
                {count = length lits, lits = lits,
                 queue = (formula, md) :: unsafe}
              val {rules, copy} = unsafeRulesFor vars (trackedTerm formula)
              val rule_count = ruleCountAt mark rules
              val branches = branchCountAt mark open_count brs0

              val applicable = applicableRules mark (trackedTerm formula) rules

              (* A formula that had fewer turns and can be opened at its own
                 cost too comes before this one, so that formulas that go
                 on for ever do not keep the others waiting. *)
              fun waited_long () =
                own_last_first andalso turnsOf formula > depth
              fun cheaper passed ((entry as (other, _)) :: rest) =
                    if turnsOf other < turnsOf formula andalso
                       (waited_long () orelse opensAlone mark vars lim other)
                    then SOME (entry, List.revAppend (passed, rest))
                    else cheaper (entry :: passed) rest
                | cheaper _ [] = NONE
              fun next_turn () =
                if spent = 0 orelse seq.null applicable then NONE
                else cheaper [] unsafe

              fun child (lits, assumptionsFor, vars', pattern, requeued,
                         negated, lim', account')
                    (premise, hidden) =
                let
                  val _ = checkpointAt mark
                  val (tracked, introduced) =
                    premiseChild mark account' (premise, hidden)
                  val safe' = mapPairAt mark tracked
                  val unsafe' = requeued ()
                  val lits' =
                    if existsGoalAt mark premise then
                      negated ()
                    else lits
                  val pairs' =
                    if recursivePremiseAt mark pattern premise then
                      [(safe', unsafe')]
                    else [(safe', []), ([], unsafe')]
                  val child_assumptions = assumptionsFor introduced
                in
                  {pairs = pairs', lits = lits',
                   vars = vars', lim = lim',
                   assumptions = child_assumptions,
                   states = state_here :: states}
                end

              fun fire {rule : tableau_rule, other, updated, limAfter, next} =
                let
                  val pattern = #pattern rule
                  val prems = #premises rule
                  val old_vars = varsInVarsAt mark vars
                  val new_vars = foldPremVarsAt mark prems old_vars
                  val around = !attempted
                  val around_followed = !followed
                  (* A step that binds no unknown and brings none, where no
                     other rule could apply however the unknowns are bound:
                     done again it would give the same formulas, up to the
                     names of parameters.  So the formula is [opened]. *)
                  val once =
                    sameVarsWith (fn () => checkpointAt mark)
                      (old_vars, new_vars) andalso
                    not updated andalso
                    onlyOne applicable
                  val duplicate = md orelse once
                  fun may_undo () =
                    mayUndoAt mark
                      {other_rules = not (seq.null other),
                       updated = updated,
                       old_vars = old_vars,
                       new_vars = new_vars}
                  (* Where such a step does no more than add formulas, only
                     they are charged for it, and so are the steps from
                     there on that would not be undone.  So the search
                     without it has fewer formulas, each with no more
                     depth, and failing below the step is failing there
                     too: every step below that the branch is charged for
                     can be undone. *)
                  val adds_only =
                    (case prems of
                         [premise] =>
                           (once orelse spent > 0 andalso not (may_undo ()))
                           andalso
                           standBeside mark new_vars lim premise
                       | _ => false)
                  val (lim', account') =
                    if adds_only then (lim, chargeTo (accountOf formula))
                    else (limAfter (lim - 1), accountOf formula)
                  val spent' = #spent account'
                  val undo =
                    not adds_only andalso (spent > 0 orelse may_undo ())
                  val major =
                    ruleMajor unsafeRuleOrigin rule formula assumptions
                  val step =
                    UnsafeRule
                      {rule = rule, updated = updated,
                       duplicate = duplicate, major = major}
                  val contraposing =
                    contraposing mark formula prems (lits, [])

                  fun descend () =
                    if killsAllAlternatives (lim' - spent') prems then
                      (cut := true; rollbackAt mark; raise NEWBRANCHES)
                    else
                      let
                        val children =
                          if null prems then brs
                          else
                            let
                              val assumptionsFor =
                                childAssumptions unsafeChildOrigin rule
                                  duplicate formula assumptions
                              val requeued = shareForPremises prems (fn () =>
                                requeueGammaAt mark
                                  (withAccount account' formula, md) unsafe
                                  (md andalso not once))
                              val lits =
                                if once then
                                  addTrackedLitAt mark
                                    (withRole Opened formula, lits)
                                else lits
                              val negated = shareForPremises prems (fn () =>
                                mapNegLitsAt mark lits)
                            in
                              premiseBranches rule
                                (child
                                   (lits, assumptionsFor, new_vars,
                                    pattern, requeued, negated, lim',
                                    account'))
                                brs prems
                            end
                        val count = lengthAt mark prems
                      in
                        if null states andalso
                           orders_differ ((formula, md) :: unsafe)
                        then had_order := true
                        else ();
                        noteRuleInference (lim' - spent');
                        attempted := useLeaders [trackedTerm formula] around;
                        if null prems then closed := !closed + 1
                        else created := !created + count - 1;
                        prv
                          (step :: tacs, remember brs0 trace,
                           Choice (mark, branches, PRV) :: choices,
                           branches + count - 1,
                           children)
                      end
                in
                  if contraposing then
                    prv
                      (DeferGoal :: tacs, remember brs0 trace, choices,
                       open_count,
                       contraposedBranch mark
                         {lits = lits, levels = [],
                          restore = fn _ => [([], (formula, md) :: unsafe)],
                          vars = vars, lim = lim,
                          assumptions = assumptions,
                          states = states} :: brs)
                  else
                    preserve entry_mark
                      (fn PRV =>
                            SOME (fn () =>
                              (attempted := around;
                               followed := around_followed;
                               if undo then next ()
                               else backtrack choices))
                        | _ => NONE)
                      descend
                end

              val deeper =
                tryRules
                  {mark = mark, formula = formula, lim = lim,
                   rule_count = rule_count, copy = copy,
                   noteAttempt = noteUnsafeRuleAttempt, fire = fire}

              fun without () =
                prv
                  (tacs, remember brs0 trace, choices, open_count,
                   {pairs = [([], unsafe)], lits = formula :: lits,
                    vars = vars, lim = lim, assumptions = assumptions,
                    states = states} :: brs)

            in
              if lim < 1 then (cut := true; backtrack choices)
              else if lim < spent + 1 then (cut := true; without ())
              else
                case next_turn () of
                    SOME (first, rest) =>
                      prv
                        (tacs, trace, choices, open_count,
                         {pairs = [([], first :: (formula, md) :: rest)],
                          lits = lits, vars = vars, lim = lim,
                          assumptions = assumptions,
                          states = states} :: brs)
                  | NONE =>
                      if List.exists (sameState mark state_here) states then
                        backtrack choices
                      else
                        preserve entry_mark
                          (fn NEWBRANCHES => SOME without | _ => NONE)
                          (fn () => deeper rules)
            end
        | _ :: _ => backtrack choices)
      end

    fun report completion result =
      let
        val (inferences, maximum_resource_cost, fullTrace, phase) =
          instrumentationResult ()
        val statistics =
          {configured_depth = depth,
           maximum_resource_cost = maximum_resource_cost,
           inferences_performed = inferences,
           branches_created = !created,
           branches_closed = !closed,
           choices_pruned = !pruned,
           cut_by_depth = !cut,
           rule_cache_hits = blastRule.hitCount rule_cache,
           rule_templates_taken = blastRule.templatesTaken rule_cache,
           remaining_trail_assignments = trailSize state,
           phase = phase}
        val _ =
          reportWork
            {depth = depth, branches = !created,
             inferences = inferences}
      in
        RunDone
          {completion = completion, fullTrace = fullTrace,
           result = result, statistics = statistics}
      end

    fun execute work =
      (report Completed (SOME (protect work))
       handle PROVE => report Completed NONE
            | INTERRUPTED =>
                (cleanupRun INTERRUPTED;
                 report Interrupted NONE)
            | YIELDED =>
                let
                  val (limit, next) = valOf (!suspended)
                  fun resume () = execute next
                in
                  case limit of
                      NONE => RunPaused resume
                    | SOME (kind, usage) =>
                        RunYielded
                          {kind = kind, usage = usage,
                           trail_assignments = trailSize state,
                           resume = resume}
                end
            | STOP_EXCEPTION exn => (cleanupRun exn; raise exn)
            | exn => (cleanupRun exn; raise exn))
  in
    case prepared of
        NONE => report Interrupted NONE
      | SOME formulas =>
          execute
            (fn () =>
              let val initial = initialBranchOf (formulas, depth)
              in
                prv
                  ([], [], [Choice (trailSize state, 1, PROVE)], 1,
                   [initial])
              end)
  end

(* The steps a search makes in the usual order before the other has its
   first turn. *)
val first_turn = 20

(* How many steps the usual order makes for one in another order. *)
val steps_for_one = 4

(* The steps on the way to any branch that another order may still make when
   the usual one has failed. *)
val after_failure = 2500

(* The way to the branch in front.  Safe steps split a goal into parts, and
   what it takes to prove one of them does not count for the next: [safe]
   has the number of the safe steps that led to each part still open, the
   part in front first, each with the number of the branches open then, and
   [opened] is the number of steps made since in that part.  A search that
   splits off one part after the other for ever has an ever longer way. *)
type way = {safe : (int * int) list, opened : int}

fun wayLength ({safe, opened} : way) =
  (case safe of (_, steps) :: _ => steps | [] => 0) + opened

fun stepOn ({safe, opened} : way) ({open_branches, only_safe, ...} : front) =
  if not only_safe then {safe = safe, opened = opened + 1}
  else
    let
      fun leave (parts as (branches, steps) :: outer) =
            if branches > open_branches then leave outer
            else if branches = open_branches then
              (open_branches, steps + 1) :: outer
            else (open_branches, steps + 1) :: parts
        | leave [] = [(open_branches, 1)]
    in {safe = leave safe, opened = 0} end

type cuts =
  (int * pterm list * (claset -> bool) * searchBudget.usage *
   (int * int)) list ref

fun newCuts () : cuts = ref []
exception RepeatedCut

(* Only AUTO's private deepening uses this table. It discards the
   statistics of a completed cut and tries the next depth. Translate
   each reading afresh (including its polls): eta-contraction can give
   the same closed, ordered pterms at different cost. No proof, replay,
   fresh name, suspension or cold template is shared. *)
fun remembering (cuts : cuts) budget depth cs cache initial totals search =
  let
    val finish = if length (!cuts) >= 64 then Lib.K NONE
                 else blastRule.observe cache
    val formulas = initial ()
    val start = searchBudget.usage budget
    fun fits kind units =
      case searchBudget.remaining budget kind of
          SOME left => units <= left
        | NONE => false
    fun matches (d, key, _, cost : searchBudget.usage, _) =
      d = depth andalso
      fits searchBudget.Candidate (#candidates cost) andalso
      fits searchBudget.Application (#applications cost) andalso
      fits searchBudget.Normalization (#normalization cost) andalso
      key = formulas
  in
    (* Validate at most one certificate, even if a rule change
       invalidated several previous attempts on the same goal. *)
    case Option.mapPartial
           (fn (_, _, valid, cost, work) =>
              if valid cs then SOME (cost,work) else NONE)
           (List.find matches (!cuts)) of
        SOME (cost, (branches, inferences)) =>
          let val pay = searchBudget.charge_many budget
          in
            pay searchBudget.Candidate (#candidates cost);
            pay searchBudget.Application (#applications cost);
            pay searchBudget.Normalization (#normalization cost);
            searchWork.note_tableau
              {depth = depth, branches = branches, inferences = inferences};
            raise RepeatedCut
          end
      | NONE =>
          let
            val result = search ()
            val used = searchBudget.usage budget
            fun delta field = field used - field start
          in
            (case (finish (), result) of
                 (SOME valid, RunDone {result = NONE, completion = Completed,
                    statistics = {cut_by_depth = true, ...}, ...}) =>
                   cuts :=
                     (depth, formulas, valid,
                      {candidates = delta #candidates,
                       applications = delta #applications,
                       normalization = delta #normalization}, !totals) :: !cuts
               | _ => ());
            result
          end
  end

(* A formula that a branch opens leaves less depth for the others, and what
   comes of it is searched before them; it is not taken back.  So one order
   may prove a goal at a depth where the other does not, or long before it.
   Isabelle's order goes first; when it has made [first_turn] steps, and
   whenever it has made twice as many as at the last turn, a search that
   takes the last formula first goes on until it has made one for
   [steps_for_one].  It is not charged to the budget of the first, which has
   all of it as if it were alone, and a proof in Isabelle's order costs
   little more for it.
     Where Isabelle's order fails, most often the others would too, and
   they can take far longer to.  So the second then goes on for a bounded
   time only, and after it the third is made, for as long: each part of the
   goal has the same, however many there are.  Where the second fails,
   Isabelle's order goes on as if it were alone.

   The other searches are run from within a step of the first, or after it,
   and charge no search steps. Replay can exhaust the budget in any
   order, even during the last turn. *)
fun searchInTurns memo ctxt resumable allowance claset depth goal accept =
  let
    exception OTHER_PROVED
    val trace_level = traceUtil.level_of blastRule.tracer ctxt
    val rule_cache = blastRule.newCache trace_level
    val prepared = ref NONE
    val blocked = ref false
    (* Include completed runs in the alternate orders too. *)
    val totals = ref (0, 0)
    fun reportWork (work as {depth, branches, inferences}) =
      let val (b, i) = !totals
      in
        searchWork.note_tableau work;
        if isSome memo then totals := (b + branches, i + inferences)
        else ()
      end

    (* Every charged checkpoint is already counted by the budget, as
       a candidate or a normalization. Read those counters at the ends
       of the search's turns rather than maintain another at each poll.
       Do not count the caller's work between turns or during replay,
       even when another order offers a proof and replay rejects it. *)
    val (instrumentation, pause, cont, flush) =
      case allowance of
          NONE => (Stats, fn () => fn () => (), accept, fn () => ())
        | SOME budget =>
            let
              (* Between replays and yields only this search sees the
                 budget. Trace callbacks, however, may inspect it. *)
              val turn = searchBudget.turn_charger
                (not (traceUtil.enabled trace_level 1)) budget
              val initial = ref (searchBudget.usage budget)
              val total = ref 0
              fun count () =
                let
                  val _ = #flush turn ()
                  val {candidates, normalization, ...} =
                    searchBudget.usage budget
                in
                  !total + (candidates - #candidates (!initial)) +
                    (normalization - #normalization (!initial))
                end
              fun pause () =
                (total := count ();
                 fn () => initial := searchBudget.usage budget)
              fun replay proof =
                (blastRule.forget rule_cache;
                 Portable.finally (pause ()) accept proof)
            in
              (On {debug = false, checks = Charge (turn, count)},
               pause, replay, #flush turn)
            end

    (* Depths share the crossing of the goal. The orders at this depth
       also share the translation of its variables via rule_cache. *)
    fun translate check cache =
      case !prepared of
          SOME formulas => (prepared := NONE; formulas)
        | NONE => blastRule.initialBranchMeasured check cache goal
    fun run instrumentation {resumable, order, step} =
      runGoal
        {trace_level = trace_level, keep_history = false,
         resumable = resumable, order = order, step = step,
         reportWork = reportWork, blocked = blocked}
        (if order = Introduce then
           (blastRule.forget rule_cache; blastRule.privateCache trace_level)
         else rule_cache)
        Restore instrumentation claset depth translate cont

    (* Only a private pause ends a turn early. A replay refusal leaves
       the very same turn to be continued by the caller. *)
    fun other_search order =
      let
        val made = ref 0
        val most = ref 0
        (* The way from where the first search has failed. *)
        val way = ref (NONE : way option)
        fun step front =
          let
            val goes_on =
              case !way of
                  NONE => !made < !most
                | SOME so_far =>
                    let val so_far = stepOn so_far front
                    in
                      way := SOME so_far;
                      wayLength so_far <= after_failure
                    end
          in
            if goes_on then made := !made + 1
            else raise TURN_OVER
          end
        val rest =
          ref (SOME (fn () =>
            run Stats {resumable = true, order = order, step = step}))
        fun turn () =
          case !rest of
              NONE => NONE
            | SOME go_on =>
                (case go_on () of
                     RunPaused resume => (rest := SOME resume; NONE)
                   | yielded as RunYielded {resume, ...} =>
                       (rest := SOME resume; SOME yielded)
                   | done as RunDone {result, ...} =>
                       (rest := NONE;
                        if isSome result then SOME done else NONE))
      in
        {until = fn steps => (most := steps; turn ()),
         last_turn = fn () => (way := SOME {safe = [], opened = 0}; turn)}
      end
    val last_first = other_search LastFirst
    val own_last_first = other_search OwnLastFirst

    val order_matters = ref false
    val made = ref 0
    val next_turn = ref first_turn
    val other_proof = ref NONE

    (* If replay yields inside [first_step], pause the usual order too.
       Forward the yielding order's limit and trail; its [rest] holds
       the retry. This step has already counted and scheduled the turn. *)
    val retry = ref NONE
    fun play () =
      case #until last_first (!made div steps_for_one) of
          NONE => ()
        | SOME (RunYielded (y as {kind, usage, ...})) =>
            if resumable then (retry := SOME y; raise TURN_OVER)
            else raise searchBudget.LimitReached (kind, usage)
        | proved => (other_proof := proved; raise OTHER_PROVED)

    fun first_step ({orders_differ, ...} : front) =
      if isSome (!retry) then (retry := NONE; play ())
      else
        (made := !made + 1;
         if orders_differ then order_matters := true else ();
         if not orders_differ orelse !made < !next_turn then ()
         else (next_turn := 2 * !made; play ()))

    fun yield {kind, usage, trail_assignments, resume = _} next =
      RunYielded
        {kind = kind, usage = usage, trail_assignments = trail_assignments,
         resume = let val start = pause ()
                  in fn () => (start (); Portable.finally flush next ()) end}

    (* Retry [turn], not [last_turn]: don't reset the way. *)
    fun last turn failed =
      case turn () of
          NONE => failed ()
        | SOME (RunYielded y) => yield y (fn () => last turn failed)
        | SOME proved => proved

    (* A stored rule for a universal or implication below a split can
       leave an unprovable premise. In a separate turn use the prover's
       own introductions instead. Do not make a choice at each such
       formula: even vacuous binders would double the work at each step.
       Bound the whole turn, not each branch. Opening a single universal
       can expose exponentially many branches at depth zero. *)
    fun introduce (failed as RunDone {statistics=prior,...}) =
      if not (!blocked) then failed
      else
        let
          (* A single unfolding can multiply the size of the next term.
             Count the visits to its parts, independently of the caller's
             pauses or earlier searches. Replay still uses its own meter. *)
          val left = ref 10000
          fun stop () = (left := !left - 1; !left < 0)
          fun resume (RunYielded y) = yield y (resume o #resume y)
            | resume (done as RunDone {result=SOME _,...}) = done
            (* Only the built-in step may have reached a depth cut.
               Keep deepening in that case, not for a poll stop alone. *)
            | resume (RunDone {statistics,...}) =
                if #cut_by_depth prior orelse not (#cut_by_depth statistics)
                then failed
                else RunDone
                  {completion=Completed,fullTrace=[],result=NONE,
                   statistics=
                     {configured_depth=depth,cut_by_depth=true,
                      maximum_resource_cost= #maximum_resource_cost prior,
                      inferences_performed= #inferences_performed prior,
                      branches_created= #branches_created prior,
                      branches_closed= #branches_closed prior,
                      choices_pruned= #choices_pruned prior,
                      rule_cache_hits= #rule_cache_hits prior,
                      rule_templates_taken= #rule_templates_taken prior,
                      remaining_trail_assignments=
                        #remaining_trail_assignments prior,
                      phase= #phase prior}}
            | resume (RunPaused _) = raise Fail "unexpected pause"
        in
          resume (run (On {debug=false,checks=Poll stop})
            {resumable=true,order=Introduce,step=fn _ => ()})
        end
      | introduce other = other

    fun first go_on =
      case go_on () handle OTHER_PROVED => valOf (!other_proof) of
          RunPaused resume => yield (valOf (!retry)) (fn () => first resume)
        | RunYielded y => yield y (fn () => first (#resume y))
        | failed as
            RunDone {result = NONE,
                     statistics = {cut_by_depth = true, ...}, ...} =>
            if !order_matters then
              last (#last_turn last_first ()) (fn () =>
                last (#last_turn own_last_first ())
                  (fn () => introduce failed))
            else introduce failed
        | failed as RunDone {result = NONE, ...} => introduce failed
        | finished => finished
    fun search () =
      Portable.finally flush first (fn () =>
        run instrumentation
          {resumable = resumable, order = Usual, step = first_step})
    fun initial budget () =
      let
        val formulas = translate (#candidate (searchBudget.charger budget))
                         rule_cache
      in prepared := SOME formulas; formulas end
  in
    case (memo, allowance) of
        (SOME cuts, SOME budget) =>
          if traceUtil.enabled trace_level 1 then search ()
          else remembering cuts budget depth claset rule_cache
                 (initial budget) totals search
      | _ => search ()
  end

(* Every entry point runs at the blast.trace level of the context
   given. *)
fun searchGoalMeasured ctxt {debug, stop} claset depth goal cont =
  let
    val trace_level = traceUtil.level_of blastRule.tracer ctxt
    fun translate check cache =
      blastRule.initialGoalMeasured check cache goal
  in
    case runGoal
           {trace_level = trace_level, keep_history = true,
            resumable = false, order = Usual, step = fn _ => (),
            reportWork = searchWork.note_tableau, blocked = ref false}
           (blastRule.newCache trace_level) AbandonOwned
           (On {debug = debug, checks = Poll stop})
           claset depth translate cont of
        RunDone report => report
      | _ => raise Fail "unbudgeted tableau yielded"
  end

fun resumableForReplay memo ctxt budget claset depth goal cont =
  let
    fun once resume =
      let val used = ref false
      in
        fn () =>
          if !used then
            raise Fail
              "blastSearch.searchGoalResumableForReplay: \
              \continuation already used"
          else (used := true; resume ())
      end
    fun convert (RunDone report) =
          BudgetFinished
            {result = #result report,
             statistics = #statistics report}
      | convert (RunPaused _) = raise Fail "unexpected tableau pause"
      | convert (RunYielded
                   {kind, usage, trail_assignments, resume}) =
          BudgetYielded
            {kind = kind, usage = usage,
             trail_assignments = trail_assignments,
             resume = once (fn () => convert (resume ()))}
    fun start memo =
      convert
        (searchInTurns memo ctxt true (SOME budget) claset depth goal cont)
      handle searchBudget.LimitReached (kind, usage) =>
        BudgetYielded
          {kind = kind, usage = usage, trail_assignments = 0,
           resume = once (fn () => start NONE)}
  in
    start memo
  end

fun searchGoalResumableForReplay ctxt = resumableForReplay NONE ctxt

fun searchDeeper cuts ctxt budget claset depth goal cont =
  SOME (resumableForReplay (SOME cuts) ctxt budget claset depth goal cont)
  handle RepeatedCut => NONE

fun searchGoalForReplay ctxt claset depth goal cont =
  let
    val allowance = clasetLib.reading_budget ctxt
  in
    case searchInTurns NONE ctxt false allowance claset depth goal cont of
        RunDone finished =>
          {result = #result finished,
           statistics = #statistics finished}
      | RunPaused _ => raise Fail "unexpected tableau pause"
      | RunYielded {kind, usage, ...} =>
          raise searchBudget.LimitReached (kind, usage)
  end

fun debugGoal ctxt claset depth goal =
  let
    val report =
      searchGoalMeasured ctxt {debug = true, stop = fn () => false}
        claset depth goal (fn proof => proof)
  in
    {fullTrace = #fullTrace report, result = #result report}
  end

end
