structure classicalLib :> classicalLib =
struct

open Abbrev HolKernel

type run_state =
  {node : clasetGoal.node,
   validation : validation}

fun initial_validation [theorem] = theorem
  | initial_validation _ =
      raise mk_HOL_ERR "classicalLib" "initial_validation"
        "validation expected one theorem"

(* [clasetGoal.from_goal] reduces the caller's goal on the way in, and the
   engine's own validations therefore prove the reduced goal.  The caller
   posed the goal as written and has to be given a proof of that, so the
   crossing is run backwards here.  A driver that replays its record
   against the caller's goal reconstructs the spelling for itself and does
   not come through this. *)
fun caller_result goal (goals, validation) =
  (goals, fn theorems => clasetNorm.align_goal goal (validation theorems))

fun replace_validation old_count pos child_count step_validation
    old_validation theorem_list =
  if length theorem_list <> old_count - 1 + child_count then
    raise mk_HOL_ERR "classicalLib" "replace_validation"
      "validation received the wrong number of theorems"
  else
    let
      val prefix = List.take (theorem_list, pos - 1)
      val after_prefix = List.drop (theorem_list, pos - 1)
      val children = List.take (after_prefix, child_count)
      val suffix = List.drop (after_prefix, child_count)
      val parent = step_validation children
    in
      old_validation (prefix @ (parent :: suffix))
    end

fun accept_safe_transition
      ((pos, record, next), {node, validation} : run_state) =
  let
    val old_count = clasetGoal.goal_count node
    val child_count = clasetGoal.child_count node next
    val validation' =
      replace_validation old_count pos child_count
        (clasetStep.validation_of record) validation
  in
    {node=next, validation=validation'}
  end

(* The goals a script leaves for the caller hold every pair reduced.  A
   search the script goes on with starts from the goals as they stood
   instead ([clasetGoal.goal_as_written]), and reduces them itself. *)
datatype successor = Caller | Search

fun node_for Caller ctxt goal = clasetGoal.from_goal_in ctxt goal
  | node_for Search ctxt goal =
      clasetGoal.for_search (clasetGoal.from_goal_in ctxt goal)

fun left_goal Caller node pos = clasetGoal.render node pos
  | left_goal Search node pos = clasetGoal.goal_as_written node pos

(* A proof of the goal so left as one of the goal the steps left. *)
fun of_left_goal Caller _ _ theorem = theorem
  | of_left_goal Search node pos theorem =
      if null (clasetGoal.written_at node pos) then theorem
      else clasetNorm.align_goal (clasetGoal.render node pos) theorem

fun positions node = List.tabulate (clasetGoal.goal_count node, fn i => i + 1)

fun safe_saturate saturation successor charge check cs goal ctxt =
  let
    val initial =
      {node = node_for successor ctxt goal,
       validation = initial_validation}
    fun accept (step as (pos, record, _), state : run_state) =
      (check (#node state, pos, record);
       accept_safe_transition (step, state))
    val final : run_state =
      saturation charge ctxt cs (#node initial) accept initial
    val node = #node final
    val goals = map (left_goal successor node) (positions node)
    fun validation theorems =
      #validation final
        (ListPair.mapEq (fn (pos, theorem) =>
           of_left_goal successor node pos theorem) (positions node, theorems))
  in
    if boolSyntax.goals_eq goals [goal] then seq.empty
    else seq.result (caller_result goal (goals, validation))
  end

fun step_ntactic step cs goal ctxt =
  let
    val node = clasetGoal.from_goal_in ctxt goal
  in
    seq.map
      (fn (record, next) =>
        caller_result goal
          (clasetGoal.render_goals next, clasetStep.validation_of record))
      (step ctxt cs (node, 1))
  end

fun CS_SAFE_STEP_TAC cs = step_ntactic clasetStep.final_safe_step_in cs
fun CS_CLARIFY_STEP_TAC cs = step_ntactic clasetStep.clarify_step_in cs

(* The clarify steps, each from the goal the one before left, with the
   atoms that goal keeps.  [charge] is charged as
   [clasetStep.fold_safe_saturation] charges it. *)
fun clarify_with successor charge check cs first =
  let
    val charge_step = clasetStep.charge_growth charge (fn () => first)
    fun node_of ctxt goal atoms =
      clasetGoal.update_written (K atoms) {pos = 1, count = 1}
        (node_for successor ctxt goal)
    fun next_step cs node ctxt =
      Option.map #1 (seq.cases (clasetStep.clarify_step_in ctxt cs (node, 1)))
      handle HOL_ERR _ => NONE
    fun repeat ancestors atoms goal ctxt =
      let
        val _ = charge_step (fn () => goal)
        val _ = clasetStep.charge_if charge searchBudget.Candidate
        val node = node_of ctxt goal atoms
        fun extend step =
          Option.map (fn trail => (step, trail))
            (clasetStep.extend_branch ancestors node 1)
      in
        case Option.mapPartial extend (next_step cs node ctxt) of
            NONE =>
              if successor = Caller orelse null atoms then
                Tactical.ALL_TAC goal ctxt
              else
                ([left_goal successor node 1],
                 clasetNorm.align_goal goal o
                 of_left_goal successor node 1 o hd)
          | SOME ((record, next), trail) =>
              let
                val _ = check (node, 1, record)
                val _ = clasetStep.charge_if charge searchBudget.Application
                val step =
                  caller_result goal
                    (clasetGoal.render_goals next,
                     clasetStep.validation_of record)
                fun at pos = repeat trail (clasetGoal.written_at next pos)
              in
                Tactical.THENL
                  (fn _ => fn _ => step, map at (positions next)) goal ctxt
              end
      end
  in
    NTactical.NCHANGED (NTactical.LIFT (repeat Termtab.empty [])) first
  end

fun charged budget = Option.map searchBudget.charge budget

(* Splitting opens the quantifiers of a premise before the next
   assumption step. If that leaves work, try the same introduction on
   the conjuncts as given, before hypothesis substitution. Do not change
   the children seen by wrappers or by a search: opening a known premise
   can supply a binding needed by a sibling. *)
fun safe_with check cs goal ctxt =
  let
    fun ordinary inspect =
      safe_saturate clasetStep.fold_final_safe_saturation Caller NONE
        inspect cs goal ctxt
    (* A split of a later rule's premise says nothing about which
       introduction was selected for the caller's conjunction. *)
    datatype choice = Prefix | Split of thm | Other
    val selected = ref Prefix
    fun inspect (step as (_, _, record)) =
      (check step;
       case !selected of
           Prefix =>
             selected :=
               (case clasetStep.kind_of record of
                    clasetStep.Disch => Prefix
                  | clasetStep.Gen => Prefix
                  | clasetStep.HypSubst => Prefix
                  | clasetStep.RuleApplication
                      {original, variant = clasetStep.Plain,
                       elim = false, ...} =>
                      if aconv (concl original)
                           (concl boolTheory.AND_INTRO_THM) andalso
                         HOLset.isEmpty (Thm.hypset original)
                      then Split original else Other
                  | _ => Other)
         | _ => ())
    fun given intro (g as (asl, w)) context =
      if boolSyntax.is_imp_only w then
        Tactical.THEN (Tactic.DISCH_TAC, given intro) g context
      else if boolSyntax.is_forall w then
        Tactical.THEN (Tactic.GEN_TAC, given intro) g context
      else
        let val (p, q) = boolSyntax.dest_conj w
        in
          if (boolSyntax.is_forall p orelse boolSyntax.is_forall q) andalso
             boolSyntax.tmem p asl andalso boolSyntax.tmem q asl then
            Tactic.ACCEPT_TAC
              (Drule.LIST_MP [Thm.ASSUME p, Thm.ASSUME q]
                (Drule.SPECL [p, q] intro)) g context
          else Tactical.NO_TAC g context
        end
    fun complete (result as (goals, _)) =
      case (!selected, goals) of
          (Split intro, _ :: _) =>
            (given intro goal ctxt handle HOL_ERR _ => result)
        | _ => result
  in
    if clasetLib.has_wrappers cs then ordinary check
    else seq.map complete (ordinary inspect)
  end
fun CS_SAFE_TAC cs = safe_with ignore cs
fun CS_SAFE_TAC_BEFORE_SEARCH budget =
  safe_saturate clasetStep.fold_safe_saturation Search (charged budget) ignore
fun CS_SAFE_TAC_BEFORE_READING cs =
  safe_saturate clasetStep.fold_safe_saturation Caller NONE ignore cs

fun CS_CLARIFY_TAC cs = clarify_with Caller NONE ignore cs
fun CS_CLARIFY_TAC_BEFORE_SEARCH budget =
  clarify_with Search (charged budget) ignore

(* The searches report at the classical.trace level of the tactic's
   context, read once when the tactic is run. *)
fun classical_level ctxt = traceUtil.level_of clasetReplay.tracer ctxt

fun replay_node original node ctxt =
  let
    val grounded =
      clasetReplay.ground (clasetGoal.store node)
        (clasetGoal.replay node)
  in
    seq.result (clasetReplay.REPLAY_TAC grounded original ctxt)
  end
  handle HOL_ERR error =>
    let
      val _ = traceUtil.trace (classical_level ctxt) 1
        (fn () =>
          "kernel replay failed for an engine solution; backtracking: " ^
          Feedback.message_of error)
    in
      seq.empty
    end

fun replay_step step cs goal ctxt =
  let val initial = clasetGoal.from_goal_in ctxt goal
  in
    seq.bind (step ctxt cs (initial, 1))
      (fn (_, node) => replay_node goal node ctxt)
  end

fun CS_STEP_TAC cs = replay_step clasetStep.step_in cs
fun CS_SLOW_STEP_TAC cs = replay_step clasetStep.slow_step_in cs
fun CS_INST_STEP_TAC cs = replay_step clasetStep.inst_step_in cs

fun project_steps steps =
  seq.map (fn (_, node) => node) steps

fun expand_at step cs pos node =
  project_steps (step cs (node, pos))

(* The goal an unknown does not leave to a guess, where there is one: a
   sibling's proof may settle the unknown outright; see
   [clasetStep.depth_step_in_with]. *)
fun settled_position node =
  clasetGoal.first_settled_position node
    {start = 1, count = clasetGoal.goal_count node}

fun closable_position node =
  clasetGoal.first_closable_position node
    {start = 1, count = clasetGoal.goal_count node}

fun expand_first charge tried ctxt cs node =
  project_steps (clasetStep.first_step_in_with charge tried ctxt cs node)

(* Isabelle's safe_depth_tac saturates the complete selected state before
   depth search.  Keeping the resulting goals visible to DEPTH_SOLVE also
   lets its dynamic commitment test run between safely generated
   siblings. *)
fun safe_saturate_node_in_with charge taken ctxt cs initial =
  clasetStep.fold_safe_saturation_with charge taken ctxt cs initial
    (fn ((_, _, next), _) => next) initial

fun solved node = List.null (clasetGoal.goals node)

fun solve search goal ctxt =
  let val initial = node_for Search ctxt goal
  in
    seq.bind (search initial)
      (fn node =>
        if solved node then replay_node goal node ctxt else seq.empty)
  end

(* What a search tells of its work: [expanding] is called before a state is
   expanded, and [stepping] for each safe step, since safe steps may go on
   for ever, both with the state and the goal they are at.  A search that
   keeps a frontier makes all the states an expansion leads to at once, and
   a rule with a function unknown can lead to very many: [reaching] is
   called for each of them.  A depth-first search calls it for the state it
   goes back to, each time it looks there for a further alternative.
   [going] is told at each state, once a depth-first search has a fair one
   beside it, whether it is the fair one that is there, and says whether
   that may go on.  [both_orders] says whether a depth-first search is made
   in the other order of the goals too.  Another reading of the goal mostly
   repeats the steps of the first, so only that one's searches are. *)
type meter =
  {expanding : clasetGoal.node * int -> unit,
   stepping : clasetGoal.node * int -> unit,
   reaching : clasetGoal.node * int -> unit,
   going : {fair : bool} -> bool, both_orders : bool}

val unmetered : meter =
  {expanding = ignore, stepping = ignore, reaching = ignore,
   going = fn _ => true, both_orders = true}

fun metered ({expanding, ...} : meter) pos expand node =
  (expanding (node, pos); expand node)

fun metered_frontier (meter as {reaching, ...} : meter) expand =
  let
    (* A solved state has no goal to charge for. *)
    fun reached node =
      (if solved node then () else reaching (node, 1); node)
  in
    metered meter 1 (seq.map reached o expand)
  end

(* The states an expansion leads to, for a search that takes one and comes
   back for the next: all but the first are looked for on a return, and the
   first too of those that are [left] for one. *)
fun metered_returns ({reaching, ...} : meter) input =
  let
    fun returned states = seq.delay (fn () => (reaching input; taken states))
    and taken states =
      seq.delay
        (fn () =>
          case seq.cases states of
              NONE => seq.empty
            | SOME (state, others) => seq.cons state (returned others))
  in
    {first = taken, left = returned}
  end

fun charging ({stepping, ...} : meter) =
  {derive = listUtil.no_checkpoint, taken = stepping} : clasetStep.charges

fun depth_driver joint (meter as {going, both_orders, ...} : meter)
      step ctxt cs =
  clasetSearch.CHECKED_DEPTH_SOLVE (classical_level ctxt)
    {select = settled_position,
     select_beside = if both_orders then SOME closable_position else NONE,
     going = going,
     waits = fn pos => fn node => clasetStep.may_get_step_in cs (node, pos),
     hopeless = clasetStep.hopeless_in (charging meter) ctxt cs,
     expand = fn pos => metered meter pos (fn node =>
       let val {steps, passed_over} =
             step (charging meter) ctxt cs (node, pos)
         val {first, left} = metered_returns meter (node, pos)
       in
         {states = first (joint (node,pos) (project_steps steps)),
          passed_over =
            fn () =>
              let val {valued, open_steps} = passed_over ()
              in
                {valued = left (project_steps valued),
                 open_steps = left (project_steps open_steps)}
              end}
       end)}

fun slow_steps charges ctxt cs input =
  {steps = clasetStep.slow_step_in_with charges ctxt cs input,
   passed_over = fn () => {valued = seq.empty, open_steps = seq.empty}}

(* Try just the fact itself. Even with a direct proof in the index,
   a full expansion could start a safe cascade without end, or have
   arbitrarily many other steps to enumerate. Use the same rule step
   and kernel replay as for an explicitly supplied theorem. *)
fun final_fact ctxt cs node =
  let
    val (_,w) = clasetGoal.render node 1
    fun direct ({spec,thm,info,...} : clasetLib.aesop_rule) =
      #kind spec = clasetRules.Intro andalso not (#safe spec) andalso
      HOLset.isEmpty (Thm.hypset thm) andalso aconv (Thm.concl thm) w andalso
      aconv (Thm.concl (#1 (#rl info))) w
    fun apply ({thm,...} : clasetLib.aesop_rule) () =
      let
        val step = clasetStep.rule_step (classical_level ctxt)
          {theorem = thm, elim = false, mode = clasetUnify.Match}
          searchBudget.free_charger
      in Option.map (#2 o #1) (seq.cases (step (node,1))) end
  in
    if boolSyntax.is_forall w orelse boolSyntax.is_imp_only w then NONE
    else Option.map apply
           (List.find direct (clasetLib.rules_for_derived_concl cs w))
  end

fun with_facts plain finishing ctxt cs =
  if isSome (clasetLib.reading_budget ctxt) orelse clasetLib.has_wrappers cs
  then plain
  else finishing {fact = final_fact ctxt cs,
                  single = clasetStep.single_step_in ctxt cs,
                  close = clasetStep.close_assumptions}

fun best_driver order meter step ctxt cs =
  let
    fun decide node =
      let
        val {steps, whole} =
          clasetStep.deciding_step_in (charging meter) ctxt cs node
      in
        {states = metered_frontier meter (fn _ => project_steps steps) node,
         whole = whole}
      end
  in
    order (classical_level ctxt) solved
      {expand =
         metered_frontier meter
           (expand_at (step (charging meter) ctxt) cs 1),
       decide = decide}
  end

fun astar_driver order meter step ctxt cs =
  order (classical_level ctxt) solved
    (metered_frontier meter
       (expand_at (step (charging meter) ctxt) cs 1))

fun fast_with joint meter cs goal ctxt =
  solve (depth_driver joint meter clasetStep.fast_step_in ctxt cs) goal ctxt
fun slow_with joint meter cs goal ctxt =
  solve (depth_driver joint meter slow_steps ctxt cs) goal ctxt
fun best_with order meter cs goal ctxt =
  solve (best_driver order meter clasetStep.step_in_with ctxt cs) goal ctxt

(* The cost of a step at a goal.  Its work is a part that any step has, the
   size of the goal, the number of the values its line has given to unknowns
   and the number of goals the state holds.  The other goals' sizes do not
   count: a goal with many conjuncts would be charged the square of what is
   done for it.  Measured on searches that do not end, which restate a goal,
   make it larger or give unknowns ever larger values, a unit of work is
   one to three microseconds.  Simplification goes by the whole state, and
   so does the size of the step. *)
fun cost_at (node, pos) : searchTurns.cost =
  let
    val {asl, w, ...} = clasetGoal.goal_at node pos
    val values = clasetMeta.binding_count (clasetGoal.store node)
  in
    {work =
       clasetSearch.step_work + clasetGoal.goal_size (asl, w) + values +
       clasetGoal.goal_count node,
     size = clasetGoal.formula_size node + values}
  end

(* Safe steps take a state apart, so an expansion has about as many of them
   as the state's size, and a large goal needs them all.  These are charged
   as steps only.  Those that come after them are likely not to end, and
   are charged their whole cost. *)
fun charging_cost ({expanding, stepping, going, first} : searchTurns.meter)
      : meter =
  let
    val expected = ref 0
    fun expand (input as (node, _)) =
      (expected := clasetGoal.formula_size node; expanding (cost_at input))
    fun step input =
      if !expected > 0 then
        (expected := !expected - 1;
         stepping {work = clasetSearch.step_work, size = 0})
      else stepping (cost_at input)
  in
    {expanding = expand, stepping = step, reaching = ignore, going = going,
     both_orders = first}
  end

(* A search in a second reading of the goal charges the budget of that
   reading, each unit of its work [weight] times, and one the user asked
   for has no limit.  Every step costs its whole work, and so do the rules
   tried since the last charge.  In a goal of a hundred assumptions one
   step may try a thousand rules, and an attempt takes some thirty
   microseconds, whatever the goal. *)
val attempt_work = 30

fun reading_charge weight ctxt =
  case clasetLib.reading_budget ctxt of
      NONE => K ignore
    | SOME budget =>
        let
          val charged = ref 0
        in
          fn cost => fn (input as (node, _)) =>
            let
              val attempts = clasetGoal.attempts node
              val tried = attempts - !charged
            in
              charged := attempts;
              searchBudget.charge_many budget searchBudget.Application
                (weight * (cost input + attempt_work * tried))
            end
        end

(* What a search does with a state goes by the size of all its goals too,
   but far less than by the goal the step is at. *)
fun search_work input =
  let val {work, size} = cost_at input in work + size div 4 end

fun weighed_meter_in {weight, look} ctxt : meter =
  let
    val charge = reading_charge weight ctxt
    val step = charge (fn input => look + search_work input)
  in
    {expanding = step, stepping = step, reaching = charge search_work,
     going = #going unmetered,
     both_orders = not (Option.isSome (clasetLib.reading_budget ctxt))}
  end

val meter_in = weighed_meter_in {weight = 3, look = 0}

(* The limit on applications is four million units of work for a classical
   search, and six million where the simplifier works too: for FASTFORCE,
   SLOWSIMP and BESTSIMP, and for AUTO's whole reading, whose searches have
   limits of their own besides. *)
val simplifying_weight = 2

(* The searches in turns have the simplifier among their safe steps.  Its
   look at a goal takes about half a millisecond, also where it changes
   nothing, and whatever the goal. *)
val simplifier_look = 1000

(* A safe step of AUTO takes a few times as long as the step of a search
   that has the same work. *)
val closing_step = 4

(* What a safe step costs where a reading has to close the goal.  The
   state can hold hundreds of goals, and to take its size at each step
   would double the time. *)
fun closing_work (node, pos) =
  let val {asl, w, ...} = clasetGoal.goal_at node pos
  in
    clasetSearch.step_work + clasetGoal.goal_size (asl, w) +
    clasetGoal.goal_count node div 64
  end

(* A step of a closing run: the node it was made in and its goal's position
   there, the node with the goal's [count] children in its place, and the
   proofs of the first of them, the last one first. *)
type closing_split =
  {parent : clasetGoal.node, pos : int, children : clasetGoal.node,
   count : int, validation : validation, proofs : thm list}

fun proves theorem (asl, w) =
  aconv (concl theorem) w andalso
  List.all (fn hypothesis => Lib.op_mem aconv hypothesis asl) (hyp theorem)

(* A safe step leaves no unknown: a rule that would is refused.  So the
   goals are proved apart, and each proof is made when its goal is closed.
   If the proof of a child proves the goal of the step, it uses nothing that
   the step made, and the other children need none.  Implications with one
   premise make goals with one conclusion at each split, so the proofs of
   children are also kept, by conclusion, for the children to come.

   With [splitting], [finish] has the goals apart only if an implication
   split one, which leaves its conclusion as it is.  It has the caller's
   goal otherwise, or a search would repeat for one part what it may refute
   sooner at another. *)
fun safe_close splitting charge cs finish goal ctxt =
  let
    fun restates ({parent, pos, children, count, ...} : closing_split) =
      let
        val (_, w) = clasetGoal.render parent pos
        fun same i = aconv w (#2 (clasetGoal.render children (pos + i)))
      in
        1 < count andalso List.all same (List.tabulate (count, Lib.I))
      end
    fun unsplit (step : closing_split) =
      null (#proofs step) andalso not (restates step)
    val charge_reading =
      reading_charge (simplifying_weight * closing_step) ctxt closing_work
    val ancestors = ref Termtab.empty
    fun step node pos : closing_split option =
      case seq.cases (clasetStep.repeated_safe_step_in ctxt cs (node, pos)) of
          NONE => NONE
        | SOME ((record, next), _) =>
            let
              val count = clasetGoal.child_count node next
              fun accept extended =
                (ancestors := extended;
                 charge ();
                 charge_reading (node, pos);
                 {parent = node, pos = pos, children = next, count = count,
                  validation = clasetStep.validation_of record, proofs = []})
            in
              if count = 0 then SOME (accept (!ancestors))
              else Option.map accept
                     (clasetStep.extend_branch (!ancestors) node pos)
            end
    val kept = ref (Redblackmap.mkDict Term.compare)
    fun kept_for w = Option.getOpt (Redblackmap.peek (!kept, w), [])
    fun keep theorem =
      let val w = concl theorem
      in kept := Redblackmap.insert (!kept, w, theorem :: kept_for w)
      end
    fun with_proof (theorem,
          {parent, pos, children, count, validation, proofs}
             : closing_split) : closing_split =
      {parent = parent, pos = pos, children = children, count = count,
       validation = validation, proofs = theorem :: proofs}
    fun whole ({validation, proofs, ...} : closing_split) =
      validation (List.rev proofs)
    fun missing ({count, proofs, ...} : closing_split) =
      count - length proofs
    (* The proof of the caller's goal from that of the goal the steps led
       to and those of the goals after it. *)
    fun assemble [] theorem _ = theorem
      | assemble (last :: steps) theorem others =
          let
            val last = with_proof (theorem, last)
            val (siblings, others) =
              Lib.split_after (missing last) others
          in
            assemble steps (whole (List.foldl with_proof last siblings))
              others
          end
    fun closed [] theorem = caller_result goal ([], fn _ => theorem)
      | closed (last :: steps) theorem =
          let
            val extended = with_proof (theorem, last)
            val {parent, pos, count, ...} = last
          in
            if count = 1 then closed steps (whole extended)
            else if proves theorem (clasetGoal.render parent pos) then
              closed steps theorem
            else
              (keep theorem;
               clasetLib.goal_closed ctxt;
               if missing extended = 0 then closed steps (whole extended)
               else child (extended :: steps))
          end
    (* The next child of the last step. *)
    and child [] = raise mk_HOL_ERR "classicalLib" "child" "no step"
      | child (steps as {children, pos, proofs, ...} :: _) =
          let
            val here = pos + length proofs
            val rendered as (_, w) = clasetGoal.render children here
          in
            case List.find (fn theorem => proves theorem rendered)
                   (kept_for w) of
                SOME theorem => closed steps theorem
              | NONE => work steps children here
          end
    and work steps node pos =
      case step node pos of
          SOME next =>
            if #count next = 0 then closed steps (whole next)
            else if #count next = 1 then
              work (next :: steps) (#children next) pos
            else child (next :: steps)
        | NONE =>
            if splitting andalso List.all unsplit steps then finish goal ctxt
            else
            let
              val (opened, prove) = finish (left_goal Search node pos) ctxt
              val proof = of_left_goal Search node pos o prove
            in
              if null opened then closed steps (proof [])
              else
                caller_result goal
                  (opened @ List.drop (clasetGoal.render_goals node, pos),
                   fn theorems =>
                     let
                       val (here, others) =
                         Lib.split_after (length opened) theorems
                     in
                       assemble steps (proof here) others
                     end)
            end
  in
    work [] (clasetGoal.from_goal_in ctxt goal) 1
  end

fun CS_SAFE_CLOSE_TAC charge cs finish =
  safe_close false charge cs (Tactical.ORELSE (finish, Tactical.ALL_TAC))

fun CS_SEARCH_APART charge cs search goal ctxt =
  if Option.isSome (clasetLib.reading_budget ctxt) then
    safe_close true charge cs search goal ctxt
  else search goal ctxt

(* The extra proof attempt is private to the unmetered search. Its
   result does not replace any of the ordinary states. *)
fun separate _ states = states
fun joint ctxt cs =
  if isSome (clasetLib.reading_budget ctxt) orelse clasetLib.has_wrappers cs
  then separate
  else fn input => fn states =>
    case clasetStep.joint_witness ctxt cs input of
        SOME proof => seq.cons proof states
      | NONE => states
fun CS_FAST_TAC cs goal ctxt =
  fast_with (joint ctxt cs) (meter_in ctxt) cs goal ctxt
fun CS_SLOW_TAC cs goal ctxt =
  slow_with (joint ctxt cs) (meter_in ctxt) cs goal ctxt
fun CS_BEST_TAC cs goal ctxt =
  best_with (with_facts clasetSearch.CHECKED_BEST_FIRST
               clasetSearch.CHECKED_BEST_FIRST_BY ctxt cs)
    (meter_in ctxt) cs goal ctxt
fun CS_SLOW_BEST_TAC cs goal ctxt =
  solve
    (best_driver clasetSearch.CHECKED_BEST_FIRST (meter_in ctxt)
       clasetStep.slow_step_in_with ctxt cs)
    goal ctxt

fun both ({expanding, stepping, reaching, going, both_orders} : meter)
      (other : meter) : meter =
  {expanding = fn input => (expanding input; #expanding other input),
   stepping = fn input => (stepping input; #stepping other input),
   reaching = fn input => (reaching input; #reaching other input),
   going = fn side => going side andalso #going other side,
   both_orders = both_orders andalso #both_orders other}

fun in_turns engine turns cs =
  searchTurns.search turns
    (fn meter => fn goal => fn ctxt =>
       engine
         (both (charging_cost meter)
            (weighed_meter_in
               {weight = simplifying_weight, look = simplifier_look} ctxt))
         cs goal ctxt)
fun CS_FAST_TAC_IN_TURNS turns = in_turns (fast_with separate) turns
fun CS_SLOW_TAC_IN_TURNS turns = in_turns (slow_with separate) turns
fun CS_BEST_TAC_IN_TURNS turns =
  in_turns (best_with clasetSearch.CHECKED_BEST_FIRST) turns

fun first_best search cs goal ctxt =
  let val meter = meter_in ctxt
  in
    solve
      (search (classical_level ctxt) solved
         (metered_frontier meter
            (expand_first NONE (#stepping meter) ctxt cs)))
      goal ctxt
  end

fun CS_FIRST_BEST_TAC cs goal ctxt =
  first_best (with_facts clasetSearch.BEST_FIRST clasetSearch.BEST_FIRST_BY
                ctxt cs) cs goal ctxt

type budget_session =
  {frontier : clasetSearch.frontier_session,
   budget : searchBudget.budget,
   goal : goal,
   ctxt : Context.t,
   pending : clasetGoal.node option ref,
   terminal : (searchBudget.kind * searchBudget.usage) option ref,
   aborted : bool ref}

datatype budget_outcome =
    BudgetProved of
      {result : goal list * validation, session : budget_session}
  | BudgetExhausted
  | BudgetYielded of
      {kind : searchBudget.kind, usage : searchBudget.usage,
       session : budget_session}
  | BudgetLimitReached of
      {kind : searchBudget.kind, usage : searchBudget.usage}

fun CS_FIRST_BEST_SESSION budget cs goal ctxt : budget_session =
  {frontier =
     clasetSearch.new_best_session (classical_level ctxt) budget solved
       (expand_first (SOME (searchBudget.charge budget)) ignore ctxt cs)
       (node_for Search ctxt goal),
   budget = budget, goal = goal, ctxt = ctxt, pending = ref NONE,
   terminal = ref NONE, aborted = ref false}

fun RESUME_FIRST_BEST_SESSION
      (session as
        {frontier, budget, goal, ctxt, pending, terminal, aborted} :
        budget_session) =
  let
    fun replay node =
      let
        val admitted =
          (searchBudget.charge budget searchBudget.Normalization; NONE)
          handle searchBudget.LimitReached (kind, usage) =>
            SOME (kind, usage)
      in
        case admitted of
            SOME (kind, usage) =>
              BudgetYielded
                {kind = kind, usage = usage, session = session}
          | NONE =>
              let
                val _ = pending := NONE
                val grounded =
                  clasetReplay.ground
                    (clasetGoal.store node)
                    (clasetGoal.replay node)
                val result =
                  clasetReplay.REPLAY_TAC grounded goal ctxt
              in
                if null (#1 result) then
                  BudgetProved
                    {result = result, session = session}
                else advance ()
              end
              handle HOL_ERR _ => advance ()
                   | searchBudget.LimitReached (kind, usage) =>
                       (terminal := SOME (kind, usage);
                        BudgetLimitReached
                          {kind = kind, usage = usage})
      end
    and advance () =
      case !pending of
          SOME node => replay node
        | NONE =>
            (case clasetSearch.resume_frontier frontier of
                 clasetSearch.FrontierResult {node, ...} =>
                   (pending := SOME node; replay node)
               | clasetSearch.FrontierExhausted => BudgetExhausted
               | clasetSearch.FrontierYielded {kind, usage, ...} =>
                   BudgetYielded
                     {kind = kind, usage = usage, session = session})
  in
    if !aborted then
      raise mk_HOL_ERR "classicalLib" "RESUME_FIRST_BEST_SESSION"
        "an interrupted or failed session cannot be resumed"
    else
      case !terminal of
          SOME (kind, usage) =>
            BudgetLimitReached {kind = kind, usage = usage}
        | NONE =>
            (advance ()
             handle exn => (aborted := true; raise exn))
  end

fun CS_ASTAR_TAC cs goal ctxt =
  solve (astar_driver (with_facts clasetSearch.ASTAR clasetSearch.ASTAR_BY
                         ctxt cs) (meter_in ctxt) clasetStep.step_in_with
           ctxt cs) goal ctxt
fun CS_SLOW_ASTAR_TAC cs goal ctxt =
  solve (astar_driver clasetSearch.ASTAR (meter_in ctxt)
           clasetStep.slow_step_in_with ctxt cs) goal ctxt

fun bounded_receipt receipt charge (meter : meter) ctxt {dup} cs bound
      initial =
  let
    val part =
      if dup then clasetLib.dup_part cs else clasetLib.unsafe_part cs
    val saturated =
      safe_saturate_node_in_with charge (#stepping meter) ctxt cs initial
    val search =
      clasetSearch.DEPTH_SOLVE (classical_level ctxt)
        (metered meter 1 (fn node =>
          (clasetStep.charge_if charge searchBudget.Application;
           seq.map
             (fn child =>
               (clasetStep.charge_if charge searchBudget.Candidate; child))
             (project_steps
                (clasetStep.depth_step_receipt receipt charge (#stepping meter)
                   ctxt cs part bound (node, 1))))))
  in
    search saturated
  end

val bounded_depth_in_with = bounded_receipt NONE
val bounded_depth_in = bounded_depth_in_with NONE

fun CS_DEPTH_SOLVE_TAC config bound cs goal ctxt =
  solve (bounded_depth_in (meter_in ctxt) ctxt config cs bound) goal ctxt

fun CS_DEPTH_SOLVE_TAC_BUDGETED budget config bound cs =
  NTactical.DETERM
    (fn goal => fn ctxt =>
      solve
        (bounded_depth_in_with (SOME (searchBudget.charge budget))
           (weighed_meter_in {weight = simplifying_weight, look = 0} ctxt)
           ctxt config cs bound)
        goal ctxt)

type depth_session =
  {cursor : clasetGoal.node seq.seq ref,
   pending : (clasetGoal.node * clasetGoal.node seq.seq) option ref,
   budget : searchBudget.budget,
   goal : goal,
   ctxt : Context.t,
   aborted : bool ref}

datatype depth_outcome =
    DepthProved of
      {result : goal list * validation, session : depth_session}
  | DepthExhausted
  | DepthYielded of
      {kind : searchBudget.kind, usage : searchBudget.usage,
       session : depth_session}

fun CS_DEPTH_SESSION budget config bound cs goal ctxt : depth_session =
  let val initial = node_for Search ctxt goal
  in
    {cursor =
       ref
         (seq.delay
           (fn () =>
             bounded_depth_in_with (SOME (searchBudget.charge budget))
               unmetered ctxt config cs bound initial)),
     pending = ref NONE, budget = budget, goal = goal,
     ctxt = ctxt, aborted = ref false}
  end

fun RESUME_DEPTH_SESSION
      (session as {cursor, pending, budget, goal, ctxt, aborted} :
       depth_session) =
  let
    fun discard rest =
      (pending := NONE; cursor := rest; advance ())
    and replay (node, rest) =
      let
        val _ =
          searchBudget.charge budget searchBudget.Normalization
        val result =
          case seq.cases (replay_node goal node ctxt) of
              NONE => NONE
            | SOME (proof, _) => SOME proof
        val _ = pending := NONE
        val _ = cursor := rest
      in
        case result of
            SOME proved =>
              if null (#1 proved) then
                DepthProved {result = proved, session = session}
              else advance ()
          | NONE => advance ()
      end
      handle HOL_ERR _ => discard rest
    and advance () =
      case !pending of
          SOME candidate => replay candidate
        | NONE =>
            (case seq.cases (!cursor) of
                 NONE => DepthExhausted
               | SOME candidate =>
                   (pending := SOME candidate; replay candidate))
  in
    if !aborted then
      raise mk_HOL_ERR "classicalLib" "RESUME_DEPTH_SESSION"
        "an interrupted or failed depth session cannot be resumed"
    else
      (advance ()
       handle searchBudget.LimitReached (kind, usage) =>
                DepthYielded
                  {kind = kind, usage = usage, session = session}
            | exn => (aborted := true; raise exn))
  end

(* All passes from one node share its meter, including across bounds in
   DEEPEN. Each pass also reports the steps it tries to the scheduler. *)
fun scheduled_receipt ctxt config cs =
  let
    val {expanding, stepping, reaching, going, both_orders} : meter =
      meter_in ctxt
    fun bounded receipt tried =
      bounded_receipt receipt NONE
        {expanding = expanding, reaching = reaching, going = going,
         both_orders = both_orders,
         stepping = fn input => (tried (#1 input); stepping input)}
        ctxt config cs
  in
    bounded
  end

fun CS_AUTO_DEPTH_TAC config bound cs =
  NTactical.DETERM (fn goal => fn ctxt =>
    solve
      (clasetSearch.AUTO_DEPTH (scheduled_receipt ctxt config cs NONE) bound)
      goal ctxt)

fun deepen_with reuse extra cs {start} goal ctxt =
  solve
    (clasetSearch.DEEPEN_SHARED extra (classical_level ctxt) (2, 10)
       (let val bounded = scheduled_receipt ctxt {dup = true} cs
        in if reuse then bounded else K (bounded NONE) end)
       start)
    goal ctxt

val CS_DEEPEN_TAC = deepen_with false seq.empty

(* A tactic that closes the goal or fails reads every set former; one
   that can return goals reads only memberships in formers, so the goals
   it returns keep the formers the user wrote (see clasetFormer.scope). *)
val safe_invocation =
  clasetFormer.with_context_claset clasetFormer.AtMemberships
    clasetLib.SafeFacts
val closing_invocation =
  clasetFormer.with_context_claset clasetFormer.Everywhere
    clasetLib.SearchFacts
val stepping_invocation =
  clasetFormer.with_context_claset clasetFormer.AtMemberships
    clasetLib.SearchFacts

fun with_function tactic cs (goal as (_,w)) ctxt =
  if boolSyntax.is_exists w andalso
     not (isSome (clasetLib.reading_budget ctxt)) andalso
     not (clasetLib.has_wrappers cs) andalso
     null (Context.Data.get clasetLib.assumed_hypotheses ctxt) then
    case clasetStep.function_witness searchBudget.free_charger cs w of
        NONE => tactic cs goal ctxt
      | SOME th => seq.result ([],K th)
  else tactic cs goal ctxt

fun apart tactic cs =
  CS_SEARCH_APART ignore cs (NTactical.DETERM (tactic cs))

fun closing tactic = closing_invocation (apart tactic)
fun with_citations tactic (args as _::_::_) goal ctxt =
      let
        fun prepare _ read cs = (cs,(cs,read))
        fun body (base,facts) cs g c =
          let
            val proof =
              SOME (clasetStep.cited_intros 4 (searchBudget.unbounded ())
                      base cs facts g c)
              handle HOL_ERR _ => NONE
          in case proof of SOME th => ([],K th) | NONE => apart tactic cs g c
          end
      in
        clasetFormer.with_prepared_claset prepare clasetFormer.Everywhere
          clasetLib.SearchFacts body (clasetLib.the_claset_of ctxt)
          args goal ctxt
      end
  | with_citations tactic args goal ctxt = closing tactic args goal ctxt

fun stepping tactic = stepping_invocation (NTactical.DETERM o tactic)
fun public_safe tactic = safe_invocation (NTactical.DETERM o tactic)

(* An elimination [P ==> (!x. A x ==> B x ==> r) ==> r] exposes a
   witness. Search may need an ordinary introduction for P to choose x.
   When that rule proves the converse, a tactic returning goals can
   instead leave the choice to the caller: [P <=> ?x. A x /\ B x].
   Derive both implications with the kernel. Neither rule alone licences
   the replacement. *)
local
  open boolSyntax

  fun converse major v combined
        ({spec = {kind = clasetRules.Intro, safe = false, ...}, thm, ...} :
          clasetLib.aesop_rule) =
        (let
          val intro = Drule.SPEC_ALL thm
          val (prems, target) = strip_imp_only (concl intro)
          fun apply extra =
            let
              val inst = match_term (pairSyntax.mk_pair (target, extra))
                                    (pairSyntax.mk_pair (major, v))
              val rule = Drule.INST_TY_TERM inst intro
              val facts = Drule.CONJUNCTS (Thm.ASSUME combined)
              fun supply (premise, SOME proof) =
                    Option.map (Thm.MP proof)
                      (List.find (aconv premise o concl) facts)
                | supply (_, NONE) = NONE
            in
              List.foldl supply (SOME rule) (#1 (strip_imp_only (concl rule)))
            end
        in
          case Lib.op_set_diff aconv (free_varsl prems) (free_vars target) of
              [extra] => if null (hyp intro) then apply extra else NONE
            | _ => NONE
        end handle HOL_ERR _ => NONE)
    | converse _ _ _ _ = NONE

  (* A destruction gives the existential directly. For an elimination,
     choose the existential itself as the result of the minor premise. *)
  fun expose clasetRules.Dest th = SOME th
    | expose clasetRules.Elim th =
        let
          val (major, rest) = dest_imp_only (concl th)
          val (minor, result) = dest_imp_only rest
          val (w, body) = dest_forall minor
          val v = variant (free_vars (concl th)) w
          val (conditions, final) = strip_imp_only (subst [w |-> v] body)
        in
          if not (is_var result andalso aconv result final) then NONE
          else
            let
              val witness = mk_exists (v, list_mk_conj conditions)
              val exists = Thm.EXISTS (witness, v)
                (Drule.LIST_CONJ (map Thm.ASSUME conditions))
              val branch = Thm.GEN v (Lib.itlist Thm.DISCH conditions exists)
              val opened = Thm.INST [result |-> witness] th
              val forward = Thm.MP (Thm.MP opened (Thm.ASSUME major)) branch
            in SOME (Thm.DISCH major forward) end
        end
    | expose _ _ = NONE

  (* When a defining equation removes the binder, repeated introductions
     must still get smaller, including after instantiation. Otherwise
     [P n <=> ?m. m = SUC n /\ Q m] and its converse with P and Q
     exchanged would send a safe tactic from P n to P (SUC (SUC n)). *)
  fun decreases left right =
    let
      fun copies v tm =
        if is_comb tm then copies v (rator tm) + copies v (rand tm)
        else if is_abs tm then
          let val (w, body) = dest_abs tm
          in if aconv v w then 0 else copies v body end
        else if aconv v tm then 1 else 0
    in
      Term.term_size right < Term.term_size left andalso
      List.all (fn v => copies v right <= copies v left) (free_vars right)
    end

  fun inversion cs forward =
    let
      val (major, witness) = dest_imp_only (concl forward)
      val (w, body) = dest_exists witness
      val v = variant (free_vars (concl forward)) w
      val combined = subst [w |-> v] body
      fun equivalent proof =
        let
          val back = Thm.CHOOSE (v, Thm.ASSUME witness) proof
          val eq = Drule.IMP_ANTISYM_RULE forward (Thm.DISCH witness back)
          val read = Conv.CONV_RULE
            (Conv.RAND_CONV (Conv.TRY_CONV Unwind.UNWIND_EXISTS_CONV)) eq
          val right = rhs (concl read)
        in
          if (is_exists right orelse decreases major right) andalso
             not (can (find_term (can (match_term major))) right)
          then SOME read else NONE
        end
    in
      if free_in v combined andalso not (aconv major witness) then
        Option.mapPartial equivalent
          (Lib.get_first (converse major v combined)
            (clasetLib.aesop_target_rules cs
              {q = major, qvars = Term.empty_tmset}))
      else NONE
    end

  (* Derive the views from the effective claset, after local deletions.
     They are not declarations in the claset used for search. *)
  val with_inversions =
    memoUtil.per_thread_function (fn () =>
      memoUtil.keyed_memo (Lib.curry Portable.pointer_eq)
        (fn cs =>
           let
             val derived = ref Term.empty_tmset
             fun add kind th current =
               let
                 val name = clasetLib.fresh_rule_name
                   {prefix = "__inverse_", from = 0} current
                 val spec = {kind = kind, safe = true, prio = NONE}
                 val rule = Drule.GEN_ALL th
                 val _ = derived := HOLset.add (!derived, concl rule)
               in clasetLib.add_derived_rule spec (name, rule) current end
             fun install eq current =
               let val (out, back) = Thm.EQ_IMP_RULE eq
               in
                 (* Use the contrapositive on a negative fact before the
                    swapped introduction can exchange it with the goal. *)
                 current |> add clasetRules.Intro back
                         |> add clasetRules.Dest out
                         |> add clasetRules.Dest (Drule.CONTRAPOS back)
               end
             fun derive (({kind, safe, ...} : clasetLib.rulespec, (_, th)),
                         current) =
               if not safe orelse kind = clasetRules.Intro orelse
                  not (null (hyp th)) then current
               else
                 case Option.mapPartial (inversion cs)
                        (expose kind (Drule.SPEC_ALL th))
                        handle HOL_ERR _ => NONE of
                     NONE => current
                   | SOME eq => install eq current
             val extra = List.foldr derive cs (clasetLib.rules_of cs)
           in (extra, !derived) end))

  (* A safe rule can take the existential back to a larger instance of
     the very question that exposed it. No goal need repeat. Use the
     search's embedding test when the same inversion recurs on a branch:
     more assumptions, or a different child of a split, are not a loop. *)
  exception Growing
  fun check_inversions derived =
    let
      val seen = ref Termtab.empty
      fun inspect node pos rule =
        let
          val path = List.nth (clasetGoal.goal_paths node, pos - 1)
          fun grows (parent,ancestor) =
            length parent <= length path andalso
            List.take (path,length parent) = parent andalso
            clasetGoal.grows_over (ancestor,node)
        in
          if List.exists grows (Termtab.lookup_list (!seen) rule) then
            raise Growing
          else seen := Termtab.cons_list (rule,(path,node)) (!seen)
        end
    in
      fn (node,pos,record) =>
        case clasetStep.kind_of record of
            clasetStep.RuleApplication {original,...} =>
              if HOLset.member (derived,concl original) then
                inspect node pos (concl original)
              else ()
          | _ => ()
    end

  val witness_intro = clasetStep.witness_intro

  (* Verify a set's defining property with just the eliminations for
     tuples and conjunctions. In particular do not turn a guarded
     introduction loose on its own conclusion. *)
  val exists_elim =
    let
      val p = mk_var ("P", Type.alpha --> Type.bool)
      val q = mk_var ("q", Type.bool)
      val x = mk_var ("x", Type.alpha)
      val px = mk_comb (p,x)
      val premise = mk_forall (x,mk_imp (px,q))
    in list_mk_forall ([p,q],mk_imp (mk_exists (x,px),mk_imp (premise,q))) end

  val pair_dest = List.mapPartial
    (fn (spec : clasetLib.rulespec, (_,th)) =>
       if #kind spec = clasetRules.Dest then SOME (concl th) else NONE)
    (clasetLib.iff_rules "pair" pairTheory.CLOSED_PAIR_EQ)

  fun property cs ctxt question =
    let
      fun eligible (spec : clasetLib.rulespec) t =
        #safe spec andalso
        (case #kind spec of
             clasetRules.Elim => aconv exists_elim t orelse
                                 aconv clasetStep.conjunction_elimination t
           | clasetRules.Dest => tmem t pair_dest
           | _ => false)
      fun add ((spec, named as (_,th)),trial) =
        if HOLset.isEmpty (Thm.hypset th) andalso eligible spec (concl th)
           andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
        then clasetLib.add_rule spec named trial else trial
      val trial = List.foldl add clasetLib.empty_cs (clasetLib.rules_of cs)
      val (gs,validate) = NTactical.DETERM (CS_SAFE_TAC trial)
                            ([],question) ctxt
    in
      if null gs then validate []
      else raise mk_HOL_ERR "classicalLib" "property" "not a projection"
    end

  fun enabled cs safe statement =
    let fun same ({spec,thm,...} : clasetLib.aesop_rule) =
          #kind spec = clasetRules.Intro andalso #safe spec = safe andalso
          HOLset.isEmpty (Thm.hypset thm) andalso
          aconv (concl thm) statement
    in List.exists same (clasetLib.rules_for_derived_concl cs statement) end

  fun choosing tactic cs (goal as (_,w)) ctxt =
    let
      fun attempt () =
        if (is_exists w orelse is_imp_only w andalso is_exists (rand w))
           andalso not (isSome (clasetLib.reading_budget ctxt))
           andalso not (clasetLib.has_wrappers cs)
           andalso null (Context.Data.get clasetLib.assumed_hypotheses ctxt)
           andalso clasetLib.rule_count cs <= 1024
           andalso enabled cs false witness_intro
           andalso enabled cs true (concl boolTheory.AND_INTRO_THM)
        then clasetFormer.comprehension cs goal (property cs ctxt)
        else NONE
    in
      case attempt () of
          NONE => tactic cs goal ctxt
        | SOME th => seq.result ([],K th)
    end

  (* In the reading of a tuple comprehension, the equation in
     [?x y. (a,b) = (x,y) /\ P x y] fixes every witness. Match the
     binders in order, never search for an instance of an unsafe rule.
     Require the corresponding introductions in the effective claset.
     Keep the ordinary answer unless every condition is already known. *)
  fun forced_tuples cs (result as (goals,validate)) =
    if null goals orelse not (List.all (is_exists o snd) goals) orelse
       clasetLib.has_wrappers cs then result
    else let
      exception Miss
      fun require b = if b then () else raise Miss
      val enabled = enabled cs
      fun prove (asl,w) =
        let
          fun binders 0 _ = raise Miss
            | binders n t =
                if not (is_exists t) then ([],t)
                else let val (v,b) = dest_exists t
                         val (vs,body) = binders (n-1) b
                     in require (not (tmem v vs)); (v::vs,body) end
          val (vars,body) = binders 33 w
          val (item,pattern) = dest_eq (fst (dest_conj body))
          val _ = require (pairSyntax.is_pair pattern)
          val forks = ref (length vars - 1)
          fun take [] _ _ = raise Miss
            | take (vs as v::rest) (p,t) args =
                if pairSyntax.is_pair p then
                  let val _ = (require (!forks > 0); forks := !forks - 1)
                      val (x,y) = pairSyntax.dest_pair p
                      val (a,b) = pairSyntax.dest_pair t
                      val (left,args') = take vs (x,a) args
                  in take left (y,b) args' end
                else (require (aconv v p andalso (is_var t orelse is_const t)
                               andalso not (tmem t vars)); (rest,t::args))
          val (left,args) = take vars (pattern,item) []
          val _ = require (null left)
          val room = ref 64
          fun known t =
            (require (!room > 0); room := !room - 1;
             if tmem t asl then ASSUME t
             else let val (a,b) = dest_conj t in CONJ (known a) (known b) end)
          fun build [] t = CONJ (REFL item) (known (snd (dest_conj t)))
            | build (a::rest) t =
                let val (v,b) = dest_exists t
                in EXISTS (t,a) (build rest (subst [v |-> a] b)) end
        in build (List.rev args) w end
      fun close () =
        let val proofs = map prove goals
            val _ = require (enabled false witness_intro andalso
                             enabled true (concl boolTheory.AND_INTRO_THM)
                             andalso enabled true (concl boolTheory.EQ_REFL))
        in ([],fn _ => validate proofs) end
    in close () handle Miss => result | HOL_ERR _ => result end

  (* Mutual bounds can contradict P x and ~P y without changing any
     variable of the goal. Ask for x=y in isolation. Take only the first
     safe introduction with premises, and only if both are the bounds
     as given. Never expand a competing rule's premises for this test. *)
  fun opposing cs (g as (asl,w)) ctxt =
    let
      exception Miss
      fun require b = if b then () else raise Miss
      fun atomic t = is_var t orelse is_const t
      fun equality x y xy yx =
        let
          val eq = mk_eq (x,y)
          val node = clasetGoal.from_goal_in ctxt ([],eq)
          val forms = clasetGoal.lookup_spellings node 1
          fun entries part =
            let val opened = clasetLib.opened_candidates clasetMeta.is_meta
                               part (#conclusion forms)
                val _ = require (null opened)
            in
              clasetLib.prepared_classical_candidates
                {unify=false, derive=ignore, query_metas=K Term.empty_varset,
                 schematic=K false, flexible_type=K false} part forms
            end
          (* Distinct endpoints cannot match reflexivity. *)
          fun refl ((_,(_,th)),_) =
            aconv (concl th) (concl boolTheory.EQ_REFL)
          val _ = require (List.all refl (entries (clasetLib.safe0_part cs)))
          val rule = case entries (clasetLib.safep_part cs) of
                         ((_,(false,th)),SOME _)::_ => th
                       | _ => raise Miss
          val _ = require (HOLset.isEmpty (Thm.hypset rule) andalso
                           (Tag.isEmpty (Thm.tag rule) orelse
                            Tag.isDisk (Thm.tag rule)))
          val _ = clasetFormer.small_input () (concl rule)
          (* Both parameters must be determined by matching the equation,
             not by choosing a value for a premise-only variable. *)
          val (vars,body) = strip_forall (concl rule)
          val (u,v) = case vars of [u,v] => (u,v) | _ => raise Miss
          val (premises,answer) = strip_imp_only body
          val (l,r) = case premises of [l,r] => (l,r) | _ => raise Miss
          val rel = rator (rator l)
          val _ = require (not (aconv u v) andalso is_const rel andalso
                           aconv answer (mk_eq (u,v)) andalso
                           aconv l (list_mk_comb (rel,[u,v])) andalso
                           aconv r (list_mk_comb (rel,[v,u])))
          val instance = Drule.ISPECL [x,y] rule
          val _ = require (aconv (concl instance) (list_mk_imp ([xy,yx],eq)))
        in Drule.LIST_MP [ASSUME xy,ASSUME yx] instance end
      fun check () =
        let
          val _ = require (aconv w F andalso length asl <= 64)
          val _ = app (clasetFormer.small_input ()) asl
          fun target tm =
            let val (pred,y) = dest_comb (dest_neg tm)
            in if atomic y then SOME (pred,y,tm) else NONE end
            handle HOL_ERR _ => NONE
          val negatives = List.mapPartial target asl
          fun pair xy =
            let
              val (rx,y) = dest_comb xy
              val (r,x) = dest_comb rx
              val _ = require (is_const r andalso atomic x andalso atomic y
                               andalso not (aconv x y) andalso
                               type_of x = type_of y)
              val yx = list_mk_comb (r,[y,x])
              val _ = require (tmem yx asl)
              fun conflicts (p,b,neg) =
                if aconv b y andalso tmem (mk_comb (p,x)) asl
                then SOME (p,neg) else NONE
              val (p,neg) = case Lib.get_first conflicts negatives of
                                NONE => raise Miss | SOME answer => answer
              val eq = equality x y xy yx
              val pos = EQ_MP (AP_TERM p eq) (ASSUME (mk_comb (p,x)))
            in SOME (MP (ASSUME neg) pos) end
            handle HOL_ERR _ => NONE | Miss => NONE
        in
          case if null negatives then NONE else Lib.get_first pair asl of
              NONE => raise Miss
            | SOME proof => ([], K proof)
        end
    in check () handle HOL_ERR _ => Tactical.ALL_TAC g ctxt
                     | Miss => Tactical.ALL_TAC g ctxt end
in
(* The saturating tactics report a no-op as failure, and inserting a fact is
   not a no-op, so their progress test spans the whole invocation: an engine
   that finds no step leaves the supplied facts in the residue instead of
   discarding them. The step tactics keep theirs, since one that could
   "succeed" by inserting alone would make NREPEAT insert for ever.
   Keep the first reduction unless the second closes more branches. *)
fun progress complete tactic =
  let
    fun attempt check cs = NTactical.DETERM (NTactical.NTRY (tactic check cs))
    fun finish cs goal ctxt =
      case attempt ignore cs goal ctxt of
          proof as ([], _) => proof
        | first as (goals, _) =>
            let val (extra,derived) = with_inversions cs
            in
              if Portable.pointer_eq (cs, extra) then first
              else
                let val other as (rest, _) =
                      attempt (check_inversions derived) extra goal ctxt
                in
                  if goals_eq rest [goal] then first
                  else if goals_eq goals [goal] orelse
                          length rest < length goals then other
                  else first
                end handle Growing => first
            end
    fun run cs goal ctxt = complete cs goal ctxt (finish cs goal ctxt)
  in fn facts => Tactical.CHANGED_TAC (safe_invocation run facts) end

fun FAST_TAC theorems =
  with_citations (with_function (choosing CS_FAST_TAC)) theorems
fun SLOW_TAC theorems =
  with_citations (with_function (choosing CS_SLOW_TAC)) theorems
fun SAFE_TAC theorems =
  let
    fun complete cs goal ctxt answer =
      let val result as (gs,_) = forced_tuples cs answer
      in
        if not (List.exists (aconv F o snd) gs) orelse
           clasetLib.has_wrappers cs orelse clasetLib.rule_count cs > 1024
           orelse isSome (clasetLib.reading_budget ctxt) orelse
           not (null (Context.Data.get clasetLib.assumed_hypotheses ctxt))
        then result
        else Tactical.THEN (K (K result), opposing cs) goal ctxt
      end
  in progress complete safe_with theorems end
fun CLARIFY_TAC theorems =
  progress (fn _ => fn _ => fn _ => Lib.I) (clarify_with Caller NONE) theorems
end

fun SAFE_STEP_TAC theorems = public_safe CS_SAFE_STEP_TAC theorems
fun CLARIFY_STEP_TAC theorems = public_safe CS_CLARIFY_STEP_TAC theorems
fun STEP_TAC theorems = stepping CS_STEP_TAC theorems
fun SLOW_STEP_TAC theorems = stepping CS_SLOW_STEP_TAC theorems
fun INST_STEP_TAC theorems = stepping CS_INST_STEP_TAC theorems

fun BEST_TAC theorems = with_citations (with_function CS_BEST_TAC) theorems
fun SLOW_BEST_TAC theorems = closing CS_SLOW_BEST_TAC theorems
fun FIRST_BEST_TAC theorems = closing CS_FIRST_BEST_TAC theorems
fun ASTAR_TAC theorems = closing CS_ASTAR_TAC theorems
fun SLOW_ASTAR_TAC theorems = closing CS_SLOW_ASTAR_TAC theorems
(* Isabelle's deepen_tac is started at 4.  With duplicated rules one bound
   more can take a hundred times as long, so a proof within the bound 2 is
   looked for first. *)
fun DEEPEN_TAC theorems =
  let
    fun deepen cs goal ctxt =
      let
        val extra =
          if isSome (clasetLib.reading_budget ctxt) orelse
             clasetLib.has_wrappers cs then seq.empty
          else clasetStep.reader_turn ctxt cs goal
      in deepen_with true extra cs {start = 2} goal ctxt end
  in
    with_citations (with_function deepen) theorems
  end

end
