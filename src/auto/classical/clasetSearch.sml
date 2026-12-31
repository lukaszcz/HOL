(*
  Search drivers for the classical reasoner.

  Line numbers refer to src/Pure/search.ML @ Isabelle2025-2.
  DEPTH_SOLVE follows lines 38--75: an explicit stack of lazy child
  sequences and duplicate-solution suppression.  BEST_FIRST follows
  lines 180--199, including eager child enumeration and deletion of all
  equal minima.  ASTAR follows lines 226--249, using the same heap
  frontier but removing one minimum at a time.
  DEEPEN follows lines 147--154 and restarts the bounded search until its
  first successful bound.

  DEPTH_SOLVE additionally implements dynamic, lossless commitment.  When
  the goal a choice point expanded disappears, the remaining alternatives
  of that choice point are discarded exactly when nothing bound since its
  source bears on a remaining goal ([bears_on_open]); some of those kept
  are tried only when all else has failed ([settle_choices]).  This is the
  persistent-store counterpart of blast's trail-based clashVar/prune test.
  Frontier searches do not make per-goal commitments, so BEST_FIRST and
  ASTAR deliberately do not prune.

  This dynamic test stands in for the static DETERM test of Isabelle's
  safe_depth_tac (src/Provers/classical.ML), which commits for any goal
  containing a schematic variable.  Tracking the actual binding
  dependency is both stronger and more selective: rigid subtrees commit,
  while shared metavariables retain the needed choices.

  The "classical.trace" trace is registered by clasetReplay, and each
  driver takes the level to report at as its first argument.  Level 1
  reports exhausted/bounded searches, level 2 reports expansions, bounds,
  and pruning, and level 3 prints complete candidate nodes.
*)
structure clasetSearch :> clasetSearch =
struct

open HolKernel

type node = clasetGoal.node
type expansion = node -> node seq.seq

val node_limit = ref 100000
val last_node_count = memoUtil.per_thread (fn () => ref 0)

fun node_count () = !(last_node_count ())

fun show_node node =
  Parse.term_to_string (clasetGoal.canonical_rendering node)

(* Every driver reports an admitted expansion here, so this is also where
   the shared work meter is charged. *)
fun expansion_trace level driver count node =
  (searchWork.note_expansion ();
   traceUtil.trace level 2
     (fn () =>
       driver ^ " expansion " ^ Int.toString count ^
       ", goals=" ^ Int.toString (clasetGoal.goal_count node) ^
       ", size=" ^ Int.toString (clasetGoal.size node));
   traceUtil.trace level 3
     (fn () => driver ^ " candidate: " ^ show_node node))

fun member_node node = List.exists (fn old => clasetGoal.equal (node, old))

datatype node_set =
    NodeList of int * node list
  | NodeSet of node Binaryset.set

val empty_node_set = NodeList (0, [])

fun compare_node (left, right) =
  case Int.compare (clasetGoal.goal_count left, clasetGoal.goal_count right) of
      EQUAL => clasetGoal.compare (left, right)
    | order => order

fun node_set_member current (NodeList (_, nodes)) = member_node current nodes
  | node_set_member current (NodeSet nodes) =
      Binaryset.member (nodes, current)

fun node_set_exists test (NodeList (_, nodes)) = List.exists test nodes
  | node_set_exists test (NodeSet nodes) =
      Option.isSome (Binaryset.find test nodes)

(* Keep the first few entries on a list to avoid computing ordering keys. *)
fun node_set_add node (NodeList (count, nodes)) =
      if count < 8 then NodeList (count + 1, node :: nodes)
      else
        NodeSet
          (List.foldl (fn (old, set) => Binaryset.add (set, old))
             (Binaryset.empty compare_node) (node :: nodes))
  | node_set_add node (NodeSet nodes) =
      NodeSet (Binaryset.add (nodes, node))

(* A child is one step further down than its parent. *)
fun note_transition parent child =
  clasetGoal.set_level (clasetGoal.level parent + 1) child

val marked_terms = clasetGoal.marked_terms
val marked_types = clasetGoal.marked_types

fun dependency_closure store goal_terms =
  let
    val all_terms = List.concat goal_terms
    (* Follow raw residues so the closure includes intermediate bindings. *)
    fun follow_terms [] seen types = (seen, types)
      | follow_terms (meta :: rest) seen types =
          if HOLset.member (seen, meta) then follow_terms rest seen types
          else
            let val seen' = HOLset.add (seen, meta)
            in
              case clasetMeta.term_residue store meta of
                  NONE => follow_terms rest seen' types
                | SOME residue =>
                    follow_terms (marked_terms [residue] @ rest) seen'
                      (marked_types [residue] @ types)
            end

    fun follow_types [] seen = seen
      | follow_types (meta :: rest) seen =
          if HOLset.member (seen, meta) then follow_types rest seen
          else
            let val seen' = HOLset.add (seen, meta)
            in
              case clasetMeta.type_residue store meta of
                  NONE => follow_types rest seen'
                | SOME residue =>
                    follow_types
                      (List.filter clasetMeta.is_tymeta (type_vars residue) @
                       rest) seen'
            end

    val (terms, types) =
      follow_terms (marked_terms all_terms)
        (HOLset.empty clasetMeta.meta_compare) (marked_types all_terms)
  in
    (terms, follow_types types (HOLset.empty Type.compare))
  end

(* [source] is the node the states expand, with the path of the goal they
   expand it at.  [rebound] tells a child of a checked search that bound the
   unknown side of the equation its source expanded to something other than
   the other side; [resumed] marks a state a checked search put back and now
   takes up.  [passed_over] holds the states the expansion leaves for last,
   and is asked for them when [states] is exhausted.  [opened] counts the
   states of [open_steps] on the line to the frame's.  [stuck] is SOME in a
   checked search.  [goals], the expanded one first, have no step at the
   source if [passed_over] turns out empty too and every step the frame has
   tried only led back; [repeated] holds the ancestors of the source these
   led back to, and [stepped] tells that one led elsewhere.  [parent] is the
   [stuck] of the frame beneath before it tried the step to the source, and
   NONE where that frame is not the parent or had stepped before. *)
type stuck = {goals : int list, repeated : node list, stepped : bool} option

type frame =
  {source : (node * int list) option, states : node seq.seq,
   passed_over :
     unit -> {valued : node seq.seq, open_steps : node seq.seq},
   opened : int, ancestors : node_set, rebound : node -> bool,
   resumed : bool, stuck : stuck, parent : stuck}

fun nothing_passed_over () = {valued = seq.empty, open_steps = seq.empty}

(* Compare as paths, treating the active subtree as one interval. *)
fun compare_active_path [] _ = EQUAL
  | compare_active_path _ [] = GREATER
  | compare_active_path (part :: path) (other :: candidate) =
      case Int.compare (part, other) of
          EQUAL => compare_active_path path candidate
        | order => order

(* Nothing is left in the child of the goal at the path: an instance of a
   goal keeps its path, and the goals it is split into extend it. *)
fun goal_completed active child =
  let
    (* Goal paths start ordered and replacing a goal splices its children in
       path order.  Earlier goals may still be present: a checked search
       need not expand the first goal. *)
    fun completed [] = true
      | completed (candidate :: rest) =
          case compare_active_path active candidate of
              LESS => true
            | EQUAL => false
            | GREATER => completed rest
  in
    completed (clasetGoal.goal_paths child)
  end

(* The terms of the goals of the source of which the child has something
   left. *)
fun terms_left source child =
  let
    fun left ((terms, path) :: goals) (candidate :: candidates) =
          (case compare_active_path path candidate of
               LESS => left goals (candidate :: candidates)
             | EQUAL => terms :: left goals (candidate :: candidates)
             | GREATER => left ((terms, path) :: goals) candidates)
      | left _ _ = []
  in
    left (ListPair.zipEq (clasetGoal.goal_terms source,
                          clasetGoal.goal_paths source))
      (clasetGoal.goal_paths child)
  end

fun within closure select meta =
  HOLset.member (select (Portable.HOLSusp.force closure), meta)

(* Whether an unknown of the closure was bound since the source. *)
fun binds_since closure source child =
  clasetMeta.exists_new_binding
    {term = within closure fst, ty = within closure snd}
    (clasetGoal.store source) (clasetGoal.store child)

(* Whether a binding made since the source bears on a goal still open: it
   binds an unknown the goal stood on at the source, or denies it a
   parameter.  Those unknowns are enough.  A step changes the goals it is
   not at only through bindings, whichever goals it goes through, so a goal
   still open holds what it stood on at the source and what its own steps
   brought in, and an unknown of the closed goal gets into it only when an
   unknown it stood on is bound.  What the goal stands on now would not be
   enough: once the unknown was bound, a step may have replaced the goal by
   goals that do not show it. *)
fun bears_on_open source child =
  let
    val old = clasetGoal.store source and new = clasetGoal.store child
    val stood_on =
      Portable.HOLSusp.delay
        (fn () => dependency_closure old (terms_left source child))
  in
    binds_since stood_on source child orelse
    clasetMeta.denies_since (within stood_on fst) old new
  end

(* What becomes of the choices beneath the child on the stack.  Those of a
   goal that was closed are discarded, unless a binding made since bears on
   a goal still open: another choice may then leave that goal a value it
   can use.  The others wait for last when their source's first goal is
   closed and no goal still open shows an unknown bound since.  They are
   other steps at a goal still open, or other values for an unknown it no
   longer shows.  Either may be needed, but where the goal cannot be solved
   the values may never end: [?m] grows for ever in [p ?m] beside
   [p ?m ==> q], with [q] false, while another rule proves the goal both
   came from. *)
fun settle_choices child frames =
  let
    val shown =
      Portable.HOLSusp.delay
        (fn () =>
          dependency_closure (clasetGoal.store child)
            (clasetGoal.goal_terms child))
    fun settle discarded last ((frame : frame) :: rest) =
          (case #source frame of
               NONE => (discarded, List.rev last, frame :: rest)
             | SOME (source, active) =>
                 if goal_completed active child andalso
                    not (bears_on_open source child)
                 then settle (discarded + 1) last rest
                 else if goal_completed (hd (clasetGoal.goal_paths source))
                           child andalso
                         not (binds_since shown source child)
                 then settle discarded (frame :: last) rest
                 else (discarded, List.rev last, frame :: rest))
      | settle discarded last [] = (discarded, List.rev last, [])
  in
    settle 0 [] frames
  end

(* A state identical to one of its own ancestors adds nothing: [expand] is a
   function of the node, so the subtree below the repetition is the subtree
   below the ancestor, which the same search reaches there by a shorter path.
   Without this an unsafe wrapper and the rule it undoes alternate for ever.
   Each frame keeps its source and the ancestors still on the stack beneath
   it. Pruning restores the set from the nearest surviving frame.

   A state that has grown over one of its ancestors -- the same goals
   under the same assumptions, each conclusion the ancestor's with terms
   wrapped round some of its parts -- is where a depth-first search can
   go on for ever, as a rule whose premise is its conclusion about a
   larger term, or a rewrite that wraps a term in an operation it leaves
   alone, keeps applying.  An equation one side of which is an unknown is
   closed by reflexivity, tried first, with the most general instance: the
   unknown becomes the other side.  A step that binds it to anything else
   -- [?w = l] through [takeWhile ?P l = l] -- names a term its own
   premises make equal to that side, and guesses the parts they leave
   open.  A checked search puts such states back.  One put back for
   binding goes beneath the rest of its stack.  One put back for growing
   is taken up once the rest of the stack has spent [first_allowance]
   expansions, the next after twice as many, and so on: a line that grows
   for ever advances a step at a time, ever more slowly, beside the rest.
   An allowance of sixteen leaves the searches the put-back was made for
   as cheap as when the states waited for the rest to be exhausted; one
   of four does not.

   A goal may have no step only for an unknown that another goal of the
   state settles: a simplification, an equation to substitute with or a
   rule at an applied unknown may then come to apply.  Where every step
   only leads back to an ancestor the goal is as stuck: the state the
   steps come back to is then the one that has none.  So is a goal that has
   a sum with an unknown summand, once its steps are exhausted: of the many
   sums that a number is, the unifier reads one, and the others are met
   only at the value.  So a checked search
   goes on from such a state at a goal sharing an unknown with the stuck
   one, if [waits] says that a value may give the stuck goal a step.  Most
   of these states are dead, and the goal beside may have values without
   end, so what lies below them is a search of its own, the detour, and
   the search proper takes the steps it would take without it.  The two
   take turns, the search proper up to [first_due] first and then the
   detour up to as much, doubling with each pair, so that a detour's proof
   does not wait for a search that goes on for ever, nor for the end of
   one that is long.  A state that is put by keeps what is known of its
   steps.  Once the search proper is exhausted the detour may spend
   [detour_share] times what that search has, but no more than
   [detour_allowance] beyond it: a search that ends still ends, one that
   was short is not made long by a hopeless detour, and one that was long
   is made at most about twice as long.  Of the proofs known to need a
   detour after the search proper, some forty values tried in turn, each
   with a simplification among as many assumptions, take nearly that much,
   and all others at most four times what the search proper has.

   A state with a goal that has no step whatever its unknowns become has no
   proof, and the search may still go on for long at its other goals before
   it comes to that one.  So a checked search looks now and then whether the
   state it is at is such a one, as [hopeless] says.  It then finds the
   lowest frame that was as hopeless, and gives up all that came of it.  A
   goal that only waits for a value has a step at that value, so no proof is
   lost.  There is a first look after [first_look] steps, and the next when
   their number has doubled.  Where a line was given up others like it are
   likely, and the next look comes [first_look] steps later.  A look tries
   the steps of every goal, so it waits in each case until [look_share]
   steps for each goal of the state have passed since the last one.

   A checked search is also fair.  A depth-first search follows its first
   alternative wherever it leads, and one that goes on for ever without
   growing hides every alternative after it, and every state put back:
   reordering alternatives only moves the divergence.  A fair search runs
   in rounds under a bound on its work, the sizes of the states it
   expands, which is what each expansion costs.  A task -- at first all
   the depth-first search left -- that spends the bound is split into its
   frames, each holding alternatives independent of the others' (a state
   carries all its goals), and these become the next round's tasks,
   nearest the root first, under twice the bound.  Given the work, it
   reaches every state of the search tree, so a proof there is found
   whatever the order of the alternatives; which states the tree holds is
   the step's choice, and FAST's, like Isabelle's step_tac, offers no
   unsafe rule where an instantiating one applies.  The fair search alone
   can lose a proof the depth-first one finds at once: the frames beneath
   its path run first, under ever larger bounds, and their tasks multiply.
   So the depth-first search runs alone up to [first_bound], and past it
   goes on beside the fair search of all it had left.  They take turns,
   the fair search first.  A turn of the depth-first search is as much
   work as it has done, and one of the fair search is a sixteenth of that;
   a turn ends with the expansion that spends it.  Together the turns of
   the fair search are then an eighth of the other's work.  For most
   proofs are the depth-first search's, and one it finds a little past the
   first bound should not cost much more for the fair search.  Once the
   depth-first search has done [leading_work], a turn of the fair search
   is half of that, so that a proof that needs much of it is found too.
   The dearest proof known of a depth-first search takes 380000.
   Either search exhausted has seen the whole tree, unless steps were left
   out as told below.  From the time that there are two, [going] is told at
   each state which of them is there, and may refuse one, so that the other
   goes on alone.  The proofs that the depth-first search finds for goals
   of the corpus take at most 23161 (list_L8999; the next most, 2581), and
   [first_bound] is above that.

   The steps of a state may leave others out ([clasetGoal.leaving_out]):
   those that the depth-first search reaches in another order, and those
   that seldom help and often lead on for ever.  They ask before they do,
   and at the states of the fair search the answer is no: a line that goes
   on for ever can come before every other order.  The frames of the
   depth-first search lack these steps, so the fair search then starts
   again from the root.  It gets its first turn also where the
   depth-first search is exhausted before: on a small tree that turn sees
   all of it, so there no proof depends on which steps are left out.
   The search proper is exhausted once that turn is over too.  A detour
   takes turns with this fair search as well, and what the fair search
   does is taken off the detour's allowance, so that a tree searched twice
   leaves no more to the detour than one searched once.  In the
   detour no step is left out: its states are no tree with one root that a
   fair search could start again from.
     Of the steps that seldom help, the loose ones, the search takes none at
   first.  Where it left one out and is exhausted, or would have a fair
   search beside it, it begins again with at most one on the way to each
   goal, and has the fair search beside that.
     Two numbers steer the turns of such a search.  No proof depends on
   either alone, as each of the two searches still gets any work in time.
   [left_out_bound] takes the place of [first_bound] and is the fair
   search's first turn, so that it begins before a tactic that also
   simplifies has spent its budget on such a line.  [left_out_share] is how
   much of the fair search's work the depth-first search gets: where there
   is no proof it is exhausted first, and the fair search beside it adds
   only a third. *)
val first_bound = 32768
val leading_work = 16 * first_bound
val left_out_bound = 4096
val left_out_share = 3
val first_allowance = 16
val step_work = 50
val first_due = 512
val detour_share = 12
val detour_allowance = 16384
val first_look = 32
val look_share = 8

(* What a depth search comes to: a solution, or the end of its turn. *)
datatype progress_step = Solution of node | Pause

(* [pausing] is told the work of each expansion, and says whether the search
   is to pause after it. *)
fun depth_search level
      {checked, select, expand, waits, hopeless, going, pausing} initial =
  let
    val steps = ref 0
    val looked_at = ref 0
    val look_at = ref first_look
    (* Whether a look at the state, if one is due, finds it hopeless. *)
    fun without_hope node =
      checked andalso
      (steps := !steps + 1; !steps >= !look_at) andalso
      !steps - !looked_at >= look_share * clasetGoal.goal_count node andalso
      let val found = hopeless node
      in
        looked_at := !steps;
        look_at := (if found then !steps + first_look else 2 * !steps);
        found
      end
    (* The stack without the lowest frame whose source has no proof, and the
       frames above that came of it.  What came of a state without a proof
       has none either, so halving the stack finds the frame. *)
    fun without_hopeless frames =
      let
        val sources =
          Vector.fromList
            (List.mapPartial
               (fn {source, ...} : frame => Option.map #1 source)
               (List.rev frames))
        fun lowest low high found =
          if low >= high then found
          else
            let
              val middle = (low + high) div 2
              val source = Vector.sub (sources, middle)
            in
              if hopeless source then lowest low middle (SOME source)
              else lowest (middle + 1) high found
            end
      in
        case lowest 0 (Vector.length sources) NONE of
            NONE => frames
          | SOME source =>
              List.filter
                (fn {ancestors, ...} : frame =>
                   not (node_set_member source ancestors)) frames
      end
    val no_ancestors = empty_node_set
    val alone = ref true
    val left_out = ref false
    fun may_leave_out () =
      (if !alone then left_out := true else (); !left_out)
    val loose_left_out = ref false
    val loose_steps = ref 0
    fun may_leave_out_loose steps =
      steps >= !loose_steps andalso may_leave_out () andalso
      (loose_left_out := true; true)
    fun ancestors_of [] = no_ancestors
      | ancestors_of ((frame : frame) :: _) = #ancestors frame
    (* [stuck] are goals of [source] found to have no step. *)
    fun expansion_frame source stuck parent opened ancestors pos =
      let
        val active = List.nth (clasetGoal.goal_paths source, pos - 1)
        val steps =
          Portable.HOLSusp.delay (fn () => expand pos source)
        val noted = seq.map (note_transition source)
      in
        {source = SOME (source, active),
         states =
           seq.delay
             (fn () =>
                let
                  val {states, passed_over = _} = Portable.HOLSusp.force steps
                in
                  noted states
                end),
         passed_over =
           fn () =>
             let
               val {valued, open_steps} =
                 #passed_over (Portable.HOLSusp.force steps) ()
             in
               {valued = noted valued, open_steps = noted open_steps}
             end,
         opened = opened,
         ancestors = node_set_add source ancestors,
         rebound =
           if checked then clasetGoal.rebinds_equation_side source pos
           else fn _ => false,
         resumed = false,
         stuck =
           if checked then
            SOME {goals = pos :: stuck, repeated = [], stepped = false}
           else NONE,
         parent = parent}
      end
    fun with_stuck stuck
          ({source, states, passed_over, opened, ancestors, rebound, resumed,
            parent, ...} : frame) : frame =
      {source = source, states = states, passed_over = passed_over,
       opened = opened, ancestors = ancestors, rebound = rebound,
       resumed = resumed, stuck = stuck, parent = parent}
    (* The frame's stuck goals, once a step has led back to [nodes]. *)
    fun led_back nodes ({source = SOME (source, _), ...} : frame)
          (SOME {goals, repeated, stepped}) =
          SOME {goals = goals,
                repeated =
                  List.filter
                    (fn node => not (clasetGoal.equal (node, source))) nodes @
                  repeated,
                stepped = stepped}
      | led_back _ _ _ = NONE
    (* The same once a step may lead elsewhere, and before one did. *)
    fun after_step (SOME {goals, repeated, ...} : stuck) : stuck =
          SOME {goals = goals, repeated = repeated, stepped = true}
      | after_step NONE = NONE
    fun before_step (SOME {stepped = true, ...} : stuck) : stuck = NONE
      | before_step stuck = stuck
    (* The frame without a step taken up at another goal, where a value of
       its unknowns may give the goal expanded a step. *)
    fun settling_frame ({source = SOME (source, _), opened, ancestors, ...}
                        : frame) goals =
          (case clasetGoal.position_settling source goals of
               SOME pos =>
                 if waits (hd goals) source then
                   SOME (expansion_frame (clasetGoal.for_detour source)
                           goals NONE opened ancestors pos)
                 else NONE
             | NONE => NONE)
      | settling_frame _ _ = NONE
    fun grows current ancestors =
      node_set_exists
        (fn ancestor => clasetGoal.grows_over (ancestor, current)) ancestors

    fun resumption current ({ancestors, opened, ...} : frame) : frame =
      {source = NONE, states = seq.result current,
       passed_over = nothing_passed_over, opened = opened,
       ancestors = ancestors,
       rebound = fn _ => false, resumed = true, stuck = NONE,
       parent = NONE}

    (* [queue] holds this round's frames in order, [next] the next
       round's newest first.  Of the current task, [spent] is the work
       done, [grown] holds the states put back for growing, oldest first,
       and the oldest is taken up once [since] expansions reach
       [allowance].  [last] holds the choices left for last, a stack for
       each time some were, those with fewest [opened] first, then oldest
       first: a rule may leave an unknown open again and again, as
       transitivity does, and a proof with few such steps must not wait
       for a line with ever more.  Once the stack is exhausted they go
       before the grown states: a line that grows for ever always leaves
       another grown state, while the allowance is counted beside the
       choices too. *)
    type rounds =
      {bound : int, spent : int, queue : frame list, next : frame list,
       grown : frame list, allowance : int, since : int,
       last : frame list list}
    fun task bound queue next : rounds =
      {bound = bound, spent = 0, queue = queue, next = next, grown = [],
       allowance = first_allowance, since = 0, last = []}
    fun with_grown ({bound, spent, queue, next, last, ...} : rounds) grown
          allowance since =
      {bound = bound, spent = spent, queue = queue, next = next,
       grown = grown, allowance = allowance, since = since, last = last}
    fun with_last ({bound, spent, queue, next, grown, allowance, since, ...}
                   : rounds) last =
      {bound = bound, spent = spent, queue = queue, next = next,
       grown = grown, allowance = allowance, since = since, last = last}
    fun leave_for_last (rounds : rounds) [] = rounds
      | leave_for_last rounds (frames as frame :: _) =
          let
            val opened = #opened (frame : frame)
            val (stack, others) =
              Lib.partition (fn {opened = n, ...} : frame => n = opened)
                frames
            fun insert (older :: later) =
                  if #opened (hd older : frame) <= opened then
                    older :: insert later
                  else stack :: older :: later
              | insert [] = [stack]
          in
            leave_for_last (with_last rounds (insert (#last rounds))) others
          end
    fun expanded work ({bound, spent, queue, next, grown, allowance, since,
                        last} : rounds) =
      {bound = bound, spent = spent + work, queue = queue, next = next,
       grown = grown, allowance = allowance, since = since + 1, last = last}
    fun put_back_grown (rounds : rounds) frame =
      with_grown rounds (#grown rounds @ [frame]) (#allowance rounds)
        (#since rounds)
    fun set_aside ({bound, queue, next, grown, last, ...} : rounds) frames =
      task bound queue
        (List.revAppend (frames @ grown @ List.concat last, next))

    (* Past the first bound the depth-first search and the fair one take
       turns: [fair] says which runs, [left] is the work left of its turn,
       [work] what the depth-first search has done with its last turn, and
       [waiting] holds the other search's rounds and stack. *)
    type turns =
      {fair : bool, left : int, work : int,
       waiting : rounds * frame list}
    datatype turn = Alone | Turn of turns
    (* Without the checks the question is left to the caller's node: a
       bounded search has the fair search at its bound to answer for. *)
    fun initial_frame leaving : frame =
      {source = NONE,
       states =
         seq.result
           (if checked then clasetGoal.leaving_out leaving initial
            else initial),
       passed_over = nothing_passed_over, opened = 0,
       ancestors = no_ancestors, rebound = fn _ => false, resumed = false,
       stuck = NONE, parent = NONE}
    fun first_frame () =
      initial_frame
        {orders = may_leave_out, loose = may_leave_out_loose,
         loose_steps = 1}
    fun is_fair (Turn {fair, ...}) = fair
      | is_fair Alone = false
    fun worked _ Alone = Alone
      | worked more (Turn {fair, left, work, waiting}) =
          Turn {fair = fair, left = left - more, work = work,
                waiting = waiting}

    (* The search proper and the detour, the search from its stuck states
       that wait: [detour] says which runs, and [other] holds the one that
       does not, idle once it is exhausted.  [work] and [detour_work] are
       what each has done, and the search proper runs to [due], and the
       detour after it, before [due] is doubled. *)
    type search = turn * rounds * frame list
    type run =
      {used : node list, detour : bool, work : int, detour_work : int,
       due : int, before_fair : int option, other : search}
    val idle : search = (Alone, task first_bound [] [], [])
    fun is_idle ((Alone, {queue = [], next = [], grown = [], last = [], ...},
                  []) : search) = true
      | is_idle _ = false
    fun with_used ({detour, work, detour_work, due, before_fair, other,
                    ...} : run) used =
      {used = used, detour = detour, work = work, detour_work = detour_work,
       due = due, before_fair = before_fair, other = other} : run
    fun with_other ({used, detour, work, detour_work, due, before_fair,
                     ...} : run) other =
      {used = used, detour = detour, work = work, detour_work = detour_work,
       due = due, before_fair = before_fair, other = other} : run
    fun charged n ({used, detour, work, detour_work, due, before_fair,
                    other} : run) =
      {used = used, detour = detour,
       work = if detour then work else work + step_work + n,
       detour_work =
         if detour then detour_work + step_work + n else detour_work,
       due = due, before_fair = before_fair, other = other} : run
    fun turned ({used, detour, work, detour_work, due, before_fair,
                 ...} : run) other =
      {used = used, detour = not detour, work = work,
       detour_work = detour_work, due = if detour then 2 * due else due,
       before_fair = before_fair, other = other} : run
    fun with_due ({used, detour, work, detour_work, before_fair, other,
                   ...} : run) due =
      {used = used, detour = detour, work = work, detour_work = detour_work,
       due = due, before_fair = before_fair, other = other} : run
    (* The search proper goes on beside a fair one from the root. *)
    fun with_fair ({used, detour, work, detour_work, due, other,
                    ...} : run) =
      {used = used, detour = detour, work = work, detour_work = detour_work,
       due = due, before_fair = SOME work, other = other} : run
    (* What the detour may do in all once the search proper is through. *)
    fun allowed ({work, before_fair, ...} : run) =
      let val proper = Option.getOpt (before_fair, work)
      in
        Int.min (detour_share * proper, proper + detour_allowance) -
        (work - proper)
      end
    fun is_due ({detour = false, work, due, other, ...} : run) =
          work >= due andalso not (is_idle other)
      | is_due (run as {detour_work, due, other, ...}) =
          detour_work >= (if is_idle other then allowed run else due)
    fun add_detour (run as {detour = true, ...} : run) rounds frame =
          (run, put_back_grown rounds frame)
      | add_detour (run as {other = (turn, waiting, stack), ...}) rounds
          frame =
          (with_other run (turn, put_back_grown waiting frame, stack), rounds)

    (* Whether the search that runs has left steps out. *)
    fun left_steps_out ({detour, ...} : run) = !left_out andalso not detour
    fun may_loosen ({detour, ...} : run) =
      !loose_left_out andalso !loose_steps = 0 andalso not detour
    (* The fair search's turn after the depth-first one's [work]. *)
    fun fair_turn run work =
      if left_steps_out run then work div left_out_share
      else if work < leading_work then work div 16
      else work div 2
    (* The turns, if [going] refuses the search that is there.  It is asked
       about the only search too where another one waits, as what they do
       may be charged differently; but that one goes on. *)
    fun refused ({other, ...} : run) Alone =
          (if is_idle other then () else ignore (going {fair = false});
           NONE)
      | refused _ (Turn (turns as {fair, ...})) =
          if going {fair = fair} then NONE else SOME turns
    fun frame_for source parent opened frames =
      expansion_frame source [] parent opened (ancestors_of frames)
        (select source)

    (* A fair search beside the depth-first one, which has left [rounds] and
       [held]. *)
    fun beside_fair run rounds held =
      let
        val from_root = left_steps_out run
        val (work, fair_rounds) =
          if from_root then
            (left_out_share * left_out_bound,
             set_aside (task (left_out_bound div 4) [] [])
               [initial_frame clasetGoal.leaving_nothing])
          else (first_bound, set_aside rounds (List.rev held))
        val turn =
          Turn {fair = true, left = fair_turn run work, work = work,
                waiting = (rounds, held)}
      in
        traceUtil.trace level 2
          (fn () => "depth-solve began a fair search beside itself");
        if #detour run then () else alone := false;
        (if from_root then with_fair run else run, turn, fair_rounds)
      end

    fun switch run current =
      let val {other = other as (turn, rounds, stack), ...} : run = run
      in
        if is_idle other then seq.empty
        else depth (turned run current) turn rounds stack
      end
    (* The tree with a loose step has all the states of the one without, its
       stuck states too, so the detour's begin again with it, and with them
       all that is counted for it. *)
    and with_a_loose_step ({used, ...} : run) =
          (traceUtil.trace level 2
             (fn () => "depth-solve began again with a loose step");
           loose_steps := 1;
           alone := true; left_out := false; loose_left_out := false;
           search_from_root used)
    and search_from_root used =
          depth
            {used = used, detour = false, work = 0, detour_work = 0,
             due = first_due, before_fair = NONE, other = idle}
            Alone (task first_bound [] []) [first_frame ()]
    and start run turn (rounds as {queue = [], next = [], ...} : rounds) =
          if may_loosen run andalso not (is_fair turn) then
            with_a_loose_step run
          else if !alone andalso left_steps_out run then
            let val (run, turn, rounds) = beside_fair run rounds []
            in
              if is_idle (#other run) then depth run turn rounds []
              else
                switch (with_due run (Int.max (#work run, step_work)))
                  (turn, rounds, [])
            end
          else switch run idle
      | start run turn {bound, queue = [], next, ...} =
          start run turn (task (2 * bound) (List.rev next) [])
      | start run turn {bound, queue = frame :: queue, next, ...} =
          depth run turn (task bound queue next) [frame]
    and depth run turn (rounds as {last = oldest :: last, ...} : rounds) [] =
          depth run turn (with_last rounds last) oldest
      | depth run turn (rounds as {grown = oldest :: grown, ...} : rounds)
          [] =
          depth run turn (with_grown rounds grown (#allowance rounds) 0)
            [oldest]
      | depth run turn rounds [] = start run turn rounds
      | depth run turn (rounds as {grown = oldest :: grown, allowance,
                                    since, ...} : rounds) stack =
          if since >= allowance then
            depth run turn (with_grown rounds grown (2 * allowance) 0)
              (oldest :: stack)
          else step run turn rounds stack
      | depth run turn rounds stack = step run turn rounds stack
    and begin_fair run rounds held =
          let val (run, turn, rounds) = beside_fair run rounds held
          in depth run turn rounds [] end
    and take_turn run ({fair, work, waiting = (other, stack), ...} : turns)
          rounds held =
          let
            val (left, work) =
              if fair then (work, 2 * work) else (fair_turn run work, work)
          in
            depth run
              (Turn {fair = not fair, left = left, work = work,
                     waiting = (rounds, held)})
              other stack
          end
    and step run turn rounds [] = depth run turn rounds []
      | step run turn rounds ((frame : frame) :: rest) =
          seq.delay
            (fn () =>
              case refused run turn of
                  SOME turns => take_turn run turns rounds (frame :: rest)
                | NONE =>
              case seq.cases (#states frame) of
                  NONE =>
                    let
                      val {valued, open_steps} = #passed_over frame ()
                      fun leave (opened, states, rounds) =
                        if seq.null states then rounds
                        else
                          (traceUtil.trace level 2
                             (fn () =>
                               "depth-solve left passed-over steps for \
                               \last");
                           leave_for_last rounds
                             [{source = #source frame, states = states,
                               passed_over = nothing_passed_over,
                               opened = opened,
                               ancestors = #ancestors frame,
                               rebound = #rebound frame,
                               resumed = #resumed frame, stuck = NONE,
                               parent = NONE}])
                      val opened = #opened frame
                      fun settled goals =
                            (case settling_frame frame goals of
                                 NONE => (run, rounds, rest)
                               | SOME other =>
                                   (traceUtil.trace level 2
                                      (fn () =>
                                        "depth-solve left a stuck goal for \
                                        \another");
                                    let
                                      val (run, rounds) =
                                        add_detour run rounds other
                                    in
                                      (run, rounds, rest)
                                    end))
                      fun sums_unknown (pos :: _) (SOME (source, _)) =
                            clasetGoal.sums_unknown source pos
                        | sums_unknown _ _ = false
                      fun exhausted (SOME {goals, stepped = true, ...}) =
                            if sums_unknown goals (#source frame) then
                              settled goals
                            else (run, rounds, rest)
                        | exhausted (SOME {goals, repeated = [], ...}) =
                            settled goals
                        | exhausted (SOME {repeated, ...}) =
                            (case (#parent frame, rest) of
                                 (stuck as SOME _, below :: older) =>
                                   (run, rounds,
                                    with_stuck (led_back repeated below stuck)
                                      below :: older)
                               | _ => (run, rounds, rest))
                        | exhausted NONE = (run, rounds, rest)
                      val (run, rounds, rest) =
                        if seq.null valued andalso seq.null open_steps then
                          exhausted (#stuck frame)
                        else
                          (run,
                           leave
                             (opened + 1, open_steps,
                              leave (opened, valued, rounds)),
                           rest)
                    in
                      depth run turn rounds rest
                    end
                | SOME (current, siblings) =>
                    let
                      val next_frame =
                        {source = #source frame, states = siblings,
                         passed_over = #passed_over frame,
                         opened = #opened frame,
                         ancestors = #ancestors frame,
                         rebound = #rebound frame, resumed = #resumed frame,
                         stuck = after_step (#stuck frame),
                         parent = #parent frame}
                      val (discarded, last, rest1) =
                        settle_choices current (next_frame :: rest)
                      val _ =
                        if discarded = 0 then ()
                        else
                          traceUtil.trace level 2
                            (fn () =>
                              "dynamic pruning discarded " ^
                              Int.toString discarded ^ " choice points")
                      val rounds =
                        if List.null last then rounds
                        else
                          (traceUtil.trace level 2
                             (fn () =>
                               "dynamic pruning left " ^
                               Int.toString (length last) ^
                               " choice points for last");
                           leave_for_last rounds last)
                      (* [next_frame] is still the first frame beneath. *)
                      val untouched = discarded = 0 andalso List.null last
                      (* A state taken up again passed these checks when it
                         was put back. *)
                      val fresh = not (#resumed frame)
                      (* The stack with [current] still to expand. *)
                      fun held () =
                        {source = #source frame, states = seq.result current,
                         passed_over = nothing_passed_over,
                         opened = #opened frame,
                         ancestors = #ancestors frame,
                         rebound = #rebound frame,
                         resumed = #resumed frame, stuck = NONE,
                         parent = NONE} :: rest1
                      (* The same as the search goes back to it: the frame
                         with what is known of its steps. *)
                      fun stack () =
                        if untouched then
                          {source = #source frame,
                           states = seq.cons current siblings,
                           passed_over = #passed_over frame,
                           opened = #opened frame,
                           ancestors = #ancestors frame,
                           rebound = #rebound frame,
                           resumed = #resumed frame, stuck = #stuck frame,
                           parent = #parent frame} :: rest
                        else held ()
                      fun expand turn work =
                        (expansion_trace level "depth-solve"
                           (length (#used run) + 1) current;
                         let
                           val pause = pausing (step_work + work)
                           val rest =
                             depth (charged work run) (worked work turn)
                               (expanded work rounds)
                               (frame_for current
                                  (if untouched then
                                     before_step (#stuck frame)
                                   else NONE)
                                  (#opened frame) rest1 ::
                                rest1)
                         in
                           if pause then seq.cons Pause rest else rest
                         end)
                    in
                      if fresh andalso List.null (clasetGoal.goals current)
                      then
                        if member_node current (#used run) then
                          depth run turn rounds rest1
                        else
                          seq.cons (Solution current)
                            (depth (with_used run (current :: #used run)) turn
                               rounds rest1)
                      else if fresh andalso
                              node_set_member current (#ancestors frame)
                      then
                        (traceUtil.trace level 2
                           (fn () =>
                             "depth-solve dropped a state repeating an \
                             \ancestor");
                         depth run turn rounds
                           (if untouched then
                              with_stuck
                                (led_back [current] frame (#stuck frame))
                                next_frame :: rest
                            else rest1))
                      else if checked andalso fresh andalso
                              #rebound frame current
                      then
                        (traceUtil.trace level 2
                           (fn () => "depth-solve put back a state");
                         depth run turn rounds
                           (rest1 @
                            [resumption current frame]))
                      else if checked andalso fresh andalso
                              grows current (#ancestors frame)
                      then
                        (traceUtil.trace level 2
                           (fn () => "depth-solve put back a grown state");
                         depth run turn
                           (put_back_grown rounds
                              (resumption current frame))
                           rest1)
                      else if not checked then expand turn 0
                      else
                        let
                          val work = clasetGoal.formula_size current
                          val bound_spent = #spent rounds >= #bound rounds
                        in
                          if without_hope current
                          then
                            (traceUtil.trace level 2
                               (fn () =>
                                 "depth-solve gave up a line with a goal \
                                 \that can get no step");
                             depth run turn rounds (without_hopeless rest1))
                          else if is_due run then
                            switch run (turn, rounds, stack ())
                          else case turn of
                              Alone =>
                                if #spent rounds <
                                   (if left_steps_out run then left_out_bound
                                    else first_bound)
                                then expand turn work
                                else if may_loosen run then
                                  with_a_loose_step run
                                else begin_fair run rounds (held ())
                            | Turn turns =>
                                if #left turns <= 0 then
                                  take_turn run turns rounds (stack ())
                                else if #fair turns andalso bound_spent then
                                  (traceUtil.trace level 2
                                     (fn () => "depth-solve set a task aside");
                                   start run turn
                                     (set_aside rounds (List.rev (held ()))))
                                else expand turn work
                        end
                    end)
  in
    seq.delay (fn () => search_from_root [])
  end

fun DEPTH_SOLVE level expand initial =
  seq.mapPartial (fn Solution node => SOME node | Pause => NONE)
    (depth_search level
       {checked = false, select = fn _ => 1,
        waits = fn _ => fn _ => false, hopeless = fn _ => false,
        expand = fn _ => fn node =>
          {states = expand node, passed_over = nothing_passed_over},
        going = fn _ => true, pausing = fn _ => false} initial)

(* Which goal a search takes first decides what it finds within its work,
   and no choice is best for every goal.  So where [select_beside] gives
   another choice than [select], a second search, by [select_beside] and
   from the root, goes on beside the first.  It has a detour of its own, as
   the first one's allowance is no more than that search needs.
   The first search takes the steps it would take alone.  The second gets a
   turn once the first has done [beside_from] work and a state had the
   choices differ, and again each time that work has doubled, up to a
   [beside_share]th of it, so that a proof of the first costs little more.
   That share finds a proof too where the first goes on for ever.  Once the
   first is exhausted without a proof, the second may do up to
   [beside_after] times its work.  The proofs known to need the second
   search take at most 4.2 times as much for conjunctions of five parts, and
   up to eight for one of eight. *)
val beside_from = 512
val beside_share = 8
val beside_after = 8

fun CHECKED_DEPTH_SOLVE level
      {select, select_beside, expand, waits, hopeless, going} initial =
  let
    fun search {select, going} =
      let
        val spent = ref 0
        val due = ref 0
        fun pausing work = (spent := !spent + work; !spent >= !due)
      in
        {spent = spent, due = due,
         progress =
           seq.delay (fn () =>
             depth_search level
               {checked = true, select = select, expand = expand,
                waits = waits, hopeless = hopeless, going = going,
                pausing = pausing} initial)}
      end
    val differed = ref false
    fun select_noting beside node =
      let val pos = select node
      in
        if !differed orelse beside node = pos then () else differed := true;
        pos
      end
    val {spent, due, progress} =
      search
        {select =
           case select_beside of
               SOME beside => select_noting beside
             | NONE => select,
         going = going}
    val second =
      search
        {select = Option.getOpt (select_beside, select),
         going = fn _ => true}
    (* An exception from [expand] stops a search, and it is then entered
       again from its beginning, so each turn sets its bound anew. *)
    fun first solved bound beside progress =
      seq.delay (fn () =>
        (due := bound;
         case seq.cases progress of
             SOME (Solution node, progress) =>
               seq.cons node (first true bound beside progress)
           | SOME (Pause, progress) =>
               if !differed andalso not solved andalso going {fair = true}
               then turn bound beside progress
               else first solved (2 * bound) beside progress
           | NONE =>
               if solved orelse not (!differed) then seq.empty
               else
                 (traceUtil.trace level 2
                    (fn () => "depth-solve goes on in the other order");
                  last (beside_after * !spent) beside)))
    and turn bound beside progress =
      seq.delay (fn () =>
        (#due second := bound div beside_share;
         case seq.cases beside of
             SOME (Solution node, beside) =>
               seq.cons node (turn bound beside progress)
           | SOME (Pause, beside) => back bound beside progress
           | NONE => back bound seq.empty progress))
    and back bound beside progress =
      (ignore (going {fair = false});
       first false (2 * bound) beside progress)
    and last bound beside =
      seq.delay (fn () =>
        (#due second := bound;
         case seq.cases beside of
             SOME (Solution node, beside) => seq.cons node (last bound beside)
           | _ => seq.empty))
  in
    first false beside_from (#progress second) progress
  end

val split_satisfied = Lib.partition

val check_period = 100

fun limit_reached limit count =
  limit > 0 andalso count >= limit andalso
  (count = limit orelse count mod check_period = 0)

fun allow_expansion level driver limit count node =
  if limit_reached (limit ()) count then
    (last_node_count () := count;
     traceUtil.trace level 1
       (fn () =>
         driver ^ " stopped at node limit " ^ Int.toString (limit ()));
     false)
  else
    (last_node_count () := count + 1;
     expansion_trace level driver (count + 1) node;
     true)

fun add_nodes values heap =
  List.foldr (fn (node, current) => searchHeap.add node current)
    heap values

(* A state's provability does not depend on the path that reached it, and
   a frontier driver enumerates all of a state's children when it expands
   it, so expanding the same state again can only repeat that enumeration.
   Without the test the drivers do repeat it: a universal assumption whose
   elimination consumes it is re-derived on a sibling branch, the instance
   takes a fresh metavariable each round, and the cycle reaches the
   frontier at an unchanged size -- three states, alternating, for as long
   as the caller waits.  So do two rules that lead from a goal back to it
   by way of a new unknown.  The states of such a cycle differ in the names
   of their metavariables alone, so the key is the state without them
   ([clasetGoal.form]).  A state that comes back at a lower price is
   expanded again.
   DEPTH_SOLVE needs no such set: it commits and backtracks, and its
   ancestor test already covers its own paths.

   Isabelle's BEST_FIRST (src/Pure/search.ML @ Isabelle2025-2) carries no
   closed set.  This is deliberately past it: the suppressed expansion is
   one the driver has already made.

   [expanded] holds each expanded state's form with the least price at
   which it was expanded. *)
type expanded = (clasetGoal.form, int) Redblackmap.dict

val none_expanded : expanded =
  Redblackmap.mkDict clasetGoal.compare_form

fun was_expanded (expanded : expanded) form (price : int) =
  case Redblackmap.peek (expanded, form) of
      SOME least => least <= price
    | NONE => false

(* [work] counts what the expansions cost and the states they led to. *)
type frontier =
  {heap : node searchHeap.heap, count : int, work : int, seen : expanded}

(* A search that goes on by [step], after [work]. *)
datatype progress =
    Solved of node list * (unit -> progress)
  | Searching of {work : int, step : unit -> progress}
  | Exhausted of node seq.seq
  | Stopped

type search = {work : int, step : unit -> progress}

type finish =
  {fact : node -> (unit -> node option) option,
   single : node -> {states : node seq.seq,
                     omitted : unit -> node seq.seq option},
   close : node -> node option}

type frontier_order =
  {driver : string, compare : node * node -> order, price : node -> int,
   remove_minimum : node searchHeap.heap -> node * node searchHeap.heap,
   limit : unit -> int, cost : node -> int, ready : finish option}

(* A substitution repeated in the last sibling may make it larger
   than a whole tree of states with two goals still to prove. Look for
   one direct proof before starting down a non-shrinking fork. *)
fun finishing NONE _ _ _ = NONE
  | finishing (SOME {fact, ...} : finish option) parent heap
      (first :: (rest as _::_::_)) =
      let
        fun stagnant n = clasetGoal.goal_count n = 2 andalso
                         clasetGoal.size n >= clasetGoal.size parent
        fun fork [] _ = false
          | fork (n :: nodes) found =
              if stagnant n then found orelse fork nodes true
              else fork nodes found
      in
        if searchHeap.is_empty heap andalso clasetGoal.goal_count parent = 2
           andalso clasetGoal.goal_count first = 1 andalso
           clasetGoal.size first > clasetGoal.size parent andalso
           not (clasetGoal.has_unknowns first 1) andalso fork rest false
        then Option.map (fn close => (first,close)) (fact first)
        else NONE
      end
  | finishing _ _ _ _ = NONE

(* A cut may choose the only child of the last state and leave it with
   no step. Only after the searches beside this one have had their turns
   try the omitted introductions. Pay for that part of the expansion and
   for each open child, without starting another search at any of them. *)
fun finish_cut allow satisfied close parent intros count =
  let
    fun next n steps = seq.delay (fn () =>
      case seq.cases steps of
          NONE => seq.empty
        | SOME (step, rest) =>
            let val child = note_transition parent step
            in
              if satisfied child then seq.cons child (next n rest)
              else if not (allow n child) then seq.empty
              else
                case close child of
                    NONE => next (n+1) rest
                  | SOME result =>
                      seq.cons (note_transition child result) (next (n+1) rest)
            end)
  in
    seq.delay (fn () =>
      if allow count parent then next (count+1) intros else seq.empty)
  end

fun frontier_from (order as {driver,price,remove_minimum,limit,cost,ready,...}
                     : frontier_order)
      level satisfied expand last ({heap,count,work,seen} : frontier)
      : search =
  let
    fun go_on cut frontier =
      Searching (frontier_from order level satisfied expand cut frontier)
    fun expand_next () =
      let
        val (current, remaining) = remove_minimum heap
        val form = clasetGoal.form current
      in
        if was_expanded seen form (price current) then
          (traceUtil.trace level 2
             (fn () => driver ^ " dropped a state it has already expanded");
           go_on NONE
             {heap = remaining, count = count, work = work, seen = seen})
        else if not (allow_expansion level driver limit count current) then
          Stopped
        else
          let
            fun ordinary () = {states = expand current, omitted = Lib.K NONE}
            val {states, omitted} =
              case ready of
                  SOME {single, ...} =>
                    if searchHeap.is_empty remaining andalso
                       clasetGoal.goal_count current = 1 andalso
                       clasetGoal.has_unknowns current 1
                    then single current else ordinary ()
                | NONE => ordinary ()
            val news =
              seqUtil.list_of (seq.map (note_transition current) states)
            val (solutions, pending) = split_satisfied satisfied news
            val cut =
              case (solutions, pending) of
                  ([], []) => last
                | ([], [_]) => Option.map (fn s => (current, s)) (omitted ())
                | _ => NONE
            (* Replay can reject every solution. Keep both the siblings
               just generated and the states already on the frontier,
               but build the next heap only if the caller asks for it. *)
            fun next () =
              let
                val used = work + cost current + length news
                fun queue n u =
                  go_on cut
                    {heap = add_nodes pending remaining, count = n, work = u,
                     seen = Redblackmap.insert (seen, form, price current)}
                (* Only a full expansion enters [seen]. On a miss or
                   replay rejection the original heap order survives. *)
                fun offer (node,close) () =
                  if not (allow_expansion level driver limit (count+1) node)
                  then Stopped
                  else
                    case close () of
                        NONE => queue (count+2) (used + cost node)
                      | SOME child =>
                          let
                            val result = note_transition node child
                            fun resume () = queue (count+2) (used+cost node+1)
                          in
                            if satisfied result then Solved ([result],resume)
                            else resume ()
                          end
              in
                case finishing ready current remaining pending of
                    NONE => queue (count+1) used
                  | SOME pair => Searching {work = used, step = offer pair}
              end
          in
            if List.null solutions then next () else Solved (solutions, next)
          end
      end
    fun step () =
      if searchHeap.is_empty heap then
        (last_node_count () := count;
         traceUtil.trace level 1 (fn () => driver ^ " search exhausted");
         Exhausted
           (case (ready, last) of
                (SOME {close, ...}, SOME (parent, intros)) =>
                  finish_cut (allow_expansion level driver limit) satisfied
                    close parent intros count
              | _ => seq.empty))
      else expand_next ()
  in
    {work = work, step = step}
  end

(* The search of a root that is not satisfied. *)
fun frontier_start (order as {compare, ...} : frontier_order) level satisfied
      expand root =
  frontier_from order level satisfied expand NONE
    {heap = searchHeap.add root (searchHeap.empty compare), count = 0,
     work = 0, seen = none_expanded}

(* A batch of solutions interrupts a turn, not the search. Resume the
   same turn with its work and the other frontier still in scope. *)
fun following running ended progress =
  case progress of
      Solved (nodes, next) =>
        Solved (nodes, fn () => following running ended (next ()))
    | Searching search => running search
    | _ => ended progress

(* What [progress] comes to, with [work] done before. *)
fun after work progress =
  following
    (fn {work = more, step} =>
       Searching {work = work + more, step = fn () => after work (step ())})
    Lib.I progress

(* [first], and [second] beside it once [first] has done [from] work and
   [needed ()] holds: it gets its turn each time that work has doubled, up to
   a [share]th of it.  Where one comes to an end without a solution, the rest
   is what [first_ended tail second] or [second_ended ending first] says. *)
fun beside {from, share, needed, first_ended, second_ended} =
  let
    fun go turn (first : search) (second : search) =
      Searching
        {work = #work first + #work second,
         step = fn () => take_turn turn first second}
    and take_turn (turn as {due, second_runs = false}) first second =
          if #work first >= due andalso needed () then
            take_turn {due = due, second_runs = true} first second
          else
            following (fn first => go turn first second)
              (fn Exhausted tail =>
                    after (#work first) (first_ended tail second)
                | ending => ending)
              (#step first ())
      | take_turn (turn as {due, second_runs = true}) first second =
          if #work second >= due div share then
            take_turn {due = 2 * due, second_runs = false} first second
          else
            following (go turn first) (fn ending => second_ended ending first)
              (#step second ())
  in
    go {due = from, second_runs = false}
  end

(* A second search begins once the first has done this work, which all but a
   few proofs need less than. *)
val second_from = 128

(* A search without loose steps ends after this work where it left one out:
   the search with one of them on each way has all its states too. *)
val loose_from = 1024

(* The search from [root], where steps may be left out
   ([clasetGoal.leaving_out]): first with none of the loose steps, up to
   [loose_from], and then with one of them on the way to each goal, as few
   proofs need more.  Beside each goes the search of the whole tree, once
   steps were left out.  Where no loose step is left to try, or one was not
   enough, the whole tree is searched for [second_from] of work more: with two
   loose steps a tree often has no end. *)
fun leading_search start root =
  let
    fun with_loose_steps loose_steps =
      let
        val left_out = ref false
        val loose_left_out = ref false
        fun note noted () = (left_out := true; noted := true; true)
        val leading =
          start
            (clasetGoal.leaving_out
               {orders = note left_out,
                loose = fn steps =>
                  steps >= loose_steps andalso note loose_left_out (),
                loose_steps = 1} root)
        val whole = start (clasetGoal.leaving_out clasetGoal.leaving_nothing
                             root)
        fun may_loosen () = !loose_left_out andalso loose_steps = 0
        fun up_to end_at stops ({work, step} : search) =
          if work >= end_at andalso stops () then Exhausted seq.empty
          else
            Searching
              {work = work,
               step = fn () => following (up_to end_at stops) Lib.I (step ())}
        fun first_ended tail whole =
          if may_loosen () then with_loose_steps 1
          else if !left_out then up_to second_from (fn () => true) whole
          else Exhausted tail
      in
        beside
          {from = second_from, share = left_out_share,
           needed = fn () => !left_out, first_ended = first_ended,
           second_ended = fn ending => fn _ => ending}
          {work = 0, step = fn () => up_to loose_from may_loosen leading} whole
      end
  in
    with_loose_steps 0
  end

(* The solutions a search comes to.  Delayed, so that a search stopped by an
   exception goes on from that state when it is forced again. *)
fun solutions_of (Solved (solutions, next)) =
      seq.append (seq.fromList solutions)
        (seq.delay (fn () => solutions_of (next ())))
  | solutions_of (Searching {step, ...}) =
      seq.delay (fn () => solutions_of (step ()))
  | solutions_of (Exhausted tail) = tail
  | solutions_of Stopped = seq.empty

(* [search] from the root made of [initial], unless that is a solution. *)
fun searched satisfied search initial =
  seq.delay
    (fn () =>
      let val root = clasetGoal.set_level 0 initial
      in
        last_node_count () := 0;
        if satisfied root then seq.result root
        else solutions_of (search root)
      end)

fun frontier_search order level satisfied expand =
  searched satisfied
    (leading_search (frontier_start order level satisfied expand))

(* Equal minima represent the same search state, so expand the first of
   them and discard its duplicates. *)
val best_minimum = searchHeap.delete_min_class

(* A state met again after fewer loose steps may have others. *)
fun best_order driver cost ready =
  {driver = driver, compare = clasetGoal.compare,
   price = clasetGoal.loose_count, remove_minimum = best_minimum,
   limit = fn () => !node_limit, cost = cost, ready = ready}

val first_order = best_order "best-first" (Lib.K 1)

fun BEST_FIRST_BY ready = frontier_search (first_order (SOME ready))
val BEST_FIRST = frontier_search (first_order NONE)

(* A state is solved when all its goals are, so one goal without a proof
   shows that the state has none.  A search that takes the goals in their
   order finds that out only once it has tried every step for those before
   it, and where they have steps without end, as a goal that says little of
   its unknowns does, it never gets there.  The second search looks for
   such goals.  An expansion of the first reads one goal, one of the second
   every goal of the state. *)
val decide_share = 4

fun checked_best_first ready level satisfied {expand, decide} =
  let
    fun search root =
      let
        (* Exhaustion can rule out a proof only if this search covered
           every choice and found no solution. Two paths merged here
           may give different proofs in the first search. *)
        val can_refute = ref true
        fun deciding node =
          let val {states, whole} = decide node
          in
            if whole then () else can_refute := false;
            states
          end
        fun found node =
          if satisfied node then (can_refute := false; true) else false
        val deciding_search =
          frontier_start
            (best_order "deciding best-first" clasetGoal.goal_count NONE) level
            found deciding root
        fun decided (ending as Exhausted _) first =
              if !can_refute then ending else Searching first
          | decided _ first = Searching first
      in
        case leading_search
               (frontier_start (first_order ready) level satisfied expand)
               root of
            Searching first =>
              beside
                {from = second_from, share = decide_share,
                 needed = fn () => true, first_ended = Lib.K o Exhausted,
                 second_ended = decided} first deciding_search
          | ending => ending
      end
  in
    searched satisfied search
  end

fun CHECKED_BEST_FIRST_BY ready = checked_best_first (SOME ready)
val CHECKED_BEST_FIRST = checked_best_first NONE

fun astar_cost node =
  clasetGoal.size node + 5 * clasetGoal.level node

fun astar_compare (left, right) =
  Int.compare (astar_cost left, astar_cost right)

fun astar ready level =
  frontier_search
    {driver = "A*", compare = astar_compare,
     price = fn node => clasetGoal.level node + clasetGoal.loose_count node,
     remove_minimum = searchHeap.delete_min,
     limit = fn () => !node_limit, cost = Lib.K 1, ready = ready}
    level

fun ASTAR_BY ready = astar (SOME ready)
val ASTAR = astar NONE

datatype frontier_state =
    Ready of
      {heap : node searchHeap.heap, seen : expanded, count : int}
  | Selected of
      {current : node, form : clasetGoal.form,
       remaining : node searchHeap.heap, seen : expanded, count : int}
  | Scanning of
      {cursor : node seq.seq, reversed : node list,
       remaining : node searchHeap.heap,
       seen : expanded, count : int, paid : bool}
  | Answers of
      {results : node list, heap : node searchHeap.heap,
       seen : expanded, count : int}
  | Done

datatype frontier_session = FrontierSession of (unit -> frontier_step)
and frontier_step =
    StepResult of node
  | StepExhausted
  | StepYielded of searchBudget.kind * searchBudget.usage

datatype frontier_outcome =
    FrontierResult of {node : node, session : frontier_session}
  | FrontierExhausted
  | FrontierYielded of
      {kind : searchBudget.kind, usage : searchBudget.usage,
       session : frontier_session}

fun new_frontier_session
      {driver, compare, price, remove_minimum}
      level budget satisfied expand initial =
  let
    exception Yield of searchBudget.kind * searchBudget.usage
    val root = clasetGoal.set_level 0 initial
    val state =
      ref (Ready
        {heap = searchHeap.add root (searchHeap.empty compare),
         seen = none_expanded, count = 0})

    fun admit kind =
      searchBudget.charge budget kind
      handle searchBudget.LimitReached (limited, usage) =>
        raise Yield (limited, usage)

    fun advance () =
      let
        fun loop () =
          case !state of
              Done => StepExhausted
            | Answers {results = [], heap, seen, count} =>
                (state := Ready
                   {heap = heap, seen = seen, count = count};
                 loop ())
            | Answers
                {results = answer :: rest, heap, seen, count} =>
                (state := Answers
                   {results = rest, heap = heap,
                    seen = seen, count = count};
                 StepResult answer)
            | Ready {heap, seen, count} =>
                if searchHeap.is_empty heap then
                  (state := Done;
                   last_node_count () := count;
                   traceUtil.trace level 1
                     (fn () => driver ^ " search exhausted");
                   StepExhausted)
                else
                  let
                    val _ = admit searchBudget.Candidate
                    val (current, remaining) = remove_minimum heap
                    val form = clasetGoal.form current
                  in
                    if was_expanded seen form (price current) then
                      (traceUtil.trace level 2
                         (fn () =>
                           driver ^
                           " dropped a state it has already expanded");
                       state := Ready
                         {heap = remaining, seen = seen, count = count};
                       loop ())
                    else if satisfied current then
                      (state := Answers
                         {results = [current], heap = remaining,
                          seen = seen, count = count};
                       loop ())
                    else
                      (state := Selected
                         {current = current, form = form,
                          remaining = remaining, seen = seen,
                          count = count};
                       loop ())
                  end
            | Selected {current, form, remaining, seen, count} =>
                let
                  val _ = admit searchBudget.Application
                  val _ = last_node_count () := count + 1
                  val _ = expansion_trace level driver (count + 1) current
                  val cursor =
                    seq.map (note_transition current) (expand current)
                in
                  state := Scanning
                    {cursor = cursor, reversed = [],
                     remaining = remaining,
                     seen = Redblackmap.insert (seen, form, price current),
                     count = count + 1, paid = false};
                  loop ()
                end
            | Scanning {cursor, reversed, remaining, seen, count, paid} =>
                let
                  (* A pull cut off inside [cursor] has been paid for:
                     its retry must not charge again. *)
                  val _ =
                    if paid then ()
                    else
                      (admit searchBudget.Candidate;
                       state := Scanning
                         {cursor = cursor, reversed = reversed,
                          remaining = remaining, seen = seen,
                          count = count, paid = true})
                in
                  case seq.cases cursor of
                      SOME (child, rest) =>
                        (state := Scanning
                           {cursor = rest, reversed = child :: reversed,
                            remaining = remaining, seen = seen,
                            count = count, paid = false};
                         loop ())
                    | NONE =>
                        let
                          val (solutions, pending) =
                            split_satisfied satisfied (rev reversed)
                        in
                          if null solutions then
                            state := Ready
                              {heap = add_nodes pending remaining,
                               seen = seen, count = count}
                          else
                            state := Answers
                              {results = solutions,
                               heap = add_nodes pending remaining,
                               seen = seen, count = count};
                          loop ()
                        end
                end
      in
        loop ()
        handle Yield (kind, usage) => StepYielded (kind, usage)
             | searchBudget.LimitReached (kind, usage) =>
                 StepYielded (kind, usage)
             | exn => (state := Done; raise exn)
      end
  in
    FrontierSession advance
  end

val new_best_session =
  new_frontier_session
    {driver = "best-first", compare = clasetGoal.compare, price = Lib.K 0,
     remove_minimum = best_minimum}

fun resume_frontier
      (session as FrontierSession advance) =
  case advance () of
      StepResult node => FrontierResult {node = node, session = session}
    | StepExhausted => FrontierExhausted
    | StepYielded (kind, usage) =>
        FrontierYielded
          {kind = kind, usage = usage, session = session}

(* The search at a bound is that of [leading_search]: with none of the loose
   steps, with one of them on the way to each goal, and with everything.  A
   bounded search has no memory of its states, so what is left out by a
   search that ends could make it go on for ever.  The one with a loose step
   ends at a bound after twice [first_bound] of work, or [loose_share] times
   the work it did before it came to the first of them.  Those of the whole
   tree together end after [left_out_bound], or [left_out_share] times less
   than the others have done.

   The search without loose steps takes them too once it has done
   [left_out_bound]: the next one would do all its work again before it got
   as far.  If that spends its allowance, the next one follows, unless
   nothing had been left out until then, and after it the search without
   loose steps in full. *)
val loose_share = 3

exception LeftOutSpent

type receipt =
  {mark : unit -> Arbnum.num option, replay : Arbnum.num -> unit}

fun depth_schedule {defer_orders} bounded initial =
  let
    val left_out = ref false
    val loose_left_out = ref false
    val loose_taken = ref false
    (* Shared failures can stand for more work than a machine int. *)
    val before_loose = ref Arbnum.zero
    val spent = ref Arbnum.zero
    fun mark () =
      if !left_out orelse !loose_taken then NONE else SOME (!spent)
    fun replay cost = spent := Arbnum.+ (!spent, cost)
    val leading = ref 0
    val whole = ref 0
    fun leave_out () = (left_out := true; true)
    fun orders () = defer_orders andalso leave_out ()
    fun leave_out_loose _ = (loose_left_out := true; leave_out ())
    fun take_one steps =
      if steps > 0 then leave_out ()
      else
        (if !loose_taken then ()
         else (loose_taken := true; before_loose := !spent);
         false)
    fun add total node =
      total := !total + step_work + clasetGoal.formula_size node
    fun lead node =
      (replay (Arbnum.fromInt (step_work + clasetGoal.formula_size node));
       if !left_out then add leading node else ())
    fun lead_with_loose node =
      if Arbnum.> (!spent, Arbnum.fromInt (2 * first_bound)) andalso
         (not (!loose_taken) orelse
          Arbnum.> (!spent,
                    Arbnum.* (Arbnum.fromInt loose_share, !before_loose)))
      then raise LeftOutSpent
      else lead node
    fun leading_with loose count bound =
      seq.delay
        (fn () =>
          (spent := Arbnum.zero;
           loose_taken := false;
           bounded (SOME {mark = mark, replay = replay}) count bound
             (clasetGoal.leaving_out
                {orders = orders, loose = loose, loose_steps = 1}
                initial)))
    (* What [results] finds before its allowance is spent, then
       [others ()]. *)
    fun then_others others results =
      seq.delay
        (fn () =>
          (case seq.cases results of
               NONE => seq.empty
             | SOME (result, rest) =>
                 seq.cons result (then_others others rest))
          handle LeftOutSpent => others ())
    fun without_loose_steps bound =
      leading_with leave_out_loose lead bound
    fun with_a_loose_step bound =
      then_others (fn () => without_loose_steps bound)
        (leading_with take_one lead_with_loose bound)
    fun at_first bound =
      let
        fun loose steps =
          if Arbnum.< (!spent, Arbnum.fromInt left_out_bound) then
            leave_out_loose steps
          else take_one steps
        fun count node =
          if !loose_taken then lead_with_loose node else lead node
      in
        then_others
          (fn () =>
            if !loose_left_out then with_a_loose_step bound
            else without_loose_steps bound)
          (seq.append (leading_with loose count bound)
             (seq.delay
                (fn () =>
                  if !loose_left_out then with_a_loose_step bound
                  else seq.empty)))
      end
    fun with_everything bound =
      let
        fun count node =
          if !whole > Int.max (left_out_bound, !leading div left_out_share)
          then raise LeftOutSpent
          else add whole node
      in
        then_others (fn () => seq.empty)
          (bounded NONE count bound
             (clasetGoal.leaving_out clasetGoal.leaving_nothing initial))
      end
    fun search bound =
      (left_out := false; loose_left_out := false;
       seq.append (at_first bound)
         (seq.delay
            (fn () =>
              if !left_out then with_everything bound else seq.empty)))
  in
    search
  end

(* AUTO supplies its own bounds. Only loose steps wait, not alternative
   orders of the same steps. *)
fun AUTO_DEPTH bounded bound initial =
  depth_schedule {defer_orders = false} (K bounded) initial bound

fun DEEPEN_SHARED extra level (increment, limit) bounded start initial =
  let
    val search = depth_schedule {defer_orders = true} bounded initial
    val _ =
      if increment > 0 then ()
      else
        raise mk_HOL_ERR "clasetSearch" "DEEPEN"
          "the increment must be positive"

    fun deepen bound =
      seq.delay
        (fn () =>
          if List.null (clasetGoal.goals initial) then seq.empty
          else if bound > limit then
            (traceUtil.trace level 1
               (fn () =>
                 "deepening exhausted at bound " ^ Int.toString limit);
             seq.empty)
          else
            let
              val _ =
                traceUtil.trace level 2
                  (fn () => "trying depth bound " ^ Int.toString bound)
            in
              case seq.cases (search bound) of
                  NONE =>
                    let val rest = deepen (bound + increment) in
                      if bound = start then seq.append extra rest else rest
                    end
                | SOME (result, rest) => seq.cons result rest
            end)
  in
    deepen start
  end

fun DEEPEN_BESIDE extra level bounds bounded =
  DEEPEN_SHARED extra level bounds (K bounded)
val DEEPEN = DEEPEN_BESIDE seq.empty

end
