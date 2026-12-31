structure clasetGoal :> clasetGoal =
struct

open Abbrev HolKernel boolSyntax

type store = clasetMeta.store
type meta = clasetMeta.meta
type tymeta = clasetMeta.tymeta

type cgoal = {params : term list, asl : term list, w : term}
type replay_script = clasetReplay.script
type spellings = {conclusion : term list, assumptions : term list list}
type wrapper_input =
  {frees : term HOLset.set, types : hol_type list, needs_record : bool}

(* What [embeds] reads of a term.  [size] is its [term_size], and [marks]
   has a bit for abstractions, one for unknowns and one for bound variables
   in it, and one of 27 for the name of each constant and other variable.
   A term embeds only in one that is no smaller and has all its bits. *)
datatype shape = Shape of {size : int, marks : word, form : form}
and form =
    Combination of shape * shape
  | Abstraction of shape
  | Constant of {Name : string, Thy : string}
  | Variable of term
  | Unknown
  | Bound

(* What [grows_over] reads of a state: the number of goals under each list
   of assumptions, and each goal's assumptions with its conclusion.  A
   search compares a state with every ancestor and later with every state
   below it, so this is worked out once, when first asked for.  The first
   part settles most comparisons, and the second is long. *)
type posed =
  {assumptions : (term list, int) Redblackmap.dict,
   goals :
     (term list * shape Portable.HOLSusp.susp) list Portable.HOLSusp.susp}

(* A goal as it reads in a store: its assumptions and conclusion normalized,
   and what is asked of these, each worked out when first asked for. *)
type reading =
  {formulas : goal, size : int Portable.HOLSusp.susp,
   input : wrapper_input Portable.HOLSusp.susp}

type leaving =
  {orders : unit -> bool, loose : int -> bool, loose_steps : int}

type packing =
  {pending : (int * (term * thm * bool * term option)) list,
   once : thm list Termtab.table, inert : thm list Termtab.table,
   returned : (term * thm * term * (store * goal) option ref) option}

datatype node =
  Node of {goals : cgoal list,
           goal_count : int,
           store : store,
           replay : replay_script,
           size :
             {total : int, parameters : int,
              posed : posed Portable.HOLSusp.susp} option ref,
           level : int,
           paths : int list list,
           (* For each goal, the claset whose safe rules had no step at
              it, and how the goal read then ([is_safe_done]).  Every node
              that keeps the goal shares the entry. The flag says that a
              loose step was withheld at this goal, so a detour must try
              the rules again. *)
           safe_done :
             (bool * (clasetLib.claset * goal * term list) option) ref list,
           (* For each goal, the names it has introduced that no assumption
              mentions, those it was handed over with, and, once a search
              was offered the rules opened at them ([opened_offered]), its
              conclusion and assumptions then and whether it was split or
              introduced a name since; and how many loose steps led to it,
              and the unknowns they were about ([loose_taken]). *)
           untouched :
             {handed_over : term list, params : term list,
              packing : (clasetLib.claset * store * packing) option,
              loose : {steps : int, unknowns : term list},
              offered :
                {conclusion : term, assumptions : term list,
                 divided : bool} option} list,
           avoids : term HOLset.set,
           rendering : term option ref,
           (* For each goal, how it reads, once that was asked for.  A step
              replaces one goal of many, so every node that keeps the goal
              shares the entry, unless a binding since changes it
              ([kept_readings]). *)
           readings : reading option ref list,
           (* The lookup spellings are a pure function of the node's goals
              and store, and every rule query of an expansion asks for
              them. *)
           spellings : spellings Inttab.table ref,
           written_forms : spellings Inttab.table ref,
           (* [undetermined_metas], a pure function of them too, asked for
              at every goal an expansion tries. *)
           undetermined : meta list option ref,
           (* The spellings of each formula, shared by every node a search
              derives from one root.  A step replaces one goal and keeps
              the rest, and a goal keeps most of its assumptions, so most
              formulas of a new node have been spelt before. *)
           forms : (term * term list) Termtab.table ref,
           (* Which formulas hold a tupled redex, shared alike: the
              builtin steps ask at every expansion, and most formulas of
              a node were asked about in an ancestor. *)
           redexes : bool Termtab.table ref,
           (* The rules tried, shared alike ([note_attempt]). *)
           tried : int ref,
           (* For each goal, the atoms its safe steps reduced at a pair, as
              they stood ([split_redexes]); empty where no goal has
              any. *)
           written : term list list,
           (* Whether the steps are those of a search ([for_search]), and
              then what says if steps may be left out ([leaving_out]). *)
           search : leaving option,
           context : term list}

val norm_term = clasetMeta.norm_beta

val term_size = HolKernel.term_size
fun goal_size (asl, w) =
  List.foldl (fn (asm, sum) => term_size asm + sum) (term_size w) asl

(* A state's size is that of the proof state Isabelle holds for it, as
   best-first search weighs it (size_of_thm): a parameter is a binder
   [!!x], a constant and an abstraction, so two.  Counted only through
   its formulas, a goal that takes on a parameter at every step -- an
   unknown applied to the parameters, met by allI -- stays the same size,
   and best-first search follows it for ever.  Isabelle repeats the
   binders in every subgoal; here a state counts each parameter once,
   however many goals share it.  Only the order of the search differs: a
   rule that splits a goal takes on no parameter, and charging it for
   those the goal has already puts the split after every other step on a
   goal with many of them. *)
val parameter_size = 2

(* Most goals of a state have one list of parameters. *)
fun parameter_count goals =
  let
    fun add ({params, ...} : cgoal, (previous, found)) =
      if Portable.pointer_eq (params, previous) then (previous, found)
      else (params, HOLset.addList (found, params))
  in
    HOLset.numItems (#2 (List.foldl add ([], Term.empty_tmset) goals))
  end

fun marked_types terms =
  List.filter clasetMeta.is_tymeta
    (List.concat (map type_vars_in_term terms))

fun input_of (asl, w) : wrapper_input =
  let
    val terms = w :: asl
    val frees = FVLset terms
    val types = marked_types terms
  in
    {frees = frees, types = types,
     needs_record =
       not (null types) orelse
       Option.isSome (HOLset.find clasetMeta.is_meta frees)}
  end

fun read store ({asl, w, ...} : cgoal) : reading =
  let
    fun normalized tm =
      let val tm' = norm_term store tm
      in
        if Portable.pointer_eq (tm, tm') then Lib.SAME else Lib.DIFF tm'
      end
    val asl' =
      case Lib.delta_map normalized asl of
          Lib.SAME => asl
        | Lib.DIFF changed => changed
    val formulas = (asl', norm_term store w)
  in
    {formulas = formulas,
     size = Portable.HOLSusp.delay (fn () => goal_size formulas),
     input = Portable.HOLSusp.delay (fn () => input_of formulas)}
  end

fun not_read goals = map (fn _ => ref NONE) goals

(* When the store is extended, a normalized goal reads the same while
   none of its remaining unknowns receives a binding. Switching to a
   different branch can also change the bindings already read. *)
fun kept_readings new readings =
  let
    fun bound meta = Option.isSome (clasetMeta.term_residue new meta)
    fun bound_type ty = Option.isSome (clasetMeta.type_residue new ty)
    fun keeps ({input, ...} : reading) =
      let val {frees, types, needs_record} = Portable.HOLSusp.force input
      in
        not needs_record orelse
        not (List.exists bound_type types) andalso
        not (Option.isSome (HOLset.find bound frees))
      end
    fun kept entry =
      case !entry of
          SOME reading => if keeps reading then entry else ref NONE
        | NONE => ref NONE
  in
    map kept readings
  end

fun cgoal_terms ({params, asl, w} : cgoal) = params @ (w :: asl)

fun avoid_goals goals avoids =
  Term.FVL (List.concat (map cgoal_terms goals)) avoids

(* The assumptions of the child that its parent does not have. *)
fun new_assumptions parent child =
  if Portable.pointer_eq (parent, child) then []
  else
    case (parent, child) of
        (_, []) => []
      | ([], _) => child
      | (old :: old_tail, asm :: tail) =>
          if Portable.pointer_eq (old_tail, child) then []
          else if Portable.pointer_eq (old, asm) then
            new_assumptions old_tail tail
          else asm :: new_assumptions parent tail

fun register_eigens [] store = SOME store
  | register_eigens (param :: rest) store =
      if clasetMeta.is_eigen store param then register_eigens rest store
      else
        case clasetMeta.register_eigen param store of
            NONE => NONE
          | SOME next => register_eigens rest next

fun register_params (goals : cgoal list) store =
  case register_eigens (List.concat (map #params goals)) store of
      SOME store' => store'
    | NONE =>
        raise mk_HOL_ERR "clasetGoal" "make_node"
          "a goal parameter is not a fresh variable"

fun register_fresh bound avoids store =
  let
    fun attempt names =
      let
        val fresh = variant names bound
      in
        if clasetMeta.is_meta fresh then
          raise mk_HOL_ERR "clasetGoal" "register_fresh"
            "a binder uses the reserved metavariable prefix"
        else
          case clasetMeta.register_eigen fresh store of
              SOME store' => (fresh, store')
            | NONE => attempt (fresh :: names)
      end
  in
    attempt (HOLset.listItems avoids)
  end

fun make_node (forms, redexes, tried, search, context) goals goal_count store
              replay level paths safe_done readings untouched written avoids =
  Node {goals = goals, goal_count = goal_count, store = store, replay = replay,
        size = ref NONE, level = level, paths = paths,
        safe_done = safe_done, untouched = untouched, avoids = avoids,
        rendering = ref NONE, readings = readings,
        spellings = ref Inttab.empty, written_forms = ref Inttab.empty,
        undetermined = ref NONE, forms = forms, redexes = redexes,
        tried = tried, written = written, search = search, context = context}

fun note_attempt (Node {tried, ...}) = tried := !tried + 1
fun attempts (Node {tried, ...}) = !tried

fun not_safe_done goals = map (fn _ => ref (false, NONE)) goals

(* The variables that no assumption added to the goal mentions. *)
fun unmentioned added variables =
  if null added then variables
  else
    List.filter
      (fn variable => not (List.exists (Term.free_in variable) added))
      variables

fun root_paths goals =
  let
    fun enumerate _ [] = []
      | enumerate index (_ :: rest) =
          [index] :: enumerate (index + 1) rest
  in
    enumerate 0 goals
  end

(* The engine works on reduced terms: a redex left in a goal would hide
   it from every step.  [clasetNorm.goal_reduce_conv] is the reduction an
   instantiated rule gets, without eta, which is what lets a rule and a
   goal position meet.  A result is carried back to the form the caller
   posed by [clasetNorm.align_goal]. *)
fun reduced term = rhs (concl (clasetNorm.goal_reduce_conv term))

fun create_avoiding fixed handed_over context {goals, store, level} =
  let val count = length goals
  in
    make_node (ref Termtab.empty, ref Termtab.empty, ref 0, NONE, context)
      goals count (register_params goals store) (clasetReplay.empty count)
      level
      (root_paths goals) (not_safe_done goals) (not_read goals)
      (map
         (fn {params, asl, ...} : cgoal =>
            {handed_over = unmentioned asl handed_over,
             params = unmentioned asl params,
             packing = NONE, loose = {steps = 0, unknowns = []},
             offered = NONE}) goals) []
      (avoid_goals goals (HOLset.addList (Term.empty_tmset, fixed)))
  end

(* The hypotheses of the invocation's theorems ([clasetLib.
   assumed_hypotheses]) hold throughout the search, and the parameters it
   makes avoid the variables they fix. *)
fun assumed_in ctxt = Context.Data.get clasetLib.assumed_hypotheses ctxt

fun create_assuming assumed names context =
  create_avoiding (free_varsl assumed) names
    (Lib.op_union aconv context (map reduced assumed))

fun create ctxt = create_assuming (assumed_in ctxt) [] []

fun from_goal_with assumed names_of (asl, w) =
  let
    val reduced_asl = map reduced asl
    val reduced_w = reduced w
  in
    create_assuming assumed (names_of reduced_w) reduced_asl
      {goals = [{params = [], asl = reduced_asl, w = reduced_w}],
       store = clasetMeta.empty, level = 0}
  end

fun from_goal goal = from_goal_with [] (fn _ => []) goal

fun from_goal_in ctxt =
  let
    val assumed = assumed_in ctxt
    fun introduced w =
      case Context.Data.get clasetLib.posed_names ctxt of
          NONE => []
        | SOME posed =>
            List.filter
              (fn name =>
                 not (clasetMeta.is_meta name) andalso
                 not (HOLset.member (Portable.HOLSusp.force posed, name)))
              (free_vars w)
  in
    from_goal_with assumed (unmentioned assumed o introduced)
  end

fun goals (Node {goals, ...}) = goals
fun goal_count (Node {goal_count, ...}) = goal_count
fun child_count parent child =
  Int.max (0, goal_count child - goal_count parent + 1)
fun store (Node {store, ...}) = store
fun replay (Node {replay, ...}) = replay
fun replay_length node = clasetReplay.length (replay node)
fun level (Node {level, ...}) = level
fun context (Node {context, ...}) = context
fun goal_paths (Node {paths, ...}) = paths

val abstraction_mark : word = 0w1
val unknown_mark : word = 0w2
val bound_mark : word = 0w4
fun name_mark name =
  Word.<< (0w8, Word.fromInt (Lib.hash 27 name (0, 0)))

fun shape_of term =
  let
    fun leaf marks form = Shape {size = 1, marks = marks, form = form}
    fun visit bound term =
      case dest_term term of
          COMB (operator, operand) =>
            let
              val f as Shape {size, marks, ...} = visit bound operator
              val x as Shape {size = size', marks = marks', ...} =
                visit bound operand
            in
              Shape {size = size + size' + 1,
                     marks = Word.orb (marks, marks'),
                     form = Combination (f, x)}
            end
        | LAMB (variable, body) =>
            let
              val b as Shape {size, marks, ...} =
                visit (variable :: bound) body
            in
              Shape {size = size + 1,
                     marks = Word.orb (marks, abstraction_mark),
                     form = Abstraction b}
            end
        | CONST {Name, Thy, ...} =>
            leaf (name_mark Name) (Constant {Name = Name, Thy = Thy})
        | VAR (name, _) =>
            if List.exists (term_eq term) bound then leaf bound_mark Bound
            else if clasetMeta.is_meta term then leaf unknown_mark Unknown
            else leaf (name_mark name) (Variable term)
  in
    visit [] term
  end

fun compare_assumptions (left, right) =
  if Portable.pointer_eq (left, right) then EQUAL
  else Lib.list_compare Term.compare (left, right)

fun nth1 function_name =
  clasetNorm.nth1 ("clasetGoal", function_name)

fun goal_at (Node {goals, ...}) pos = nth1 "goal_at" goals pos

fun entry_reading store (goal, entry) =
  case !entry of
      SOME reading => reading
    | NONE =>
        let
          val reading = read store goal
          val _ = entry := SOME reading
        in
          reading
        end

fun reading_at (node as Node {store, readings, ...}) pos =
  entry_reading store (goal_at node pos, nth1 "reading_at" readings pos)

fun all_readings (Node {goals, store, readings, ...}) =
  ListPair.map (entry_reading store) (goals, readings)

(* Unbound engine metavariables survive normalization as their marked
   frees.  HOL4 tactics consequently see rigid variables, not holes. *)
fun render node pos = #formulas (reading_at node pos)

fun input_at node pos = Portable.HOLSusp.force (#input (reading_at node pos))

fun render_goals node = map #formulas (all_readings node)

fun pose goals : posed =
  let
    fun count ((asl, _), counts) =
      Redblackmap.update (counts, asl, fn NONE => 1 | SOME n => n + 1)
    fun pose_goal (asl, w) =
      (asl, Portable.HOLSusp.delay (fn () => shape_of w))
  in
    {assumptions =
       List.foldl count (Redblackmap.mkDict compare_assumptions) goals,
     goals = Portable.HOLSusp.delay (fn () => map pose_goal goals)}
  end

fun sized (node as Node {size, goals, ...}) =
  case !size of
      SOME computed => computed
    | NONE =>
        let
          fun add ({size, ...} : reading, total) =
            Portable.HOLSusp.force size + total
          val computed =
            {total = List.foldl add 0 (all_readings node),
             parameters = parameter_count goals,
             posed =
               Portable.HOLSusp.delay (fn () => pose (render_goals node))}
          val _ = size := SOME computed
        in
          computed
        end

fun posed node = Portable.HOLSusp.force (#posed (sized node))

fun size node =
  let val {total, parameters, ...} = sized node
  in total + parameter_size * parameters end

fun formula_size node = #total (sized node)
fun avoids (Node {avoids, ...}) = avoids

fun fresh_eigen node bound =
  register_fresh bound (avoids node) (store node)

fun with_store retain store'
  (node as Node {goals, goal_count, store, replay, level, paths, safe_done,
                 readings, untouched, avoids, forms, redexes, tried, written,
                 search, context, ...}) =
  if Portable.pointer_eq (store, store') then node
  else
    make_node (forms, redexes, tried, search, context) goals goal_count
      (register_params goals store') replay level paths safe_done
      (if clasetMeta.shares_bindings store store' then readings
       else if retain then kept_readings store' readings
       else not_read goals)
      untouched written avoids

val set_store = with_store false
val extend_store = with_store true

fun set_level level'
  (Node {goals, goal_count, store, replay, size, paths, safe_done, untouched,
         avoids, rendering, readings, spellings, written_forms, undetermined,
         forms, redexes, tried, written, search, context, ...}) =
  (* Goals and store are unchanged, so their cached derivatives remain
     valid. *)
  Node {goals = goals, goal_count = goal_count, store = store, replay = replay,
        size = size, level = level', paths = paths, safe_done = safe_done,
        untouched = untouched, avoids = avoids,
        rendering = rendering, readings = readings,
        spellings = spellings, written_forms = written_forms,
        undetermined = undetermined, forms = forms,
        redexes = redexes, tried = tried, written = written, search = search,
        context = context}

fun record_step record
  (Node {goals, goal_count, store, replay, size, level, paths, safe_done,
         untouched, avoids, rendering, readings, spellings, written_forms,
         undetermined, forms, redexes, tried, written, search, context}) =
  Node
    {goals = goals, goal_count = goal_count, store = store,
     replay = clasetReplay.append replay record, size = size,
     level = level, paths = paths, safe_done = safe_done,
     untouched = untouched, avoids = avoids,
     rendering = rendering, readings = readings, spellings = spellings,
     written_forms = written_forms,
     undetermined = undetermined, forms = forms, redexes = redexes,
     tried = tried, written = written, search = search, context = context}

val leaving_nothing : leaving =
  {orders = fn () => false, loose = fn _ => false, loose_steps = 0}

(* Only a node without bookkeeping of its own yet is made one for a
   search. *)
fun for_search
  (Node {goals, goal_count, store, replay, level, paths, safe_done, readings,
         untouched, avoids, forms, redexes, tried, written, context, ...}) =
  make_node (forms, redexes, tried, SOME leaving_nothing, context) goals
    goal_count store replay level paths safe_done readings untouched written
    avoids

fun is_search (Node {search, ...}) = Option.isSome search

fun with_omissions misses leaving
  (node as Node {goals, goal_count, store, replay, level, paths, readings,
                 untouched, avoids, forms, redexes, tried, written, search,
                 context, safe_done, rendering, undetermined, ...}) =
  case search of
      NONE => node
    | SOME _ =>
        (* Omissions affect safe misses, not the state key or its metas. *)
        Node {goals = goals, goal_count = goal_count, store = store,
              replay = replay, size = ref NONE, level = level, paths = paths,
              safe_done = misses safe_done, untouched = untouched,
              avoids = avoids, rendering = rendering, readings = readings,
              spellings = ref Inttab.empty, written_forms = ref Inttab.empty,
              undetermined = undetermined, forms = forms, redexes = redexes,
              tried = tried, written = written, search = SOME leaving,
              context = context}

val leaving_out = with_omissions not_safe_done

(* A detour takes up the steps left out by its source. Carry across a
   safe miss only where no loose step was withheld. The other omissions
   (orders of the remaining goals) are outside the safe cascade. Give
   the detour its own cells so later misses cannot flow back. *)
fun for_detour node =
  let
    fun copy cell =
      case !cell of
          (false, answer) => ref (false, answer)
        | (true, _) => ref (false, NONE)
  in with_omissions (map copy) leaving_nothing node end

fun may_leave_out (Node {search = SOME {orders, ...}, ...}) = orders ()
  | may_leave_out _ = false

fun safe_done_at (Node {safe_done, ...}) pos =
  nth1 "safe_done_at" safe_done pos

fun delete_nth function_name pos values =
  clasetNorm.delete_nth ("clasetGoal", function_name) values pos

fun splice1 function_name =
  clasetNorm.splice_nth ("clasetGoal", function_name)

fun child_paths parent count =
  if count = 1 then [parent]
  else
    let
      fun enumerate index =
        if index = count then []
        else (parent @ [index]) :: enumerate (index + 1)
    in
      enumerate 0
    end

fun replace_goal
      (node as Node {safe_done, readings, untouched, forms, redexes, tried,
                     written, search, context, ...})
      {pos, children, store = store'} =
  let
    val old_goals = goals node
    val {params = old_params, asl = old_asl, w = old_w} = goal_at node pos
    val old_paths = goal_paths node
    val inherited_path = nth1 "replace_goal" old_paths pos
    val children_count = length children
    val goals' = splice1 "replace_goal" old_goals pos children
    val paths' = splice1 "replace_goal" old_paths pos
      (child_paths inherited_path children_count)
    val safe_done' = splice1 "replace_goal" safe_done pos
      (not_safe_done children)
    val readings' =
      if clasetMeta.shares_bindings (store node) store' then
        splice1 "replace_goal" readings pos (not_read children)
      else not_read goals'
    val added =
      map (fn {asl, ...} : cgoal => new_assumptions old_asl asl) children
    val {handed_over, params = old_untouched, loose, offered, ...} =
      nth1 "replace_goal" untouched pos
    val split =
      isSome offered andalso
      length
        (List.filter (fn ({w, ...} : cgoal) => aconv w old_w) children) > 1
    fun child_untouched ({params, w, ...} : cgoal, added) =
      {handed_over = unmentioned added handed_over,
       params =
         unmentioned added
           (old_untouched @ List.drop (params, length old_params)),
       packing = NONE, loose = loose,
       offered =
         case offered of
             NONE => NONE
           | SOME {conclusion, assumptions, divided} =>
               if aconv w old_w then
                 SOME {conclusion = conclusion, assumptions = assumptions,
                       divided =
                         divided orelse split orelse
                         length params > length old_params}
               else NONE}
    val untouched' = splice1 "replace_goal" untouched pos
      (ListPair.map child_untouched (children, added))
    val written' =
      if null written then []
      else
        splice1 "replace_goal" written pos
          (List.tabulate
             (children_count, fn _ => nth1 "replace_goal" written pos))
    val count' = goal_count node - 1 + children_count
    (* The shared store already owns every inherited goal parameter. *)
    val register =
      if Portable.pointer_eq (store node, store') then children else goals'
    (* The parent's assumptions already contributed their free variables. *)
    fun avoid ({params, w, ...} : cgoal, added, found) =
      Term.FVL added (Term.FVL [w] (Term.FVL params found))
    val avoids' = ListPair.foldl avoid (avoids node) (children, added)
  in
    make_node (forms, redexes, tried, search, context) goals' count'
      (register_params register store')
      (replay node) (level node) paths' safe_done' readings' untouched'
      written' avoids'
  end

fun cons_assumption asm ({params, asl, w} : cgoal) =
  {params = params, asl = asm :: asl, w = w}

fun cons_assumptions assumptions cgoal =
  List.foldl (fn (asm, child) => cons_assumption asm child)
    cgoal assumptions

fun delete_assumption pos ({params, asl, w} : cgoal) =
  {params = params, asl = delete_nth "delete_assumption" pos asl, w = w}

fun append_fresh params [] = params
  | append_fresh params reversed = params @ List.rev reversed

(* Every premise contributes to freshness, but none need scanning unless
   a child actually introduces a parameter. *)
fun premise_avoids premises initial_avoids NONE =
      Term.FVL premises initial_avoids
  | premise_avoids _ _ (SOME avoids) = avoids

fun children_from initial_avoids
  {parent, premises, consumed, store} =
  let
    val parent' =
      case consumed of
        NONE => parent
      | SOME pos => delete_assumption pos parent
    val normalized = map (norm_term store) premises

    fun freshen_bound (bound, (previous, subst, reversed, current_store)) =
      let
        val avoids = premise_avoids normalized initial_avoids previous
        val (fresh, next_store) =
          register_fresh bound avoids current_store
      in
        (SOME (HOLset.add (avoids, fresh)),
         {redex = bound, residue = fresh} :: subst,
         fresh :: reversed, next_store)
      end

    fun make_child (premise, (rev_children, avoids, current_store)) =
      let
        val (bounds, body) = strip_forall premise
        val (avoids', subst, fresh, next_store) =
          List.foldl freshen_bound (avoids, [], [], current_store) bounds
        val body' = Term.subst subst body
        val (antecedents, conclusion) = strip_imp_only body'
        val base =
          {params = append_fresh (#params parent') fresh,
           asl = #asl parent', w = conclusion}
        val child = cons_assumptions antecedents base
      in
        (child :: rev_children, avoids', next_store)
      end

    val (rev_children, _, final_store) =
      List.foldl make_child ([], NONE, store) normalized
  in
    (List.rev rev_children, final_store)
  end

fun children node {pos, premises, consumed} =
  children_from (avoids node)
    {parent = goal_at node pos, premises = premises,
     consumed = consumed, store = store node}

fun encode_list values =
  List.foldr
    (fn (value, rest) => mk_disj (mk_conj (T, value), rest))
    F values

fun written_at (Node {written, ...}) pos =
  if null written then [] else nth1 "written_at" written pos

(* The atoms as they stood decide which rules a goal meets
   ([written_spellings]), so goals apart in them are not one. *)
fun canonical_cgoal live_only node index ({params, ...} : cgoal) =
  let
    val normalize = norm_term (store node)
    val params' = map normalize params
    val (asl, w) = render node (index + 1)
    val shown = mk_conj (encode_list asl, mk_conj (T, w))
    val body =
      case written_at node (index + 1) of
          [] => shown
        | atoms => mk_conj (encode_list (map normalize atoms), shown)
    val binders =
      if live_only andalso not (null params') then
        let val used = FVLset [body]
        in List.filter (fn v => HOLset.member (used, v)) params' end
      else params'
  in
    list_mk_forall (binders, body)
  end

fun open_goal_key node pos =
  canonical_cgoal true node (pos - 1) (goal_at node pos)

fun canonical_rendering
      (node as Node {rendering, ...}) =
  case !rendering of
      SOME cached => cached
    | NONE =>
        let
          val computed =
            encode_list (Lib.mapi (canonical_cgoal false node) (goals node))
          val _ = rendering := SOME computed
        in
          computed
        end

fun equal (left, right) =
  goal_count left = goal_count right andalso size left = size right andalso
  aconv (canonical_rendering left) (canonical_rendering right)

fun compare (left, right) =
  case Int.compare (size left, size right) of
    EQUAL =>
      Term.compare (canonical_rendering left, canonical_rendering right)
  | order => order

(* [numbered]: the goals with their unknowns numbered, and those unknowns.
   [freedom]: which parameters of the goals are the same, and which of
   them each unknown may still be, by their numbers.  Most forms differ in
   [size], so the others are worked out when two of one size meet. *)
type form =
  {size : int, numbered : (term * term list) Portable.HOLSusp.susp,
   freedom : int list list Portable.HOLSusp.susp}

fun form node : form =
  let
    (* Opening a universal again may add a parameter and leave the old
       one unused. Such a binder does not distinguish frontier states,
       unless an unknown can still take it as a value. Keep the actual
       size, including all binders, for scheduling the search. *)
    fun number_goals () =
      let val all = clasetMeta.numbered (canonical_rendering node)
      in
        if null (#2 all) andalso #parameters (sized node) > 0 then
          (encode_list (Lib.mapi (canonical_cgoal true node) (goals node)), [])
        else all
      end
    val numbered = Portable.HOLSusp.delay number_goals
    fun freedom () =
      case Portable.HOLSusp.force numbered of
          (_, []) => []
        | (_, metas) =>
            let
              val store = store node
              val params =
                map (norm_term store) (List.concat (map #params (goals node)))
              val distinct = Lib.op_mk_set Term.term_eq params
              fun number param = Lib.index (Term.term_eq param) params
              val may_be = clasetMeta.may_be store
              fun admitted meta =
                map number (List.filter (may_be meta) distinct)
            in
              map number params :: map admitted metas
            end
  in
    {size = formula_size node, numbered = numbered,
     freedom = Portable.HOLSusp.delay freedom}
  end

fun compare_form (left : form, right : form) =
  let
    val force = Portable.HOLSusp.force
    fun compare_goals () =
      Term.compare (fst (force (#numbered left)),
                    fst (force (#numbered right)))
    fun compare_freedom () =
      Lib.list_compare (Lib.list_compare Int.compare)
        (force (#freedom left), force (#freedom right))
  in
    case Int.compare (#size left, #size right) of
        EQUAL =>
          (case compare_goals () of
               EQUAL => compare_freedom ()
             | order => order)
      | order => order
  end

fun untouched_names (Node {untouched, ...}) pos =
  let
    val {handed_over, params, ...} =
      nth1 "untouched_names" untouched pos
  in
    {handed_over = handed_over, params = params}
  end

datatype offer =
    EveryRule
  | Rules of {divided : bool, extended : bool}

fun opened_offer (node as Node {untouched, ...}) pos =
  case #offered (nth1 "opened_offer" untouched pos) of
      NONE => EveryRule
    | SOME {conclusion, assumptions, divided} =>
        if not (aconv conclusion (#2 (render node pos))) then EveryRule
        else
          Rules
            {divided = divided,
             extended =
               not (null (op_set_diff aconv (#asl (goal_at node pos))
                            assumptions))}

(* What is noted of the names and steps on the way to a goal is no part of
   the goal, so the node keeps what was computed of its goals. *)
fun noting note
  (Node {goals, goal_count, store, replay, size, level, paths, safe_done,
         untouched, avoids, rendering, readings, spellings, written_forms,
         undetermined, forms, redexes, tried, search, written, context}) pos =
  Node
    {goals = goals, goal_count = goal_count, store = store, replay = replay,
     size = size, level = level, paths = paths, safe_done = safe_done,
     untouched =
       splice1 "noting" untouched pos [note (nth1 "noting" untouched pos)],
     avoids = avoids, rendering = rendering, readings = readings,
     spellings = spellings, written_forms = written_forms,
     undetermined = undetermined, forms = forms, redexes = redexes,
     tried = tried, search = search, written = written, context = context}

(* Replacement clears the run. A new store also invalidates pending
   occurrences and conjunction history in untouched siblings. A completed
   disjunction still has its exact source key to check against. *)
fun packing cs (Node {untouched, store, ...}) pos =
  case #packing (nth1 "packing" untouched pos) of
      SOME (owner, old, run) =>
        if not (Portable.pointer_eq (cs, owner)) then NONE
        else if Portable.pointer_eq (old, store) then SOME run
        else if isSome (#returned run) then
          SOME {pending = [], once = Termtab.empty, inert = Termtab.empty,
                returned = #returned run}
        else NONE
    | NONE => NONE

fun with_packing cs run node =
  noting (fn {handed_over, params, loose, offered, ...} =>
    {handed_over = handed_over, params = params, loose = loose,
     offered = offered, packing = SOME (cs, store node, run)}) node

fun opened_offered node pos =
  let val {handed_over, params} = untouched_names node pos
  in
    if null handed_over andalso null params then node
    else
      noting
        (fn {loose, packing, ...} =>
           {handed_over = handed_over, params = params, loose = loose,
            packing = packing,
            offered =
              SOME {conclusion = #2 (render node pos),
                    assumptions = #asl (goal_at node pos), divided = false}})
        node pos
  end

fun loose_count (Node {untouched, ...}) =
  List.foldl (fn ({loose = {steps, ...}, ...}, total) => steps + total) 0
    untouched

fun loosened (Node {untouched, ...}) pos =
  #unknowns (#loose (nth1 "loosened" untouched pos))

fun may_leave_out_loose
      (node as Node {search = SOME fields, untouched, ...}) pos =
      #loose (fields : leaving)
        (#steps (#loose (nth1 "may_leave_out_loose" untouched pos))) andalso
      let val cell = safe_done_at node pos
      in
        if #1 (!cell) then () else cell := (true, #2 (!cell));
        true
      end
  | may_leave_out_loose _ _ = false

(* Beyond [loose_steps] all are alike, so they are not counted. *)
fun loose_taken about (node as Node {search = SOME fields, untouched, ...})
          pos =
      if #steps (#loose (nth1 "loose_taken" untouched pos)) >=
         #loose_steps (fields : leaving)
      then node
      else
        noting
          (fn {handed_over, params, loose = {steps, unknowns}, offered,
               packing} =>
             {handed_over = handed_over, params = params, packing = packing,
              loose = {steps = steps + 1, unknowns = about @ unknowns},
              offered = offered})
          node pos
  | loose_taken _ node _ = node

fun from_changed_goal ctxt node pos =
  let val {handed_over, params} = untouched_names node pos
  in from_goal_with (assumed_in ctxt) (fn _ => handed_over @ params) end

(* [small] is [large] with some of its subterms replaced by one of their
   own subterms: a homeomorphic embedding.  A variable bound in [small]
   meets any bound in [large], and an unknown any unknown, so a goal
   posed afresh about a new unknown, or about the parts of a bound
   variable split apart, embeds the goal it came from.  A constant meets
   the same constant at any type, as a type unknown may have been
   settled in between. *)
fun embeds (Shape small) (Shape large) =
  #size small <= #size large andalso
  Word.andb (#marks small, Word.notb (#marks large)) = 0w0 andalso
  (couple (#form small, #form large) orelse
   (case #form large of
        Combination (f, x) =>
          embeds (Shape small) f orelse embeds (Shape small) x
      | Abstraction body => embeds (Shape small) body
      | _ => false))
and couple (Combination (f, x), Combination (g, y)) =
      embeds f g andalso embeds x y
  | couple (Abstraction b, Abstraction c) = embeds b c
  | couple (Constant {Name, Thy}, Constant {Name = name, Thy = thy}) =
      Name = name andalso Thy = thy
  | couple (Variable s, Variable t) = aconv s t
  | couple (Unknown, Unknown) = true
  | couple (Bound, Bound) = true
  | couple _ = false

fun rebinds_equation_side parent pos =
  let
    fun unknown_side side other =
      clasetMeta.is_meta side andalso not (free_in side other)
    fun rebinds child_store side other =
      let val side' = norm_term child_store side
      in
        not (aconv side' side) andalso
        not (aconv side' (norm_term child_store other))
      end
  in
    case Lib.total dest_eq (#2 (render parent pos)) of
        NONE => (fn _ => false)
      | SOME (left, right) =>
          case (unknown_side left right, unknown_side right left) of
              (false, false) => (fn _ => false)
            | (on_left, on_right) =>
                fn child =>
                  let val child_store = store child
                  in
                    (on_left andalso rebinds child_store left right) orelse
                    (on_right andalso rebinds child_store right left)
                  end
  end

(* Each ancestor goal is matched to the first child goal after the
   previous match that it fits: taking the earliest fit leaves the most
   room for the rest.  A long chain of goals often differs from its
   ancestors only in the last, whose assumptions name another unknown, so
   the assumptions are looked up before the goals are gone through. *)
fun grows_over (ancestor, child) =
  goal_count ancestor <= goal_count child andalso
  size ancestor < size child andalso
  let
    val {goals = old_goals, assumptions = old_assumptions} = posed ancestor
    val {goals, assumptions} = posed child
    fun lacking (asl, count) =
      case Redblackmap.peek (assumptions, asl) of
          NONE => true
        | SOME available => available < count
    fun fits ((old_asl, old_w), (asl, w)) =
      compare_assumptions (old_asl, asl) = EQUAL andalso
      embeds (Portable.HOLSusp.force old_w) (Portable.HOLSusp.force w)
    fun place [] _ = true
      | place _ [] = false
      | place (goal :: goals) (candidate :: candidates) =
          if fits (goal, candidate) then place goals candidates
          else place (goal :: goals) candidates
  in
    not (Redblackmap.existsi lacking old_assumptions) andalso
    place (Portable.HOLSusp.force old_goals) (Portable.HOLSusp.force goals)
  end

(* Whether the goal at [pos] holds a tupled abstraction, [FST] or [SND]
   applied to a pair ([clasetReplay.has_split_redex]), each formula decided
   once per search.  A connective is decided from its operands: a step
   leaves most of a formula's operands as they were (a discharge, a conjunct
   split), so a new formula costs only its new parts. *)
fun holds_split_redex (Node {redexes, ...}) =
  let
    fun operands tm =
      if is_conj tm orelse is_disj tm orelse is_imp_only tm then
        [rand (rator tm), rand tm]
      else if is_neg tm then [rand tm]
      else []
    fun holds tm =
      case dest_term tm of
          VAR _ => false
        | CONST _ => false
        | _ =>
            case Termtab.lookup (!redexes) tm of
                SOME found => found
              | NONE =>
                  let
                    val found =
                      case operands tm of
                          [] => clasetReplay.has_split_redex tm
                        | parts => List.exists holds parts
                  in
                    redexes := Termtab.update (tm, found) (!redexes);
                    found
                  end
  in
    holds
  end

fun has_split_redex node pos =
  let val (asl, w) = render node pos
  in List.exists (holds_split_redex node) (w :: asl) end

(* The formulas a connective or a quantifier joins, a variable it binds
   made one that no goal has. *)
fun subformulas tm =
  if is_conj tm orelse is_disj tm orelse is_imp_only tm then
    [rand (rator tm), rand tm]
  else if is_neg tm then [rand tm]
  else if is_forall tm orelse is_exists tm then
    let val (bound, body) = dest_abs (rand tm)
    in [Term.subst [bound |-> genvar (type_of bound)] body] end
  else []

(* The safe split step reduces a formula wherever it applies a tupled
   abstraction, [FST] or [SND] to a pair, and a rule stated about
   [UNCURRY f z] no longer meets the atom [f a b] left of
   [UNCURRY f (a, b)].  So a goal keeps each atom as it stood, and a rule
   may meet the atom, or a formula built of such atoms, in that form too
   ([written_spellings]). *)
fun split_redexes node pos =
  let
    fun atoms tm =
      if not (clasetReplay.has_split_redex tm) then []
      else
        case subformulas tm of
            [] => [tm]
          | parts => List.concat (map atoms parts)
    fun numbered index tm =
      (index, if holds_split_redex node tm then atoms tm else [])
    val (asl, w) = render node pos
  in
    List.filter (not o null o #2) (Lib.mapi numbered (w :: asl))
  end

(* The kept atoms are part of how a goal reads: a safe rule may meet one,
   and one may hold an unknown the goal shows no more. *)
fun written_reading node pos =
  map (norm_term (store node)) (written_at node pos)

(* A goal kept from step to step has one entry in [readings], so its two
   renderings are mostly the same object. *)
fun is_safe_done cs node pos =
  case #2 (!(safe_done_at node pos)) of
      SOME (done, goal, written) =>
        Portable.pointer_eq (done, cs) andalso
        let val rendered = render node pos
        in Portable.pointer_eq (rendered, goal) orelse goal_eq rendered goal
        end andalso
        ListPair.allEq (uncurry aconv) (written_reading node pos, written)
    | NONE => false

fun set_safe_done cs node pos =
  let
    val cell = safe_done_at node pos
    val reading = (cs, render node pos, written_reading node pos)
  in cell := (#1 (!cell), SOME reading) end

(* The kept atoms that [formula] is the reduct of, each with the form it
   has now.  A variable of the atom the goal no longer has, one bound over
   it or one an equation eliminated, stands for what took its place. *)
fun written_readings node pos =
  case written_at node pos of
      [] => (fn _ => [])
    | atoms =>
        let
          val (asl, w) = render node pos
          val present = Term.FVL (w :: asl) empty_tmset
          fun prepare atom =
            let
              val form = norm_term (store node) atom
              val reduct = rhs (concl (clasetNorm.paired_reduce_conv form))
              val fixed =
                List.filter
                  (fn variable =>
                    HOLset.member (present, variable) orelse
                    clasetMeta.is_meta variable)
                  (free_vars reduct)
            in
              {atom = atom, form = form, reduct = reduct,
               fixed = HOLset.addList (empty_tmset, fixed),
               types = type_vars_in_term reduct}
            end
          val prepared = map prepare atoms
        in
          fn formula =>
            List.mapPartial
              (fn {atom, form, reduct, fixed, types} =>
                Option.map
                  (fn (substitution, _) =>
                    (atom, Term.subst substitution form))
                  (total (Term.match_terml types fixed reduct) formula))
              prepared
        end

(* The formula with every atom in it as it stood. *)
fun restored readings =
  let
    fun restore tm =
      case readings tm of
          (_, form) :: _ => form
        | [] =>
            if is_conj tm orelse is_disj tm orelse is_imp_only tm then
              let
                val (operator, right) = dest_comb tm
                val (connective, left) = dest_comb operator
              in
                mk_comb (mk_comb (connective, restore left), restore right)
              end
            else if is_neg tm then mk_neg (restore (dest_neg tm))
            else if is_forall tm orelse is_exists tm then
              let
                val (binder, predicate) = dest_comb tm
                val (bound, body) = dest_abs predicate
                val fresh = genvar (type_of bound)
                val body' = restore (Term.subst [bound |-> fresh] body)
              in
                mk_comb
                  (binder, mk_abs (bound, Term.subst [fresh |-> bound] body'))
              end
            else tm
  in
    restore
  end

fun written_spellings (node as Node {written_forms, ...}) pos =
  if null (written_at node pos) then NONE
  else
    case Inttab.lookup (!written_forms) pos of
        SOME forms => SOME forms
      | NONE =>
          let
            val readings = written_readings node pos
            fun forms tm =
              if is_neg tm then map mk_neg (forms (dest_neg tm))
              else
                case readings tm of
                    [] =>
                      let val form = restored readings tm
                      in if aconv form tm then [] else [form] end
                  | read => map #2 read
            val (asl, w) = render node pos
            val computed = {conclusion = forms w, assumptions = map forms asl}
          in
            written_forms := Inttab.update (pos, computed) (!written_forms);
            SOME computed
          end

fun goal_as_written node pos =
  let
    val goal as (asl, w) = render node pos
  in
    if null (written_at node pos) then goal
    else
      let val restore = restored (written_readings node pos)
      in (map restore asl, restore w) end
  end

(* A step that takes an atom away takes its written form too, so a rule
   whose premise is that atom again gives it back without one and is not
   tried on it for ever.  The atoms of a compound formula go where the rule
   met it as it stood; a rule that takes a formula apart leaves them. *)
fun without_written node pos {met_as_written} formula =
  let
    val readings = written_readings node pos
    fun read tm =
      case readings tm of
          [] =>
            if met_as_written then List.concat (map read (subformulas tm))
            else []
        | found => map #1 found
    val taken = if null (written_at node pos) then [] else read formula
  in
    if null taken then I
    else List.filter (fn atom => not (tmem atom taken))
  end

fun update_written change {pos, count} (node as Node fields) =
  let
    val {goals, goal_count, store, replay, level, paths, safe_done, readings,
         untouched, avoids, forms, redexes, tried, written, search, context,
         ...} = fields
    val inherited = if count = 0 then [] else written_at node pos
    val changed = if count = 0 then [] else change inherited
  in
    if Portable.pointer_eq (inherited, changed) orelse
       null inherited andalso null changed
    then node
    else
      let
        val every =
          if null written then List.tabulate (goal_count, fn _ => [])
          else written
        val written' =
          List.take (every, pos - 1) @ List.tabulate (count, fn _ => changed) @
          List.drop (every, pos - 1 + count)
      in
        make_node (forms, redexes, tried, search, context) goals goal_count
          store replay level paths safe_done readings untouched
          (if List.all null written' then [] else written') avoids
      end
  end

fun lookup_spellings (node as Node {spellings, forms = known, ...}) pos =
  case Inttab.lookup (!spellings) pos of
      SOME forms => forms
    | NONE =>
        let
          val (asl, w) = render node pos
          fun spelling conversion tm = rhs (concl (conversion tm))
          fun has_membership tm =
            case dest_term tm of
                CONST _ => same_const tm IN_tm
              | COMB (rator, rand) =>
                  has_membership rator orelse has_membership rand
              | LAMB (_, body) => has_membership body
              | VAR _ => false
          fun applied tm =
            (* Rendering has already reduced beta redexes. An applied
               spelling can change only at a membership subterm. *)
            if has_membership tm then
              spelling clasetNorm.lookup_applied_conv tm
            else tm
          (* The total crossing of the membership spelling is the total
             crossing of [tm]: an application of a variable is crossed
             once, not again by each. *)
          fun spell tm =
            let
              val membership = spelling clasetNorm.membership_conv tm
              val spelt =
                Lib.op_mk_set aconv
                  [tm, membership,
                   spelling clasetNorm.crossed_conv membership, applied tm]
            in
              known := Termtab.update (tm, (tm, spelt)) (!known);
              spelt
            end
          (* An alpha-variant is spelt afresh: its spellings name their
             bound variables as it does. *)
          fun forms tm =
            case dest_term tm of
                VAR _ => [tm]
              | CONST _ => [tm]
              | _ =>
                  case Termtab.lookup (!known) tm of
                      SOME (spelt_from, spelt) =>
                        if Term.identical spelt_from tm then spelt
                        else spell tm
                    | NONE => spell tm
          val computed =
            case written_spellings node pos of
                NONE => {conclusion = forms w, assumptions = map forms asl}
              | SOME {conclusion, assumptions} =>
                  let
                    fun all (tm, written) =
                      Lib.op_mk_set aconv
                        (List.concat (map forms (tm :: written)))
                  in
                    {conclusion = all (w, conclusion),
                     assumptions = ListPair.map all (asl, assumptions)}
                  end
          val _ = spellings := Inttab.update (pos, computed) (!spellings)
        in
          computed
        end

fun held_back_spellings node pos =
  let
    val (asl, w) = render node pos
    val {conclusion, assumptions} = lookup_spellings node pos
    fun held_back (tm, formed) =
      if clasetNorm.has_unknown_membership tm then
        let val full = rhs (concl (clasetNorm.applied_conv tm))
        in
          if Lib.op_mem aconv full formed then [] else [full]
        end
      else []
    val held_conclusion = held_back (w, conclusion)
    val held_assumptions = ListPair.map held_back (asl, assumptions)
  in
    if null held_conclusion andalso List.all null held_assumptions then NONE
    else SOME {conclusion = held_conclusion, assumptions = held_assumptions}
  end

(* The terms of each goal, its kept atoms among them. *)
fun goal_terms (Node {goals, written, ...}) =
  if null written then map cgoal_terms goals
  else
    ListPair.mapEq (fn (goal, atoms) => cgoal_terms goal @ atoms)
      (goals, written)

fun marked_terms terms =
  List.filter clasetMeta.is_meta (free_varsl terms)

(* Whether the goal has a membership in an unknown set that is as open to a
   guess as an applied unknown.  The one the goal is to show is not, if the
   goal holds one that it unifies with: the conclusion, or where that is
   [F], one an assumption denies.  Any other says too little of its set: one
   the goal holds, one denied beside another conclusion, and one further in,
   as in [?x. x IN ?A]. *)
fun guesses_set store (asl, conclusion) =
  let
    val config =
      {mode = clasetUnify.Unify, rule_metas = {terms = [], types = []},
       imitate = clasetUnify.NoImitation}
    fun closes tm held =
      clasetNorm.is_membership held andalso
      isSome (clasetUnify.unify store config (tm, held))
    fun settled tm =
      clasetNorm.is_membership tm andalso List.exists (closes tm) asl
    fun guessed shown tm =
      clasetNorm.has_unknown_membership tm andalso
      not (shown andalso settled tm)
    val refutes = Feq conclusion
    fun guessed_assumption tm =
      if refutes andalso is_neg tm then guessed true (dest_neg tm)
      else guessed false tm
  in
    guessed true conclusion orelse List.exists guessed_assumption asl
  end

fun has_unknown_set _ (asl, conclusion) =
  List.exists clasetNorm.has_unknown_membership (conclusion :: asl)

(* What the choice reads of a goal, least first: whether it applies an
   unknown that stands by itself in another goal, whose proof may settle it,
   or has a membership that is one to guess, as [guesses] says, then whether
   the conclusion mentions an unknown. *)
fun openness guesses node =
  let
    (* Read once for all the goals that are compared. *)
    val used =
      Vector.tabulate
        (goal_count node, fn index =>
           Portable.HOLSusp.delay (fn () =>
             let val (asl, conclusion) = render node (index + 1)
             in
               clasetNorm.unknowns_used
                 (List.filter (List.exists clasetMeta.is_meta o free_vars)
                    (conclusion :: asl))
             end))
    fun waits pos =
      let
        val {applied, ...} =
          Portable.HOLSusp.force (Vector.sub (used, pos - 1))
        fun has_bare (index, other) =
          index + 1 <> pos andalso
          not (HOLset.isEmpty
                 (HOLset.intersection
                    (applied, #bare (Portable.HOLSusp.force other))))
      in
        not (HOLset.isEmpty applied) andalso
        isSome (Vector.findi has_bare used) orelse
        guesses (store node) (render node pos)
      end
  in
    fn pos => fn w =>
      (if waits pos then 2 else 0) +
      (if clasetMeta.occurs_unbound (store node) w then 1 else 0)
  end

fun first_position guesses node {start, count} =
  let
    val open_conclusion = clasetMeta.occurs_unbound (store node)
    val openness = openness guesses node
    (* A goal can go before one that waits for no other only by its
       conclusion, so the assumptions are read only where they decide. *)
    fun scan pos (best as (settled, least)) (({w, ...} : cgoal) :: rest) =
          if least = 0 orelse pos = start + count then settled
          else if least = 1 andalso open_conclusion w then
            scan (pos + 1) best rest
          else
            let val here = openness pos w
            in
              scan (pos + 1) (if here < least then (pos, here) else best) rest
            end
      | scan _ (settled, _) [] = settled
  in
    if count = 1 orelse not (clasetMeta.has_term_metas (store node)) then
      start
    else scan start (start, 4) (List.drop (goals node, start - 1))
  end

val first_settled_position = first_position has_unknown_set
val first_closable_position = first_position guesses_set

(* The unbound unknowns of the terms. *)
fun open_metas store terms =
  let
    fun add_metas (variable, found) =
      if clasetMeta.is_meta variable then
        HOLset.addList (found, clasetMeta.metas_of store variable)
      else found
  in
    HOLset.foldl add_metas empty_tmset (Term.FVL terms empty_tmset)
  end

fun position_settling node stuck =
  if null stuck orelse goal_count node = 1 orelse
     not (clasetMeta.has_term_metas (store node))
  then NONE
  else
    let
      val metas = map (open_metas (store node)) (goal_terms node)
      val wanted =
        List.foldl (fn (pos, all) => HOLset.union (List.nth (metas, pos - 1),
                                                   all)) empty_tmset stuck
      val openness = openness has_unknown_set node
      fun settles (pos, here) =
        not (Lib.mem pos stuck) andalso
        not (HOLset.isEmpty (HOLset.intersection (wanted, here)))
      fun sooner (pos, best) =
        let
          val here = openness pos (#w (goal_at node pos))
        in
          case best of
              SOME (_, least) =>
                if here < least then SOME (pos, here) else best
            | NONE => SOME (pos, here)
        end
    in
      Option.map #1
        (List.foldl sooner NONE
           (map #1 (List.filter settles (Lib.enumerate 1 metas))))
    end

(* A kept atom counts as the goal it is kept for: an unknown the goal shows
   no more may be the one a rule on the atom needs. *)
fun undetermined_metas
      (Node {goals, written, store, undetermined, ...}) =
  case !undetermined of
      SOME metas => metas
    | NONE =>
        let
          fun goal_terms ({asl, w, ...} : cgoal) = w :: asl
          val metas =
            if clasetMeta.has_term_metas store then
              HOLset.listItems
                (open_metas store
                   (List.concat (map goal_terms goals @ written)))
            else []
          val _ = undetermined := SOME metas
        in
          metas
        end

fun has_unknowns node pos =
  #needs_record (input_at node pos)

fun sums_unknown node pos =
  has_unknowns node pos andalso
  let val (asl, w) = render node pos
  in List.exists clasetNorm.has_unknown_summand (w :: asl) end

fun occurs_elsewhere node pos meta =
  let
    fun occurs other =
      let val {frees, ...} = input_at node other
      in
        HOLset.member (frees, meta) orelse
        List.exists (free_in meta) (written_reading node other)
      end
  in
    List.exists (fn other => other <> pos andalso occurs other)
      (List.tabulate (goal_count node, fn index => index + 1))
  end

fun goal_frees (asl, w) = free_varsl (w :: asl)

fun lift_child known params (asl, w) frees =
  let
    val new_params =
      List.filter (fn variable => not (HOLset.member (known, variable))) frees
  in
    ({params = params @ new_params, asl = asl, w = w}, new_params)
  end

fun lift_children node pos new_goals =
  let
    val {params, ...} = goal_at node pos
  in
    if null new_goals then []
    else
      let
        val known = Term.FVL params (#frees (input_at node pos))
        val lift = lift_child known params
      in
        map (fn child => lift child (goal_frees child)) new_goals
      end
  end

(* The result with its introduced variables renamed.  The validation knows
   them by their old names.  A theorem for a renamed goal may have such a
   name in a hypothesis, of a cited theorem that fixes a variable so
   called; the validation gets it with the two names exchanged, and what it
   returns has the hypothesis back. *)
fun rename_result substitution (goals, validation) =
  let
    val rename = Term.subst substitution
    val back =
      map (fn {redex, residue} => {redex = residue, residue = redex})
        substitution
  in
    (map (fn (asl, w) => (map rename asl, rename w)) goals,
     Thm.INST back o validation o map (Thm.INST (back @ substitution)))
  end

(* New names for the variables: none the node has used, and none of the
   others. *)
fun renamed_apart node others variables =
  let
    fun rename (variable, (substitution, avoids, store)) =
      let val (fresh, store') = register_fresh variable avoids store
      in
        ({redex = variable, residue = fresh} :: substitution,
         HOLset.add (avoids, fresh), store')
      end
    val (substitution, _, _) =
      List.foldl rename
        ([], HOLset.addList (avoids node, others), store node) variables
  in
    substitution
  end

local
  exception EscapedMarker
in
(* What a tactic's result holds and the goal it was given does not, the
   tactic introduced.  It names a variable apart from that goal's only, so
   the name may be that of another goal's variable, or of a parameter this
   goal no longer mentions, and is then changed.  Not so a variable that
   the hypotheses of the invocation's theorems fix, if it comes from those
   theorems.  The tactic may also have chosen the name for a variable of
   its own, and the validation tells which: it discharges that one.  A
   result that has both under one name has no proof and is refused. *)
fun unrender ctxt node pos (result as (result_goals, _)) =
  let
    val (asl, w) = render node pos
    val {frees = input_frees, types = received_types, needs_record} =
      input_at node pos
    fun unknown_marker tm =
      clasetMeta.is_meta tm andalso not (HOLset.member (input_frees, tm))
    val {params, ...} = goal_at node pos
    fun used variable =
      HOLset.member (avoids node, variable) orelse
      clasetMeta.is_eigen (store node) variable

    fun place known (result as (new_goals, _)) =
      let
        fun check_and_lift child =
          let val frees = goal_frees child
          in
            if List.exists unknown_marker frees then raise EscapedMarker
            else lift_child known params child frees
          end
        val lifted = map check_and_lift new_goals
        val introduced = List.concat (map #2 lifted)
      in
        case List.filter used introduced of
            [] =>
              Option.map
                (fn store' =>
                   (replace_goal node
                      {pos = pos, children = map #1 lifted, store = store'},
                    result))
                (register_eigens introduced (store node))
          | taken =>
              let
                val assumed = free_varsl (assumed_in ctxt)
                fun holds_as_is variables =
                  clasetReplay.accepts (op_set_diff aconv introduced variables)
                    result
                val (fixed, others) =
                  Lib.partition (fn variable => tmem variable assumed)
                    (op_mk_set aconv taken)
                val (kept, chosen) =
                  Lib.partition (fn variable => holds_as_is [variable]) fixed
              in
                if null fixed orelse holds_as_is kept then
                  place (HOLset.addList (known, kept))
                    (rename_result
                       (renamed_apart node introduced (chosen @ others))
                       result)
                else NONE
              end
      end

    val returned_types =
      marked_types
        (List.concat (map (fn (child_asl, child_w) => child_w :: child_asl)
           result_goals))
    fun recorded (next, result as (new_goals, validation)) =
      if not needs_record then (next, result)
      else
        let
          val record =
            clasetReplay.make_record
              {kind = clasetReplay.Wrapper, target = pos,
               created = {terms = [], types = []},
               validation = validation,
               action = clasetReplay.fixed_action_on (asl, w) result,
               children = map (fn _ => NONE) new_goals}
        in
          (record_step record next, result)
        end
  in
    if List.all (fn ty => Lib.mem ty received_types) returned_types
    then Option.map recorded (place input_frees result)
    else NONE
  end
  handle EscapedMarker => NONE
end

end
