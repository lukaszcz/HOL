signature clasetGoal =
sig
  include Abbrev

  type store = clasetMeta.store
  type meta = clasetMeta.meta
  type tymeta = clasetMeta.tymeta

  type cgoal = {params : term list, asl : term list, w : term}
  type replay_script = clasetReplay.script
  type spellings = {conclusion : term list, assumptions : term list list}
  type node

  (* The metavariables, and type metavariables, occurring in the terms. *)
  val marked_terms : term list -> meta list
  val marked_types : term list -> tymeta list

  (* Every term of the goal is reduced by [clasetNorm.goal_reduce_conv].
     Assumptions, including markerLib labels and abbreviations, keep their
     order and get no special treatment. *)
  val from_goal : goal -> node
  (* As [from_goal], with the parameters it makes fresh with respect to
     the variables the context's invocation fixes.  A variable of the
     conclusion that the goal posed to the invocation does not have was
     introduced since, and counts as untouched ([untouched_names]) if
     nothing assumed mentions it. *)
  val from_goal_in : Context.t -> goal -> node
  (* As [from_goal_in], for what a tactic made of the node's goal at the
     position: its untouched names are those of that goal which the new
     assumptions do not mention. *)
  val from_changed_goal : Context.t -> node -> int -> goal -> node
  (* The node, with its steps those of a search: there the split step leaves
     a formula alone that a rule may need as it stands.  For the caller of a
     tactic every pair is reduced. *)
  val for_search : node -> node
  val is_search : node -> bool
  (* For the node of a search, and all that its steps make of it: what is
     asked before steps are left out that the search has to come to in
     another way.  [orders] is about those that only another order of the
     same steps needs, and [loose] about a step that says little of the goal
     (see clasetStep), with how many such steps led to the goal.  Of those
     [loose_steps] at most are counted.  Nothing is left out for any other
     node. *)
  type leaving =
    {orders : unit -> bool, loose : int -> bool, loose_steps : int}
  val leaving_out : leaving -> node -> node
  val leaving_nothing : leaving
  (* Within one search, try another order with no steps left out.
     Keep safe misses that did not depend on leaving out a step. *)
  val for_detour : node -> node
  val may_leave_out : node -> bool
  (* The unknowns that the loose steps on the way to the goal were about. *)
  val loosened : node -> int -> term list
  val may_leave_out_loose : node -> int -> bool
  (* The node for a loose step about these unknowns at the goal, and how many
     of those that [loose_steps] counts led to the node's goals. *)
  val loose_taken : term list -> node -> int -> node
  val loose_count : node -> int
  (* A node of the given goals, its parameters fresh with respect to the
     variables the context's invocation fixes, as [from_goal_in]. *)
  val create :
    Context.t -> {goals : cgoal list, store : store, level : int} -> node

  val goals : node -> cgoal list
  val goal_count : node -> int
  (* Number of children which replaced the selected parent goal. *)
  val child_count : node -> node -> int
  val store : node -> store
  val replay : node -> replay_script
  val replay_length : node -> int
  val record_step : clasetReplay.step_record -> node -> node
  val level : node -> int
  (* The assumptions of the goal the caller posed (none for a node
     [create] makes) and the hypotheses of the invocation's theorems,
     reduced.  A rule hypothesis among them holds throughout the search,
     as a fact proved in a context from one of its assumptions does in
     Isabelle, whatever the steps do to the open goals' assumptions. *)
  val context : node -> term list

  (* How often the search tried to apply a rule, at whichever node:
     nodes derived from one root share the count. *)
  val note_attempt : node -> unit
  val attempts : node -> int

  (* Paths identify goal ancestry for per-subtree search commitment.
     A branching replacement extends its parent's path; a one-child
     replacement preserves it. *)
  val goal_paths : node -> int list list
  (* A search tries a safe step at every goal of each node, and a step
     changes one goal of many.  [set_safe_done] records that the claset's
     safe rules have no step at a goal as it reads in the node.
     [is_safe_done] tells it of the same claset, in every node and branch
     that keeps the goal, while the goal reads the same there: a binding
     of one of its unknowns may give the rules a step. *)
  val is_safe_done : clasetLib.claset -> node -> int -> bool
  val set_safe_done : clasetLib.claset -> node -> int -> unit
  (* The names introduced on the way to the goal that no assumption has
     mentioned since: the [params] introduced by the node's own steps, in
     that order, and before them those the goal came with, in no order. *)
  val untouched_names :
    node -> int -> {handed_over : term list, params : term list}
  (* The node for a step at the goal beside which a search is offered the
     rules opened at its untouched names, and what the goals that come of
     the step are offered of them: every rule once the conclusion changed.
     Until then [divided] says whether the goal was split or introduced a
     name, and [extended] whether it was given an assumption. *)
  val opened_offered : node -> int -> node
  datatype offer =
      EveryRule
    | Rules of {divided : bool, extended : bool}
  val opened_offer : node -> int -> offer
  (* [set_store] accepts another branch's bindings or a rollback.
     When a step only extends the node's store, [extend_store] can reuse
     normalized goals. The new store must keep every old binding. *)
  val set_store : store -> node -> node
  val extend_store : store -> node -> node
  val set_level : int -> node -> node

  (* Select and register an eigenvariable fresh for the node's complete
     history, including parameters belonging to already closed siblings. *)
  val fresh_eigen : node -> term -> term * store

  val goal_at : node -> int -> cgoal
  (* The position in the range to solve first; of equal ones the first.
     An unknown is a metavariable the store has not bound.  A goal that
     applies one to arguments, as [?P x] in its conclusion or among its
     assumptions, comes after the others if one of them has that unknown by
     itself: a step can guess it, [\x. F], where that goal's proof settles
     it.  One with a membership [x IN ?A] comes after them whatever they
     have.  Otherwise a goal whose conclusion mentions an unknown comes after
     one whose conclusion does not. *)
  val first_settled_position : node -> {start : int, count : int} -> int
  (* The same but for a membership [x IN ?A] that the goal is to show and
     holds one to close with: that is no guess.  So the assumption [y IN B]
     settles the conclusion [?x IN ?A], and with the conclusion [F] the
     assumption [~(?x IN ?A)]. *)
  val first_closable_position : node -> {start : int, count : int} -> int
  (* Whether the goal holds a sum with an unknown summand. *)
  val sums_unknown : node -> int -> bool
  (* Of the goals sharing an unknown with those at the positions given, the
     one to solve first, if there is any. *)
  val position_settling : node -> int list -> int option
  val replace_goal : node ->
                     {pos : int, children : cgoal list, store : store} ->
                     node

  (* New assumptions are added at the head.  [cons_assumptions [q1,q2]]
     therefore produces q2 :: q1 :: asl, as successive DISCH steps do. *)
  val cons_assumption : term -> cgoal -> cgoal
  val cons_assumptions : term list -> cgoal -> cgoal

  (* [children] strips only each premise's outer !-then-==> prefix.
     Assumption positions are one-based. *)
  val children : node ->
      {pos : int, premises : term list, consumed : int option} ->
      cgoal list * store

  (* Isabelle's size_of_term: atoms and abstractions count one;
     applications themselves count nothing. *)
  val term_size : term -> int
  (* The size of a goal's formulas as they stand. *)
  val goal_size : goal -> int
  (* The size of the node's goals much as Isabelle's proof state weighs
     them: their formulas, and two for each parameter's binder, counted
     once however many of the goals share the parameter. *)
  val size : node -> int
  (* The size of the goals' formulas alone, which an expansion reads. *)
  val formula_size : node -> int

  (* Equality and ordering ignore replay/search bookkeeping.  Parameters are
     canonically rebound, so both operations respect alpha-conversion. *)
  val canonical_rendering : node -> term
  (* One goal, including its kept spellings, up to renaming its parameters.
     A parameter absent from the formulas is left out: opening a universal
     again can replace a name by a fresh one without changing the goal. *)
  val open_goal_key : node -> int -> term

  (* Position of the packed occurrence, source and rule. A conjunction
     remembers whether it began after an earlier split; a disjunction
     remembers the ordered source key and a missed direct closer for
     the two copies of the returned goal. *)
  type packing =
    {pending : (int * (term * thm * bool * term option)) list,
     once : thm list Termtab.table, inert : thm list Termtab.table,
     returned : (term * thm * term * (store * goal) option ref) option}
  val packing : clasetLib.claset -> node -> int -> packing option
  val with_packing : clasetLib.claset -> packing -> node -> int -> node

  (* [grows_over (ancestor, child)]: the child is larger and poses the
     ancestor's goals again, in order among its own, each under the same
     assumptions and with a conclusion in which the ancestor's embeds
     homeomorphically: bound variables meet bound variables, unknowns
     meet unknowns, and constants meet the same constant at any type. *)
  val grows_over : node * node -> bool
  (* [rebinds_equation_side parent pos child]: the goal at the position is
     an equation one side of which is an unknown the other does not carry,
     and the child binds that unknown to something other than the other
     side. *)
  val rebinds_equation_side : node -> int -> node -> bool
  val equal : node * node -> bool
  val compare : node * node -> order

  (* A node up to the names of its unknowns: two nodes have the same form
     if one renaming, one to one, takes the goals of the one to those of
     the other, and each unknown may still be the same parameters. *)
  type form
  val form : node -> form
  val compare_form : form * form -> order

  (* [render] exposes engine metavariables as their reserved marked frees,
     so HOL4 tactics treat them as rigid.  [unrender] lifts a tactic's
     result back: it rejects a result carrying a term or type marker absent
     from the rendered input, renames a new free variable whose name the
     node has already used, and lifts the new frees as eigenparameters,
     except those that the hypotheses of the context's theorems fix.  It
     returns the result so renamed, which is the one to record.  When the
     rendered goal carries markers it records the validation as an opaque
     Wrapper replay step; otherwise the caller records the step.  Wrappers
     therefore cannot instantiate engine metavariables. *)
  val render : node -> int -> goal
  val render_goals : node -> goal list
  val unrender :
    Context.t -> node -> int -> goal list * validation ->
    (node * (goal list * validation)) option
  (* Each child as a goal of the node, over the parameters of the goal at
     the position and the child's own new free variables, which are also
     returned. *)
  val lift_children :
    node -> int -> goal list -> (cgoal * term list) list
  (* Registers each variable not yet an eigenvariable; NONE when one is
     not fresh. *)
  val register_eigens : term list -> store -> store option

  (* Each formula of the rendered goal as posed and as
     [clasetNorm.membership_conv], [crossed_conv] and [applied_conv] spell
     it, without repeats: the forms a rule-index lookup asks for. *)
  val lookup_spellings : node -> int -> spellings
  (* The applied spelling of each formula that has a membership in an
     unknown set, which [lookup_spellings] asks for as a membership only;
     NONE when there is none.  See [clasetStep.held_back_results]. *)
  val held_back_spellings : node -> int -> spellings option
  (* The unknowns the node's goals still stand on.  A metavariable the
     store has bound since is no longer one of them, and one reachable
     only through such a binding is, so surface occurrences are read
     through the store. *)
  val undetermined_metas : node -> meta list
  (* Whether the goal at a position holds an unknown, of a term or of a
     type. *)
  val has_unknowns : node -> int -> bool
  (* Whether an unknown the store leaves unbound is in a goal, or in an atom
     kept for one, at another position. *)
  val occurs_elsewhere : node -> int -> meta -> bool
  (* The parameters, conclusion and assumptions of each goal, with the
     atoms kept for it: all that may hold an unknown it stands on. *)
  val goal_terms : node -> term list list
  (* The formulas of the goal at a position that hold a pair to reduce, by
     number, the conclusion 0 and the assumptions from 1, each with the
     atoms in it that hold one. *)
  val split_redexes : node -> int -> (int * term list) list
  (* Each formula of the goal at a position as it stood before a split
     step reduced it, a formula never reduced having none; NONE when no
     formula of the goal was.  [lookup_spellings] asks for these too. *)
  val written_spellings : node -> int -> spellings option
  (* The goal at a position with those formulas as they stood, for a
     search that starts from it. *)
  val goal_as_written : node -> int -> goal
  (* The kept atoms of the goal at a position. *)
  val written_at : node -> int -> term list
  (* Drops the written form of a formula a step takes away. *)
  val without_written :
    node -> int -> {met_as_written : bool} -> term -> term list -> term list
  (* Changes the kept atoms of the [count] goals from [pos] on, the
     children of one goal. *)
  val update_written :
    (term list -> term list) -> {pos : int, count : int} -> node -> node
  (* Whether the goal at a position holds a tupled abstraction applied to
     a pair ([clasetReplay.has_split_redex]). *)
  val has_split_redex : node -> int -> bool
end
