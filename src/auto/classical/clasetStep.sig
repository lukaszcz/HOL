signature clasetStep =
sig
  include Abbrev

  type node = clasetGoal.node
  type goalpos = int

  datatype rule_variant = datatype clasetReplay.rule_variant
  datatype step_kind = datatype clasetReplay.step_kind
  datatype hyp_subst_side = datatype clasetReplay.hyp_subst_side

  type created = clasetReplay.created
  type step_record = clasetReplay.step_record
  type step = node * goalpos -> (step_record * node) seq.seq

  (* A complete proof from a function determined by a diagonal
     introduction. No bindings escape into the caller's search. *)
  val witness_intro : term
  val function_witness : searchBudget.charger -> clasetLib.claset ->
                         term -> thm option

  (* Read closed polymorphic citations backwards against the supplied
     introductions, or use the existential introduction on an explicit
     antecedent. Pass the same invocation's base and effective
     clasets and read arguments. Raise HOL_ERR on a miss. *)
  val cited_intros :
    int -> searchBudget.budget -> clasetLib.claset -> clasetLib.claset ->
    thm list -> goal -> Context.t -> thm

  val kind_of : step_record -> step_kind
  val created_of : step_record -> created
  val validation_of : step_record -> validation

  (* The declaration an applied theorem came from, and which of that
     declaration's derived forms the theorem is -- the origin and variant a
     RuleApplication record reports.  The boolean says the application came
     from a duplicating net, which is what tells a rule's duplicated form
     from its plain one where the two coincide.  A theorem no declaration
     derived is its own origin.  The list is the premises the declaration
     postponed ([clasetRules.info]), by position in the theorem. *)
  val rule_origin :
    clasetLib.claset -> bool -> thm -> thm * rule_variant * int list

  (* [_in] carries the tactic's proof context through lazy wrapper and
     built-in tactic calls.  A step without it snapshots the context at
     its invocation boundary. *)
  val safe_step_in : Context.t -> clasetLib.claset -> step
  (* Internal step for repeated safe closure. *)
  val repeated_safe_step_in : Context.t -> clasetLib.claset -> step
  (* The safe step of a tactic that does not go on after its safe steps: at
     what is left of a universal it also applies the safe rules that
     conclude one.  A search has those among its unsafe steps, from which
     it can come back. *)
  val final_safe_step_in : Context.t -> clasetLib.claset -> step
  val clarify_step_in : Context.t -> clasetLib.claset -> step
  val inst_step_in : Context.t -> clasetLib.claset -> step
  val step_in : Context.t -> clasetLib.claset -> step
  (* What a step reports to the budget it runs under: [derive] is called
     before each lazy constructor pair its safe0 lookup derives afresh, and
     [taken] for each safe step, with the state and the goal it is at. *)
  type charges = {derive : unit -> unit, taken : node * int -> unit}
  val step_in_with : charges -> Context.t -> clasetLib.claset -> step
  (* On a single goal, as [step_in], also reporting after enumeration
     the introductions cut off by a unifier that split a pair. *)
  val single_step_in : Context.t -> clasetLib.claset -> node ->
    {states : node seq.seq, omitted : unit -> node seq.seq option}
  val conjunction_elimination : term
  val close_assumptions : node -> node option
  (* Try one predicate satisfying all the sibling goals, using just
     conjunction steps and assumption. *)
  val joint_witness : Context.t -> clasetLib.claset ->
                      node * goalpos -> node option
  (* [first_step_in_with charge tried ctxt cs node] is [step_in_with] at the
     first goal of [node] that has a step.  [charge] is charged a candidate
     for each such pair, and safe steps as in [fold_safe_saturation].  A
     result cut off by [charge] may be asked for again, and only the rest
     of its work is charged then.  [tried] is run for each safe step and
     before the unsafe steps of a goal, with the state and the goal. *)
  val first_step_in_with :
    (searchBudget.kind -> unit) option -> (node * int -> unit) ->
    Context.t -> clasetLib.claset -> node ->
    (step_record * node) seq.seq
  (* Whether a value of its unknowns may give a goal that has no step one. *)
  val may_get_step_in :
    clasetLib.claset -> clasetGoal.node * int -> bool
  (* Whether the node has a goal without a step at any value of its
     unknowns, and so no proof. *)
  val hopeless_in :
    charges -> Context.t -> clasetLib.claset -> clasetGoal.node -> bool
  (* The steps of [slow_step_in] at the goal that decides soonest whether
     the node has a proof.  There are none where a goal has no step at any
     value of its unknowns.  [whole] says that no value gives the goal
     taken a step that [steps] lacks. *)
  val deciding_step_in :
    charges -> Context.t -> clasetLib.claset -> clasetGoal.node ->
    {steps : (step_record * clasetGoal.node) seq.seq, whole : bool}

  (* [fast_step_in] is [step_in] for a depth-first search: past a safe
     rule's unifying step that binds an unknown of the goal, the unsafe
     steps remain alternatives.  [passed_over], once [steps] is drawn to
     its end, holds those past a closing by an assumption or a
     contradiction that bound one: [valued] those that give it another
     value, and [open_steps] those that leave it open. *)
  val fast_step_in :
    charges -> Context.t -> clasetLib.claset -> node * int ->
    {steps : (step_record * node) seq.seq,
     passed_over :
       unit -> {valued : (step_record * node) seq.seq,
                open_steps : (step_record * node) seq.seq}}
  val slow_step_in : Context.t -> clasetLib.claset -> step
  val slow_step_in_with : charges -> Context.t -> clasetLib.claset -> step

  (* The same safe-step ancestry check for saturation and for closing a
     branch at a time. NONE if this goal has already been expanded on the
     current path. *)
  val extend_branch : int list list Termtab.table -> node -> int ->
                      int list list Termtab.table option

  (* Fold each transition of a complete safe fixed point in replay order,
     charging each candidate safe step, each accepted transition and, by
     [charge_growth], the growth of the goal.  A one-shot caller restarts
     this fixed point after a work cutoff. *)
  val fold_safe_saturation :
    (searchBudget.kind -> unit) option -> Context.t ->
    clasetLib.claset -> node ->
    ((goalpos * step_record * node) * 'a -> 'a) -> 'a -> 'a
  (* The same with [final_safe_step_in]. *)
  val fold_final_safe_saturation :
    (searchBudget.kind -> unit) option -> Context.t ->
    clasetLib.claset -> node ->
    ((goalpos * step_record * node) * 'a -> 'a) -> 'a -> 'a
  (* [fold_safe_saturation], and [taken] is run for each safe step, with the
     state and the goal it is at. *)
  val fold_safe_saturation_with :
    (searchBudget.kind -> unit) option -> (node * int -> unit) ->
    Context.t -> clasetLib.claset -> node ->
    ((goalpos * step_record * node) * 'a -> 'a) -> 'a -> 'a

  (* [charge_growth charge first now] charges the normalizations for a safe
     step at the goal [now] that steps have made from [first]: one for each
     time that [now] holds the size of [first] once more, where a small
     [first] counts as a goal of 100 constants and variables.  Without a
     charge no goal is asked for, and [charge_growth charge first], kept for
     the steps from [first], measures [first] once. *)
  val charge_growth :
    (searchBudget.kind -> unit) option -> (unit -> goal) ->
    (unit -> goal) -> unit
  (* Nothing without a charge. *)
  val charge_if :
    (searchBudget.kind -> unit) option -> searchBudget.kind -> unit

  (* Wrapper-free application of one supplied rule through the ordinary
     child policy.  Each sequence result is one application alternative.
     In Match mode a rule that would leave premise variables unfixed is
     refused; the refusal is traced at the given level, at threshold 1.
     The step charges the charger a Candidate before each introduction
     or elimination-major attempt; the lazy sequence keeps the unexamined
     attempt on a budget cutoff. *)
  val rule_step :
    traceUtil.level ->
    {theorem : thm, elim : bool, mode : clasetUnify.mode} ->
    searchBudget.charger -> step

  (* Engine-native forward application.  The first [immediate] premises are
     discharged from assumptions without consuming them; the residual
     theorem is added as a new head assumption of the sole child.  NONE
     asks for every premise of the canonical rule; the step canonicalizes
     the theorem once and reuses it for every application.  Every
     combination of assumptions that discharges the immediate premises is
     an alternative, except that no result adds an assumption the goal
     already has, or one an earlier result added with the same bindings
     of existing metavariables.  The step charges the charger a Candidate
     before each premise/major examination and each raw result
     inspection; LimitReached propagates to the caller. *)
  val forward_rule_step :
    {theorem : thm, immediate : int option,
     mode : clasetUnify.mode} -> searchBudget.charger -> step

  (* Exact, wrapper-free engine transitions in blast's spelling, for
     aesop's rules. *)
  val blast_assumption_step : step
  val blast_contradiction_step : step
  val blast_disch_step_in : Context.t -> step
  val blast_gen_step_in : Context.t -> step
  val blast_hyp_subst_step_in : Context.t -> step

  (* At most one solution, with one supplementary pair-reading rule. *)
  val reader_turn : Context.t -> clasetLib.claset -> goal -> node seq.seq

  (* [depth_step_in_with charge tried ctxt cs part m] selects the duplicating
     or non-duplicating unsafe net through [part], and charges and runs
     [tried] as [first_step_in_with] does.  Safe and inst0 inferences cost
     nothing; an instp/part inference costs one unit. *)
  val depth_step_in_with :
    (searchBudget.kind -> unit) option -> (node * int -> unit) ->
    Context.t -> clasetLib.claset -> clasetLib.claset_part -> int -> step
  (* Only DEEPEN_SHARED's first pass can supply a receipt. The tried
     callback must have no effects beyond counting its scheduled work.
     Wrappers and budgeted searches always take each step afresh. *)
  val depth_step_receipt :
    {mark : unit -> Arbnum.num option, replay : Arbnum.num -> unit} option ->
    (searchBudget.kind -> unit) option -> (node * int -> unit) ->
    Context.t -> clasetLib.claset -> clasetLib.claset_part -> int -> step
end
