signature classicalLib =
sig
  include Abbrev

  val SAFE_TAC : thm list -> tactic
  val CLARIFY_TAC : thm list -> tactic
  val SAFE_STEP_TAC : thm list -> tactic
  val CLARIFY_STEP_TAC : thm list -> tactic
  val STEP_TAC : thm list -> tactic
  val SLOW_STEP_TAC : thm list -> tactic
  val INST_STEP_TAC : thm list -> tactic

  val FAST_TAC : thm list -> tactic
  val SLOW_TAC : thm list -> tactic
  val BEST_TAC : thm list -> tactic
  val SLOW_BEST_TAC : thm list -> tactic
  val FIRST_BEST_TAC : thm list -> tactic
  val ASTAR_TAC : thm list -> tactic
  val SLOW_ASTAR_TAC : thm list -> tactic
  val DEEPEN_TAC : thm list -> tactic

  val CS_SAFE_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_CLARIFY_TAC : clasetLib.claset -> NTactical.ntactic
  (* The same for a script that goes on with a search.  [CS_SAFE_TAC] also
     applies safe rules that conclude a universal to what it leaves of one
     ([clasetStep.final_safe_step_in]); here they are left to the search,
     which can take them back.  An atom the steps reduced at a pair, as
     [UNCURRY f (a, b)] to [f a b], is left as it stood: the search reduces
     it itself, and a rule about [UNCURRY f z] meets it there.  Safe steps
     that do not end spend the budget: a candidate for each step tried, an
     application for each made, and normalizations as
     [clasetStep.charge_growth] says. *)
  val CS_SAFE_TAC_BEFORE_SEARCH :
    searchBudget.budget option -> clasetLib.claset -> NTactical.ntactic
  val CS_CLARIFY_TAC_BEFORE_SEARCH :
    searchBudget.budget option -> clasetLib.claset -> NTactical.ntactic
  (* [CS_SAFE_TAC] for a script that reads its facts again if this leaves a
     goal: that reading can prove what a safe rule concluding a universal
     would spoil, so none is applied. *)
  val CS_SAFE_TAC_BEFORE_READING : clasetLib.claset -> NTactical.ntactic
  (* [CS_SAFE_CLOSE_TAC charge cs finish] takes the steps of
     [CS_SAFE_TAC_BEFORE_SEARCH NONE cs] and runs [finish] on the goals they
     leave, for a caller that needs a proof or nothing.  Each goal is
     finished before the next one is split, and the first that [finish]
     does not close ends the work: what is open there is returned, with
     the goals after it as they are.  Where the proof of one part of a
     goal that a step split proves the goal itself, the other parts are
     dropped, or [k] implications among the assumptions could make [3^k]
     goals to finish.  [charge] is called for each step. *)
  val CS_SAFE_CLOSE_TAC :
    (unit -> unit) -> clasetLib.claset -> tactic -> tactic
  (* [search], which closes the goal or fails.  A second reading has the
     cited implications among its assumptions.  Where the safe steps split
     the goal at one of them, [search] runs on the parts as [finish] does
     above, but the first part that it leaves open fails the whole. *)
  val CS_SEARCH_APART :
    (unit -> unit) -> clasetLib.claset -> tactic -> tactic
  val CS_SAFE_STEP_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_CLARIFY_STEP_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_STEP_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_SLOW_STEP_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_INST_STEP_TAC : clasetLib.claset -> NTactical.ntactic

  val CS_FAST_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_SLOW_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_BEST_TAC : clasetLib.claset -> NTactical.ntactic
  (* The first result of the same searches, taking turns with the other
     searches of the invocation. *)
  val CS_FAST_TAC_IN_TURNS :
    searchTurns.turns -> clasetLib.claset -> tactic
  val CS_SLOW_TAC_IN_TURNS :
    searchTurns.turns -> clasetLib.claset -> tactic
  val CS_BEST_TAC_IN_TURNS :
    searchTurns.turns -> clasetLib.claset -> tactic
  val CS_SLOW_BEST_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_FIRST_BEST_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_ASTAR_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_SLOW_ASTAR_TAC : clasetLib.claset -> NTactical.ntactic

  type budget_session
  datatype budget_outcome =
      BudgetProved of
        {result : goal list * validation, session : budget_session}
    | BudgetExhausted
    | BudgetYielded of
        {kind : searchBudget.kind, usage : searchBudget.usage,
         session : budget_session}
    | BudgetLimitReached of
        {kind : searchBudget.kind, usage : searchBudget.usage}

  (* A resumable, budgeted run of the first-best engine.  A yield keeps
     the frontier and any candidate awaiting replay.  The heap survives a
     candidate result, so a failed reconstruction advances to another
     candidate.  Each replay attempt charges one normalization work unit,
     then checks every step with Tactical.VALID in the supplied proof
     context. *)
  val CS_FIRST_BEST_SESSION :
    searchBudget.budget -> clasetLib.claset -> goal -> Context.t ->
    budget_session
  val RESUME_FIRST_BEST_SESSION : budget_session -> budget_outcome

  val CS_DEPTH_SOLVE_TAC :
    {dup : bool} -> int -> clasetLib.claset -> NTactical.ntactic
  (* A one-shot depth stage. Repeating it after a limit restarts its
     frontier, and the repeated scans charge the same invocation budget. *)
  val CS_DEPTH_SOLVE_TAC_BUDGETED :
    searchBudget.budget -> {dup : bool} -> int ->
    clasetLib.claset -> tactic
  type depth_session
  datatype depth_outcome =
      DepthProved of
        {result : goal list * validation, session : depth_session}
    | DepthExhausted
    | DepthYielded of
        {kind : searchBudget.kind, usage : searchBudget.usage,
         session : depth_session}
  (* The lazy depth cursor and a candidate awaiting replay survive a
     yield. Initial safe saturation may repeat if it yields mid-pass. *)
  val CS_DEPTH_SESSION :
    searchBudget.budget -> {dup : bool} -> int ->
    clasetLib.claset -> goal -> Context.t -> depth_session
  val RESUME_DEPTH_SESSION : depth_session -> depth_outcome
  (* AUTO's single depth stage: defer loose steps as in DEEPEN, without
     deferring other orders of steps or increasing the bound. *)
  val CS_AUTO_DEPTH_TAC : {dup : bool} -> int -> clasetLib.claset -> tactic
  val CS_DEEPEN_TAC : clasetLib.claset ->
                      {start : int} -> NTactical.ntactic
end
