signature linarithReplay =
sig
  type config = linarithData.linarith_config

  (* Replays one certificate; the theorem list is what its Asm nodes
     index.  This, refute and refute_budgeted take first the
     linarith.trace level to report at; the tactics they return and the
     forward entries read it from their context. *)
  val mkthm :
    traceUtil.level -> Thm.thm list -> linarithSolve.injust -> Thm.thm

  (* Allow the operator search to precede a newly affordable split.
     Both forcing the split and replay use the original budget. *)
  val refutation :
    traceUtil.level -> searchBudget.budget option -> config ->
    Term.term list -> Term.term -> Abbrev.tactic option linarithSolve.attempt

  (* As refutation, noting a refusal that ignored disequalities because
     the split limit was exceeded. Such a failure need not persist under
     fewer assumptions. *)
  val refutation_noting :
    (unit -> unit) -> traceUtil.level -> searchBudget.budget option ->
    config -> Term.term list -> Term.term ->
    Abbrev.tactic option linarithSolve.attempt

  (* For auxiliary proofs that determine how a larger problem is
     rewritten or split. As above, without retrying a certificate on
     schematic atoms. The forward helpers also use this path. *)
  val supporting_refutation :
    (unit -> unit) -> traceUtil.level -> searchBudget.budget option ->
    config -> Term.term list -> Term.term ->
    Abbrev.tactic option linarithSolve.attempt

  (* For a trial with positive linear num comparisons and the stock
     natural instance. Check for registry changes between search and
     replay and between nodes, not within a conversion. *)
  val registered_refutation :
    traceUtil.level -> searchBudget.budget -> Term.term list -> Term.term ->
    Abbrev.tactic option linarithSolve.attempt

  (* refute config assumptions conclusion searches for a certificate
     refuting those terms and returns the tactic that replays it, so
     the tactic must be applied to the goal they were taken from.  The
     terms are used as given: preprocessing is the caller's.  NONE is
     "no certificate", which for a caller that can still split the goal
     is not yet a failure; a genuine error is raised. *)
  val refute :
    traceUtil.level -> config -> Term.term list -> Term.term ->
    Abbrev.tactic option

  datatype refutation_outcome =
      RefutationReady of Abbrev.tactic
    | RefutationExhausted
    | RefutationLimitReached of
        {kind : searchBudget.kind, usage : searchBudget.usage}

  (* A ready tactic is a certificate awaiting replay, not a proof.  It
     charges the same budget while reconstructing the justification. *)
  val refute_budgeted :
    traceUtil.level -> searchBudget.budget -> config -> Term.term list ->
    Term.term -> refutation_outcome

  val fwd_prove_in :
    Context.t -> config -> Thm.thm list -> Term.term -> Thm.thm

  datatype budget_outcome =
      ReplayProved of Thm.thm
    | ReplayExhausted
    | ReplayLimitReached of
        {kind : searchBudget.kind, usage : searchBudget.usage}

  (* Shares the caller's budget with certificate search.  A result is
     proved only after kernel replay and support discharge complete.
     The replay tactic runs in the given context, so a nested side
     proof passes the enclosing tactic's own. *)
  val fwd_prove_budgeted_in :
    Context.t -> searchBudget.budget -> config -> Thm.thm list ->
    Term.term -> budget_outcome
end
