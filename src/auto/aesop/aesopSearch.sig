signature aesopSearch =
sig
  type cgoal = clasetGoal.cgoal
  type store = clasetMeta.store
  type tree = aesopTree.tree
  type gid = aesopTree.gid
  type tactic = Abbrev.tactic

  type aesop_config = {max_rapps : int, max_depth : int}
  val default_config : aesop_config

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

  type budget_session
  datatype resume_outcome =
      ResumedFinished of search_outcome
    | ResumedYielded of
        {kind : searchBudget.kind, usage : searchBudget.usage,
         session : budget_session}
    | ResumedLimitReached of
        {kind : searchBudget.kind, usage : searchBudget.usage}

  (* Deterministic normalisation-and-safe saturation.  The [_in] forms
     carry the caller's proof context to rendered tactic rules, including
     lazy alternatives and resumed sessions; [new_budget_session]
     snapshots once at its entry.  [safe_frontier] returns the residual
     goals. *)
  val safe_saturate_in :
    Context.t ->
    {max_depth : int, rules : rule_source} -> tree -> safe_outcome
  val safe_frontier : tree -> (gid * cgoal) list

  (* The goals that the first of the rules that is safe and applies makes
     of the goal, but for those that are closed at once, or none if it does
     not split it. *)
  val safe_pieces :
    Context.t -> aesopRule.rule list -> Abbrev.goal -> Abbrev.goal list

  (* Best-first normalisation/safe/unsafe search.  [safe_goals] runs a
     fresh safe-only saturation of the original goal and returns its exact
     residual frontier, as [safe_frontier] would.  That is a second search,
     so it is deferred: a caller that only needs to know the search failed
     never pays for it.  Not memoised -- each application recomputes. *)
  val search_in :
    Context.t -> aesop_config -> rule_source -> tree -> search_outcome
  (* The session applies every rule with the budget's charger, and the
     rule source receives the budget to charge its own work, such as
     candidate retrieval.  An unbudgeted search applies its rules with
     [searchBudget.free_charger].  A candidate yield retains the goal/rule
     generation and the next unexamined alternative: extend the same
     budget, then resume this session.  Any other limit is terminal.  A
     change to the registered tactic rules restarts the search, keeping
     the budget. *)
  val new_budget_session :
    searchBudget.budget -> aesop_config ->
    (searchBudget.budget -> rule_source) -> tree -> budget_session
  val new_budget_session_in :
    Context.t -> searchBudget.budget -> aesop_config ->
    (searchBudget.budget -> rule_source) -> tree -> budget_session
  val resume_budget_session : budget_session -> resume_outcome

  (* As above, for sources such as aesopLib's built from the standard
     closers and claset steps. After ordinary exhaustion the search can
     run an ambiguous safe closer or matching elimination again as an
     unsafe rule. Those steps must be repeatable and enumerate finite,
     homogeneous alternatives. A Candidate cutoff while scheduling the
     retries is resumable too. The ordinary entry points do not require
     these properties of caller-supplied steps. *)
  (* The predicate takes the depth-limited flag and decides whether
     to recover choices now or leave the work to another search. *)
  val search_choices_in :
    (bool -> bool) -> Context.t -> aesop_config -> rule_source -> tree ->
    search_outcome
  val new_choice_session_in :
    Context.t -> searchBudget.budget -> aesop_config ->
    (searchBudget.budget -> rule_source) -> tree -> budget_session

  (* Select the winning forest of a proved tree and merge its final stores.
     Replay is exact: a failure after search success is an engine error. *)
  val extract : tree -> clasetReplay.grounded_script
  val REPLAY_TAC : tree -> tactic
end
