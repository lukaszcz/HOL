signature clasetSearch =
sig
  type node = clasetGoal.node
  type expansion = node -> node seq.seq

  (* Zero or a negative value disables the frontier-search bound. *)
  val node_limit : int ref
  val node_count : unit -> int

  (* Each driver's first argument is the classical.trace level it reports
     at; a tactic reads it from its context with traceUtil.level_of
     clasetReplay.tracer. *)
  val DEPTH_SOLVE : traceUtil.level -> expansion -> expansion
  (* The size of the states a depth search expands before a fair search of
     what it has left begins beside it. *)
  val first_bound : int
  (* The work any step has, whatever the size of its state. *)
  val step_work : int
  (* As DEPTH_SOLVE, expanding the goal at the position [select] picks.  A
     state grown over one of its ancestors ([clasetGoal.grows_over]), or
     one that bound the unknown side of the equation it expanded to
     something other than the other side
     ([clasetGoal.rebinds_equation_side]), is put back until the rest of
     the search is exhausted.  So are the states [passed_over] offers: the
     search asks for them when an expansion's [states] are exhausted, and
     takes them up by the number of [open_steps] that led to them.
     [hopeless] says whether the state has a goal without a step at any
     value of its unknowns; such a state is given up.
     [going] is told at each state, once there are two searches, whether
     the fair one is there, and says whether the one that is there may go
     on.  It must let one of the two do so.
     [select_beside] is for a second such search: it has a share of the
     first one's work once the two choices have differed, and goes on for
     some time after the first has failed.  [going] takes it for a fair
     one. *)
  val CHECKED_DEPTH_SOLVE :
    traceUtil.level ->
    {select : node -> int,
     select_beside : (node -> int) option,
     waits : int -> node -> bool,
     hopeless : node -> bool,
     expand : int -> node ->
              {states : node seq.seq,
               passed_over :
                 unit -> {valued : node seq.seq,
                          open_steps : node seq.seq}},
     going : {fair : bool} -> bool} ->
    expansion
  (* Frontier searches offer the solutions of an expansion before
     continuing with the pending states on demand, so the caller may
     reject an entire batch, for example on replay failure. *)
  val BEST_FIRST : traceUtil.level -> (node -> bool) -> expansion -> expansion
  (* As BEST_FIRST by [expand], beside which, once it has done some work, a
     second best-first search by [decide] gets a share.  [decide] may take
     the goals in any order and drop a state that has no proof; [whole]
     says that no value of an unknown gives the state a step that [states]
     lacks.  Where that held of every state the second search expanded and
     it is exhausted without a solution, there is no proof, and the first
     ends too. *)
  val CHECKED_BEST_FIRST :
    traceUtil.level -> (node -> bool) ->
    {expand : expansion,
     decide : node -> {states : node seq.seq, whole : bool}} -> expansion
  val ASTAR : traceUtil.level -> (node -> bool) -> expansion -> expansion

  (* Node-limited searches may offer an exact proof of a settled
     last sibling before queueing all alternatives. This is a separate
     expansion, not a change to the order of the heap. On exhaustion
     they may also finish the last single goal from omitted introductions
     whose premises hold by assumption. *)
  type finish =
    {fact : node -> (unit -> node option) option,
     single : node -> {states : node seq.seq,
                       omitted : unit -> node seq.seq option},
     close : node -> node option}
  val BEST_FIRST_BY :
    finish -> traceUtil.level -> (node -> bool) ->
    expansion -> expansion
  val CHECKED_BEST_FIRST_BY :
    finish -> traceUtil.level -> (node -> bool) ->
    {expand : expansion,
     decide : node -> {states : node seq.seq, whole : bool}} -> expansion
  val ASTAR_BY :
    finish -> traceUtil.level -> (node -> bool) ->
    expansion -> expansion

  type frontier_session
  datatype frontier_outcome =
      FrontierResult of {node : node, session : frontier_session}
    | FrontierExhausted
    | FrontierYielded of
        {kind : searchBudget.kind, usage : searchBudget.usage,
         session : frontier_session}

  (* The budgeted frontier keeps the heap, visited set, and a partially
     consumed child sequence across yields; it does not read [node_limit].
     A budget cutoff raised inside the supplied expansion also yields, and
     resuming retries the cut-off pull.  Extend the same budget before
     resuming a yield. *)
  val new_best_session :
    traceUtil.level -> searchBudget.budget -> (node -> bool) -> expansion ->
    node -> frontier_session
  val resume_frontier : frontier_session -> frontier_outcome

  (* One bound with DEEPEN's loose-step schedule, keeping all orders of
     steps from the start. [bounded] reports steps as for DEEPEN. *)
  val AUTO_DEPTH : ((node -> unit) -> int -> expansion) -> int -> expansion

  (* [DEEPEN level (inc, limit) bounded start] runs [bounded] at bounds
     start, start + inc, ..., up to [limit].  Once one bound has a result,
     all of that bound's results are retained and no later bound is
     attempted.  [inc] must be positive.  [bounded] calls its first
     argument for each step it tries, with the state. *)
  (* While a pass has not asked about leaving out any steps, it may
     repeat a failed branch by accounting for the work between two
     successful marks instead of making exactly those steps again. *)
  type receipt =
    {mark : unit -> Arbnum.num option, replay : Arbnum.num -> unit}
  (* An independent turn after an exhausted first bound. Its failure
     or exhaustion resumes the ordinary schedule, with its spent work. *)
  val DEEPEN_SHARED :
    node seq.seq -> traceUtil.level -> int * int ->
    (receipt option -> (node -> unit) -> int -> expansion) -> int -> expansion
  val DEEPEN_BESIDE :
    node seq.seq -> traceUtil.level -> int * int ->
    ((node -> unit) -> int -> expansion) -> int -> expansion
  val DEEPEN :
    traceUtil.level -> int * int -> ((node -> unit) -> int -> expansion) ->
    int -> expansion
end
