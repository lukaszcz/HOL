(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtReplayWrapperSession =
sig
  type session
  val discover : SmtReplaySource.sources ->
    (SmtReplaySource.sources -> SmtLib_GraphPreprocess.validation) -> session
  val discover_with_work : SmtReplaySource.sources ->
    (SmtReplaySource.sources ->
      {work : SmtReplayInvocationWork.portfolio,
       preprocessing : SmtLib_GraphPreprocess.validation}) ->
    session * SmtReplayInvocationWork.portfolio
  val discover_with_policy : SmtReplayInvocationWork.portfolio ->
    SmtReplaySource.sources ->
    (SmtReplaySource.sources -> SmtLib_GraphPreprocess.validation) -> session
  val graph : session -> SmtReplayGraph.graph
  val scope : session -> SmtReplayGraph.scope
  val sources : session -> SmtReplaySource.sources
  val preprocessing : session -> SmtLib_GraphPreprocess.validation
  val processed_goal : session -> Abbrev.goal
  val close : session -> unit
end
