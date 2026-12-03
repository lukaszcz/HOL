(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtLib_GraphSourcePortfolio =
sig
  type fact
  type validation
  val original : SmtReplaySource.sources -> int -> fact
  val closed : SmtReplayGraph.graph -> SmtReplayGraph.scope ->
    {theorem : Thm.thm, holes : Term.term list,
     operands : SmtReplayGraph.node list, template_limit : int} -> fact
  val closed_facts : validation -> SmtReplayProof.closed_fact list
  val template_limit : validation -> int
  val conversions : validation -> SmtReplayProof.closed_conversion list
  val endpoint : fact -> SmtReplayGraph.node
  val original_sources : validation -> SmtReplaySource.sources
  val processed_assumptions : validation -> SmtReplayGraph.node list
  val processed_denied_goal : validation -> SmtReplayGraph.node
  val processed_goal : validation -> Abbrev.goal
  val roots : validation -> SmtReplayGraph.node list
  val assembler : validation -> SmtReplayProof.block ->
    SmtReplayGraph.node -> SmtReplayProof.edge option
  val originals_with_policy : SmtReplayInvocationWork.portfolio ->
    {assumptions:fact list,denied:fact}
  val validate_portfolio_with_policy : SmtReplayInvocationWork.portfolio ->
    {assumptions:fact list,goal:SmtReplayGraph.node,denied:fact} -> validation
  (* Construction and each returned query own a separate Work action.
     Original/recorded/closed-conversion facts use actual reserved leaves. *)
  val assembler_with_policy : SmtReplayInvocationWork.portfolio ->
    validation -> SmtReplayProof.block ->
    SmtReplayGraph.node -> SmtReplayProof.edge option
end
