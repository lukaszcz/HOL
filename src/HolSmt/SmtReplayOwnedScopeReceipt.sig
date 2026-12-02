(* Same invocation; each body scope comes from a genuine closure path. *)
signature SmtReplayOwnedScopeReceipt =
sig
  type receipt
  val root : SmtReplayInvocationWork.portfolio -> receipt
  val body : SmtReplayInvocationWork.portfolio -> receipt ->
    SmtReplayGraph.closure_child -> receipt
  (* Only an actual backend open_binders/open_bindings origin can issue
     this proof-binding frame. No caller G.scope or new Source is supplied.
     The frame grants no Source fact or native binder admission. *)
  val binding : SmtReplayInvocationWork.portfolio -> receipt ->
    'a SmtLib_GraphBackend.binding_origin -> receipt
  val description_for : receipt ->
    {graph : SmtReplayGraph.graph,root : SmtReplayGraph.scope,
     scope : SmtReplayGraph.scope,sources : SmtReplaySource.sources}
  (* Policy routes debit the explicit policy meter instead of int Work. *)
  val root_with_policy : SmtReplayInvocationWork.portfolio -> receipt
  val body_with_policy : SmtReplayInvocationWork.portfolio -> receipt ->
    SmtReplayGraph.closure_child -> receipt
  val binding_with_policy : SmtReplayInvocationWork.portfolio -> receipt ->
    'a SmtLib_GraphBackend.binding_origin -> receipt
  val description_with_policy_for : SmtReplayInvocationWork.portfolio ->
    receipt ->
    {graph:SmtReplayGraph.graph,root:SmtReplayGraph.scope,
     scope:SmtReplayGraph.scope,sources:SmtReplaySource.sources,
     limits:SmtReplayResourcePolicy.semantic_policy}
end
