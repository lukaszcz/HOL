(* The genuine parser factory's original Work association, not a proof. *)
signature SmtReplayOwnedParserValue =
sig
  type owner
  val create : SmtReplayInvocationWork.portfolio ->
    {graph:SmtReplayGraph.graph,scope:SmtReplayGraph.scope,
     import_limit:SmtReplayResourcePolicy.limit,
     literal_limit:SmtReplayResourcePolicy.limit,
     binder_limit:SmtReplayResourcePolicy.limit} -> owner
  val factory_for : SmtReplayInvocationWork.portfolio -> owner ->
    SmtLib_GraphBackend.value_backend
  val close : owner -> unit
end
