(* Compact application transport owns no new Source or Work allowance. *)
signature SmtReplayOwnedCompactApplication =
sig
  type plan
  val prepare : SmtReplayInvocationWork.portfolio ->
    {source : SmtReplayOwnedTransport.focus,
     leaves : (int * SmtReplayOwnedTransport.conversion) list,
     check_type : Type.hol_type -> unit} -> plan
  val graph_conversion_for : plan -> SmtReplayCanonGraph.graph_conversion
end
