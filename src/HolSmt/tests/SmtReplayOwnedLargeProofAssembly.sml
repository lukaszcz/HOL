(* The ordinary owned O facade; proof/context engine remains in Core. *)
structure SmtReplayOwnedLargeProofAssembly :> SmtReplayOwnedLargeProofAssembly =
struct
  structure O = SmtReplayOwnedCompactApplication
  structure Core = SmtReplayOwnedLargeProofCore
  val _ = SmtReplayOwnedLargeProofCore.prepare
  type summary = Core.summary
  datatype plan = Plan of Core.plan
  datatype result = Result of Core.result
  fun prepare work {conversion,ordinal,check_type} =
    Plan (Core.prepare work
      {conversion = O.graph_conversion_for conversion,ordinal = ordinal,
       check_type = check_type})
  fun report (Plan core) = Core.report core
  fun execute work (Plan core) = Result (Core.execute work core)
  fun theorem_for work (Result core) = Core.theorem_for work core
  fun conversion_description_for (Result core) =
    let val description = Core.conversion_description_for core
    in {graph = #graph description,scope = #scope description,
        sources = #sources description,source = #source description,
        target = #target description} end
end
