(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtLib_GraphPreprocess =
sig
  type validation

  (* Use the SAME already admitted original Source map. This does not
     execute an opaque tactic validation or grant additional assumptions. *)
  val discover_from_sources : SmtReplayGraph.graph ->
    SmtReplayGraph.scope -> SmtReplaySource.sources ->
    {import_limit : int,revisit : bool,
     check_type : Type.hol_type -> unit,
     conversion : SmtReplayGraph.node ->
       SmtReplayCanonGraph.graph_schema option} -> validation
  (* General checked dependency catalog; original source prefix unchanged. *)
  val from_portfolio : SmtLib_GraphSourcePortfolio.validation -> validation

  val original_sources : validation -> SmtReplaySource.sources
  val processed_goal : validation -> Abbrev.goal
  val processed_assumptions : validation -> SmtReplayGraph.node list
  val processed_denied_goal : validation -> SmtReplayGraph.node
  val source_nodes : validation -> SmtReplayGraph.node list
  val roots : validation -> SmtReplayGraph.node list
  (* Opaque closed auxiliaries are reserved before the common P freeze. *)
  val closed_facts : validation -> SmtReplayProof.closed_fact list
  val conversions : validation -> SmtReplayProof.closed_conversion list
  val template_limit : validation -> int option

  (* Include roots and original source_nodes before freezing replay's block.
     Parsed processed assertions use these derived edges; they must not be
     added as fresh ordinary source assumptions. Other reserved closed laws
     and checked local scope assumptions may share the block. The returned
     assembler owns a block-local cache. *)
  val assembler : validation -> SmtReplayProof.block ->
    SmtReplayGraph.node -> SmtReplayProof.edge option

  (* Actual policy portfolio assembly, with native contract from block. *)
  val assembler_with_policy : SmtReplayInvocationWork.portfolio ->
    validation -> SmtReplayProof.block ->
    SmtReplayGraph.node -> SmtReplayProof.edge option

end
