(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtReplayProof =
sig
  type block
  type edge
  type closed_conversion
  (* Local typed equality leaf; requires identical cached type IDs. *)
  val record_typed_conversion : SmtReplayGraph.graph ->
    SmtReplayGraph.scope ->
    {source : SmtReplayGraph.node,source_view : SmtReplayGraph.source,
     target : SmtReplayGraph.node,target_view : SmtReplayGraph.source,
     theorem : Thm.thm,template_limit : int} -> closed_conversion
  val conversion_source : closed_conversion -> SmtReplayGraph.node
  val conversion_target : closed_conversion -> SmtReplayGraph.node
  val freeze_with_conversions : SmtReplayGraph.graph ->
    {scope : SmtReplayGraph.scope,roots : SmtReplayGraph.node list,
     sources : SmtReplayGraph.node list,
     conversions : closed_conversion list,template_limit : int} -> block
  (* Legacy terminal rung only. Freeze, compact guard and re-freeze share
     this rung's admission; the fixed routes keep their limits. *)
  val freeze_with_steering_conversions : SmtReplayGraph.graph ->
    {scope : SmtReplayGraph.scope,roots : SmtReplayGraph.node list,
     sources : SmtReplayGraph.node list,
     conversions : closed_conversion list,template_limit : int} -> block
  val prepare_needed_sources_with_conversions : SmtReplayGraph.graph ->
    {scope : SmtReplayGraph.scope,roots : SmtReplayGraph.node list,
     sources : SmtReplayGraph.node list,
     conversions : closed_conversion list,template_limit : int} -> block
  val conversion : block -> closed_conversion -> edge

  (* Reserve binder-frame and schema variables in the graph before freeze.
     Roots include all nodes used by retained successful schemas. Sources
     are recorded Boolean occurrences, with order and duplicates intact. *)
  val freeze : SmtReplayGraph.graph ->
    {scope : SmtReplayGraph.scope, roots : SmtReplayGraph.node list,
     sources : SmtReplayGraph.node list, template_limit : int} -> block
  val name : block -> SmtReplayGraph.node -> Term.term
  val context : block -> Term.term
  (* Original retained block ceiling; active accessor, no budget renewal. *)
  val template_limit : block -> int
  val scope : block -> SmtReplayGraph.scope
  val sources : block -> SmtReplayGraph.node list
  val source : block -> int -> edge
  val definition : block -> SmtReplayGraph.node -> edge
  (* Expose an application/operator spine through checked constructor
     equations. Operands stay named; a binder head remains opaque. *)
  val constructor : block -> SmtReplayGraph.node -> edge

  (* Validate the actual small hypotheses before lifting into the common
     context. Only source facts and constructor definitions are admitted. *)
  val checked : block -> Thm.thm -> edge
  val theorem : block -> edge -> Thm.thm
  (* Return |- D ==> C, caching the balanced context/projections and closed
     law for realization. Sparse actual Hyp is captured before lifting;
     original occurrence queries remain available on the unchanged edge. *)
  val assemble : block -> edge -> Thm.thm
  val compose : block -> (Thm.thm list -> Thm.thm) -> edge list -> edge

  (* A block is realized once, after its common context is discharged.
     The target is a Boolean graph node, not an expanded term template. *)
  val realize : block -> SmtReplayGraph.node -> edge -> Thm.thm
  (* Earlier completed blocks can prove recorded source occurrences.
     Witness endpoints must be exact retained pointers and their hypotheses
     must be canonical frozen source facts. No expanded INST is performed
     on these witnesses. NONE retains the ordinary source assumption. *)
  val realize_with_sources : block -> SmtReplayGraph.node -> edge ->
    (int * SmtReplayGraph.node -> Thm.thm option) -> Thm.thm
  (* Realize a checked solver-only assignment resolution. Ordinary sources
     and the target retain exact original representatives; only recorded
     assignment sources may close by reflexivity after resolution. *)
  val realize_resolved : block -> SmtReplayResolve.resolution ->
    SmtReplayGraph.node -> edge -> Thm.thm
  (* Name physically shared applications outside binders and return the
     substitution that restores each source operand. *)
  val named_operands : (Term.term -> bool) -> Term.term ->
    (Term.term * (Term.term, Term.term) Lib.subst) option

end
