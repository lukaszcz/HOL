(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtReplayDefinitionEnvironment =
sig
  type environment
  type definition =
    {occurrence : int, stored : SmtReplayGraph.node,
     variable : SmtReplayGraph.node, residue : SmtReplayGraph.node,
     name_on_left : bool}
  datatype selection = Empty | Reflexive of definition list
    | Leaf of {variable : SmtReplayGraph.node, anchor : definition,
               definitions : definition list}
    | DuplicateSCC of
        {variable : SmtReplayGraph.node, anchor : definition,
         definitions : definition list, component : SmtReplayGraph.node list}
    | Unresolved of {definitions : int, variables : int, direct_self : int}
  datatype outcome = Resolved of SmtReplayResolve.resolution
    | RequiresWitness of selection
    | UnificationRefused of SmtReplayUnify.failure
    | ResolutionRefused of SmtReplayResolve.failure

  (* Metadata preparation. Sources are the complete ordered actual portfolio;
     needed is a caller-owned subset, not a theorem-dependency certificate.
     Only explicit SolverFlexible IDs grant assignment permission. *)
  val prepare : SmtReplayGraph.graph ->
    {scope : SmtReplayGraph.scope, allocated : SmtReplayGraph.node list,
     sources : SmtReplayGraph.node list, needed : SmtReplayGraph.node list,
     roots : SmtReplayGraph.node list} -> environment
  val definitions : environment -> definition list
  val selection : environment -> selection

  (* Index each variable ID by the members of its dependency component. *)
  val dependency_components : int list -> (int,int list) Redblackmap.dict ->
    (int,int Redblackset.set) Redblackmap.dict

  (* Explicit checked variable-only cycle/reflexivity route. The returned
     original closed REFL witnesses do NOT become assignment sources. All
     non-leaf non-variable/packed/ground cycles still require a witness.
     Sparse opt-in only: caller needed DATA comes from P actual compact Hyp.
     Every used ordinary Source and the preserved target stay unchanged. *)
  val resolve_needed_checked_variables : environment ->
    {preserved : SmtReplayGraph.node list,
     laws : (SmtReplayGraph.node * Thm.thm) list,
     admission : {metric : SmtReplayGraph.metric,limit : int,
                  check_type : Type.hol_type -> unit}} ->
    {outcome : outcome,
     reflexive_sources : (SmtReplayGraph.node * Thm.thm) list}
  (* For the Z3 definition owner, which uses native theorem instantiation. *)
  val resolve_needed_checked_variables_retaining_binders : environment ->
    {preserved : SmtReplayGraph.node list,
     laws : (SmtReplayGraph.node * Thm.thm) list,
     admission : {metric : SmtReplayGraph.metric,limit : int,
                  check_type : Type.hol_type -> unit}} ->
    {outcome : outcome,
     reflexive_sources : (SmtReplayGraph.node * Thm.thm) list}
end
