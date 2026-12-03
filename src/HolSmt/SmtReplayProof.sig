(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtReplayProof =
sig
  type block
  type edge
  (* This opaque closed auxiliary is NOT an original Source occurrence.
     Its original theorem must match genuine recorded graph syntax. *)
  type closed_fact
  type closed_conversion
  (* SAME-engine Source-bearing result; separate from closed equality cuts.
     Only genuine sparse edge metadata derives ordered actual block slots. *)
  type source_realization
  val source_realization_data_for : SmtReplayInvocationWork.portfolio ->
    source_realization ->
    {graph : SmtReplayGraph.graph,root : SmtReplayGraph.scope,
     scope : SmtReplayGraph.scope,frame : SmtReplayOwnedScopeReceipt.receipt,
     original_sources : SmtReplaySource.sources,target : SmtReplayGraph.node,
     source_occurrences : (int * SmtReplayGraph.node) list,
     template_limit : int}
  val source_realization_theorem_for : SmtReplayInvocationWork.portfolio ->
    source_realization -> Thm.thm
  val discharge_source_receipt_with_work :
    SmtReplayInvocationWork.portfolio -> source_realization ->
    SmtReplayGraph.node -> source_realization
  (* Private realized endpoint cuts; ordinary demanded roots still expand.
     The original variant derives ALL ordinary Sources from SAME W/S. *)
  type realization_frontier
  (* Genuine final replay keeps the original ordered S prefix. Extra
     local/law/obligation slots are checked ordinary block Sources and are
     never promoted to original occurrences or a fresh owner. Root only. *)
  val prepare_original_realization_frontier_with_extras :
    SmtReplayInvocationWork.portfolio ->
    {roots : SmtReplayGraph.node list,
     additional_sources : SmtReplayGraph.node list,
     closed_facts : closed_fact list,conversions : closed_conversion list} ->
    realization_frontier
  (* Owns one action; derives original S prefix internally at this genuine
     descendant body/binding frame. Extra slots remain ordinary Sources. *)
  val prepare_scoped_original_realization_frontier :
    SmtReplayInvocationWork.portfolio ->
    {frame : SmtReplayOwnedScopeReceipt.receipt,
     roots : SmtReplayGraph.node list,
     additional_sources : SmtReplayGraph.node list,
     closed_facts : closed_fact list,conversions : closed_conversion list} ->
    realization_frontier
  val realization_frontier_data_for : SmtReplayInvocationWork.portfolio ->
    realization_frontier ->
    {graph : SmtReplayGraph.graph,scope : SmtReplayGraph.scope,
     roots : SmtReplayGraph.node list,sources : SmtReplayGraph.node list,
     reachable : SmtReplayGraph.node list,atoms : SmtReplayGraph.node list,
     template_limit : int}
  (* Exact compact DATA, prospectively counted before naming/proof effects. *)
  val realization_frontier_footprint_for : SmtReplayInvocationWork.portfolio ->
    realization_frontier ->
    {raw:IntInf.int,inclusive:IntInf.int,leaves:IntInf.int}
  type realization_tables_plan
  val prepare_owned_realization_tables : SmtReplayInvocationWork.portfolio ->
    realization_frontier -> realization_tables_plan
  val freeze_owned_realization_tables_plan :
    SmtReplayInvocationWork.portfolio -> realization_tables_plan -> block
  (* Same authenticated tables, with actual-Hyp sparse Source realization.
     Does not repeat discovery, frontier admission or table preparation. *)
  val freeze_owned_needed_realization_tables_plan :
    SmtReplayInvocationWork.portfolio -> realization_tables_plan -> block
  val record_conversion : SmtReplayGraph.graph -> SmtReplayGraph.scope ->
    {source : SmtReplayGraph.node,source_view : SmtReplayGraph.source,
     target : SmtReplayGraph.node,target_view : SmtReplayGraph.source,
     theorem : Thm.thm,template_limit : int} -> closed_conversion
  (* Additive local typed equality leaf. Existing record_conversion
     remains Boolean-only; this path requires identical cached type IDs. *)
  val record_typed_conversion : SmtReplayGraph.graph ->
    SmtReplayGraph.scope ->
    {source : SmtReplayGraph.node,source_view : SmtReplayGraph.source,
     target : SmtReplayGraph.node,target_view : SmtReplayGraph.source,
     theorem : Thm.thm,template_limit : int} -> closed_conversion
  val conversion_source : closed_conversion -> SmtReplayGraph.node
  val conversion_target : closed_conversion -> SmtReplayGraph.node
  val freeze_with_conversions : SmtReplayGraph.graph ->
    {scope : SmtReplayGraph.scope,roots : SmtReplayGraph.node list,
     sources : SmtReplayGraph.node list,closed_facts : closed_fact list,
     conversions : closed_conversion list,template_limit : int} -> block
  val prepare_needed_sources_with_conversions : SmtReplayGraph.graph ->
    {scope : SmtReplayGraph.scope,roots : SmtReplayGraph.node list,
     sources : SmtReplayGraph.node list,closed_facts : closed_fact list,
     conversions : closed_conversion list,template_limit : int} -> block
  val conversion : block -> closed_conversion -> edge
  (* Closed-fact admission and policies; requires the theorem's native
     conclusion to be the EXACT representative. No alignment proof effect. *)
  val record_closed_exact : SmtReplayGraph.graph -> SmtReplayGraph.scope ->
    {node:SmtReplayGraph.node,theorem:Thm.thm,template_limit:int}
    -> closed_fact
  (* Same admission and exact original theorem, using ONLY already held
     genuine whole import/opened bridges instead of a first node anchor. *)
  val record_closed_from_import :
    SmtReplayGraph.graph -> SmtReplayGraph.scope ->
    {node : SmtReplayGraph.node,theorem : Thm.thm,template_limit : int}
    -> closed_fact
  val closed_node : closed_fact -> SmtReplayGraph.node
  val closed_original : closed_fact -> Thm.thm
  val closed : block -> closed_fact -> edge

  (* Reserve binder-frame and schema variables in the graph before freeze.
     Roots include all nodes used by retained successful schemas. Sources
     are recorded Boolean occurrences, with order and duplicates intact. *)
  val freeze : SmtReplayGraph.graph ->
    {scope : SmtReplayGraph.scope, roots : SmtReplayGraph.node list,
     sources : SmtReplayGraph.node list, template_limit : int} -> block
  (* Sparse preparation retains actual compact leaf Hyp instead of lifting
     each edge to the whole context. Only this opt-in stage supports exact
     needed-source inspection; dependency unions are not a Hyp certificate. *)
  val prepare_needed_sources : SmtReplayGraph.graph ->
    {scope : SmtReplayGraph.scope, roots : SmtReplayGraph.node list,
     sources : SmtReplayGraph.node list, template_limit : int} -> block
  (* Original ordered occurrence indices whose node names occur in actual
     compact Hyp. All duplicates of such a Source ID are retained. *)
  val needed_source_occurrences : block -> edge -> int list
  (* Classify actual used Source occurrences. NONE is an open premise;
     only clean CLOSED exact original witnesses become laws. An open
     cross-block witness declines until exact Hyp expansion is implemented. *)
  val needed_sources_using : block -> edge ->
    (int * SmtReplayGraph.node -> Thm.thm option) ->
    {needed : SmtReplayGraph.node list,
     laws : (SmtReplayGraph.node * Thm.thm) list}
  (* Discover actual R/current roots before this FINAL freeze. Graph-owned
     memoized names must be identical. Transfer the compact theorem without
     INST, retire the preparation block, and keep its original template cap.
     The entire original Source occurrence portfolio remains available. *)
  val refreeze_needed_sources : block ->
    {roots : SmtReplayGraph.node list,target : SmtReplayGraph.node,
     edge : edge} -> {block : block,edge : edge}
  (* Additive SAME-original-W sparse stage. Owns its actions; derives the
     original ordered prefix internally. No caller needed-array authority. *)
  val prepare_needed_sources_with_work :
    SmtReplayInvocationWork.portfolio ->
    {frame : SmtReplayOwnedScopeReceipt.receipt,
     roots : SmtReplayGraph.node list,
     additional_sources : SmtReplayGraph.node list,
     closed_facts : closed_fact list,conversions : closed_conversion list} ->
    block
  val needed_source_occurrences_with_work :
    SmtReplayInvocationWork.portfolio -> block -> edge -> int list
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
     original occurrence queries remain available on the unchanged edge.
     Owned finite callers use their existing active Work action. *)
  val assemble : block -> edge -> Thm.thm
  val dependencies : block -> edge -> int list
  val compose : block -> (Thm.thm list -> Thm.thm) -> edge list -> edge

  (* Close local source facts while the proof is still compact. A fresh
     block keeps the other recorded sources and constructor equations.
     All occurrences of the selected source nodes are removed; implication
     antecedents follow the requested index order. Retires the old block. *)
  val discharge_sources : block ->
    {indices : int list, body : SmtReplayGraph.node, edge : edge} ->
    {block : block, target : SmtReplayGraph.node, edge : edge}

  (* Owns one action. Removes selected occurrence indices only, retaining
     every unselected duplicate Source slot in its exact original order. *)
  val discharge_sources_with_work : SmtReplayInvocationWork.portfolio ->
    block -> {indices : int list,body : SmtReplayGraph.node,edge : edge} ->
    {block : block,target : SmtReplayGraph.node,edge : edge}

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
  val realize_resolved_with_sources : block -> SmtReplayResolve.resolution ->
    SmtReplayGraph.node -> edge ->
    (int * SmtReplayGraph.node -> Thm.thm option) -> Thm.thm
  (* Only exact indexed CLOSED checked current images may discharge changed
     nonassignment Sources. Every other Source and target stays unchanged.
     Ordinary supplied witnesses retain the original endpoint/Hyp contract.
     The original ordered Source occurrence inventory is never replaced. *)
  val realize_resolved_with_closed_sources : block ->
    SmtReplayResolve.resolution -> SmtReplayGraph.node -> edge ->
    (int * Thm.thm) list ->
    (int * SmtReplayGraph.node -> Thm.thm option) -> Thm.thm
  (* Fixed public-kernel recipes for a separately owned finite planner.
     These are ordinary block edges, NOT a Work debit/admission receipt. *)
  datatype compact_primitive = ReflexiveName of SmtReplayGraph.node
    | Symmetry | Transitivity | Congruence | EqualityMP
    | ApplyNamedArgument of SmtReplayGraph.node | ImplicationMP
  type primitive_plan
  val prepare_primitive : SmtReplayInvocationWork.portfolio ->
    block -> compact_primitive -> edge list -> primitive_plan
  val execute_primitive : SmtReplayInvocationWork.portfolio ->
    primitive_plan -> edge

  (* Genuine finite SAME-block conjunction projection. All actual inputs
     are checked before a live metadata-only NONE. A successful opaque
     plan quotes its entire fixed/Boolean kernel programme before any new
     proof rule. Both calls run inside the caller's existing Work action.
     Source occurrences remain intact; only genuine used edges and their
     constructor equations contribute to the returned edge dependencies. *)
  type boolean_projection_plan
  val prepare_boolean_projection : SmtReplayInvocationWork.portfolio ->
    block ->
    {target:SmtReplayGraph.node,premises:(SmtReplayGraph.node * edge) list} ->
    boolean_projection_plan option
  val execute_boolean_projection : SmtReplayInvocationWork.portfolio ->
    boolean_projection_plan -> edge

  (* One-shot closed binder-free schema INST. The actual substitution
     must replace typed variables by authentic SAME-block named variables.
     Both methods run inside the existing SAME-original Work action. *)
  type closed_named_inst_plan
  val prepare_closed_named_inst : SmtReplayInvocationWork.portfolio ->
    block -> {substitution:(Term.term,Term.term) Lib.subst,theorem:Thm.thm} ->
    closed_named_inst_plan
  val execute_closed_named_inst : SmtReplayInvocationWork.portfolio ->
    closed_named_inst_plan -> edge
  (* Receipt-owned open-Hyp cuts with actual support occurrence promotion. *)
  type source_cut_block
  val source_cut_block_for : SmtReplayInvocationWork.portfolio ->
    source_cut_block -> block
  val source_cut_edge_for : SmtReplayInvocationWork.portfolio ->
    source_cut_block -> source_realization -> edge
  val realize_source_cut_receipt : SmtReplayInvocationWork.portfolio ->
    source_cut_block -> SmtReplayGraph.node -> edge -> source_realization

  (* The captured CLOSED fact authenticates the complete ordered law;
     only its genuine outer implication shell can be exposed as syntax. *)
  type closed_law_spine
  val prepare_closed_law_spine : SmtReplayInvocationWork.portfolio ->
    {frame:SmtReplayOwnedScopeReceipt.receipt,fact:closed_fact,
     premises:SmtReplayGraph.node list,target:SmtReplayGraph.node} ->
    closed_law_spine
  (* Outside an action; count selects authentic stored shells only. *)
  val closed_law_spine_prefix_for : SmtReplayInvocationWork.portfolio ->
    closed_law_spine -> int -> closed_law_spine
  (* Same authentic rule frontier, prepared without minting native
     placeholders or proof effects. The footprint is exact compact DATA;
     freeze uses the SAME plan and its original ceiling. *)
  type source_cut_rule_plan
  val prepare_source_cut_rule_plan : SmtReplayInvocationWork.portfolio ->
    {frame : SmtReplayOwnedScopeReceipt.receipt,
     roots : SmtReplayGraph.node list,
     additional_sources : SmtReplayGraph.node list,
     closed_facts : closed_fact list,conversions : closed_conversion list,
     receipts : source_realization list,targets : SmtReplayGraph.node list,
     boolean : bool,congruence : bool} -> source_cut_rule_plan
  val prepare_source_cut_rule_law_plan : SmtReplayInvocationWork.portfolio ->
    {frame:SmtReplayOwnedScopeReceipt.receipt,
     roots:SmtReplayGraph.node list,
     additional_sources:SmtReplayGraph.node list,
     closed_facts:closed_fact list,conversions:closed_conversion list,
     receipts:source_realization list,targets:SmtReplayGraph.node list,
     boolean:bool,congruence:bool,laws:closed_law_spine list} ->
    source_cut_rule_plan
  val source_cut_rule_footprint_for : SmtReplayInvocationWork.portfolio ->
    source_cut_rule_plan ->
    {raw:IntInf.int,inclusive:IntInf.int,leaves:IntInf.int}
  val freeze_source_cut_rule_plan : SmtReplayInvocationWork.portfolio ->
    source_cut_rule_plan -> source_cut_block
  (* Actual bounded Source body is realized before GEN. This is a distinct
     proof result, not an ordinary SourceCompact/SourceRealization grant. *)
  type source_generalization_plan
  type source_generalization
  val prepare_source_generalization : SmtReplayInvocationWork.portfolio ->
    {source:source_realization,target:SmtReplayGraph.node}
    -> source_generalization_plan
  val execute_source_generalization : SmtReplayInvocationWork.portfolio ->
    source_generalization_plan -> source_generalization
  val source_generalization_data_for : SmtReplayInvocationWork.portfolio ->
    source_generalization ->
    {source:source_realization,target:SmtReplayGraph.node,
     variables:Term.term list,theorem:Thm.thm}
  val prepare_retained_source_cut_rule_block :
    SmtReplayInvocationWork.portfolio ->
    {frame : SmtReplayOwnedScopeReceipt.receipt,
     roots : SmtReplayGraph.node list,
     additional_sources : SmtReplayGraph.node list,
     closed_facts : closed_fact list,conversions : closed_conversion list,
     receipts : source_realization list,targets : SmtReplayGraph.node list,
     boolean : bool,congruence : bool} -> source_cut_block
  val source_cut_support_edges_for : SmtReplayInvocationWork.portfolio ->
    source_cut_block -> source_realization ->
    (SmtReplayGraph.node * edge) list

  (* Distinct policy plans cannot be passed to int-template native blocks.
     Each plan is owned by the actual original Work and lexical frame. *)
  type policy_realization_frontier
  val prepare_scoped_original_realization_frontier_with_policy :
    SmtReplayInvocationWork.portfolio ->
    {frame:SmtReplayOwnedScopeReceipt.receipt,
     roots:SmtReplayGraph.node list,additional_sources:SmtReplayGraph.node list,
     closed_facts:closed_fact list,conversions:closed_conversion list} ->
    policy_realization_frontier
  val realization_frontier_data_with_policy_for :
    SmtReplayInvocationWork.portfolio -> policy_realization_frontier ->
    {graph:SmtReplayGraph.graph,scope:SmtReplayGraph.scope,
     roots:SmtReplayGraph.node list,sources:SmtReplayGraph.node list,
     reachable:SmtReplayGraph.node list,atoms:SmtReplayGraph.node list,
     template_limit:SmtReplayResourcePolicy.limit}
  type policy_realization_tables_plan
  val prepare_owned_realization_tables_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_realization_frontier ->
    policy_realization_tables_plan

  (* The semantic policy is not native permission. This separate plan
     retains an actual finite NativeContract and measures the compact
     Context/H and named/generated Type portfolio before construction.
     Expanded Context/results are optional forecasts, not admission. *)
  type policy_native_freeze_plan
  val prepare_native_realization_freeze_with_policy :
    SmtReplayInvocationWork.portfolio ->
    {tables:policy_realization_tables_plan,
     contract:SmtReplayNativeContract.contract,
     profiles:SmtReplayGraph.policy_opaque_profile list,ordinal:int,
     check_type:Type.hol_type -> unit} -> policy_native_freeze_plan
  val freeze_owned_realization_tables_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_native_freeze_plan -> block
  val policy_native_block_owner_for : SmtReplayInvocationWork.portfolio ->
    block -> {graph:SmtReplayGraph.graph,scope:SmtReplayGraph.scope,
      contract:SmtReplayNativeContract.contract}

  (* Fixed binder-free compact rules, inside SAME original Work action.
     Actual native ceilings derive only from the block's retained NC. *)
  type policy_primitive_plan
  val prepare_primitive_with_policy : SmtReplayInvocationWork.portfolio ->
    block -> compact_primitive -> edge list -> policy_primitive_plan
  val execute_primitive_with_policy : SmtReplayInvocationWork.portfolio ->
    policy_primitive_plan -> edge
  val constructor_with_policy : SmtReplayInvocationWork.portfolio ->
    block -> SmtReplayGraph.node -> edge
  type policy_closed_named_inst_plan
  val prepare_closed_named_inst_with_policy :
    SmtReplayInvocationWork.portfolio -> block ->
    {substitution:(Term.term,Term.term) Lib.subst,theorem:Thm.thm} ->
    policy_closed_named_inst_plan
  val execute_closed_named_inst_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_closed_named_inst_plan -> edge
  (* Close compact law, then one simultaneous binder-free schema INST.
     Residues are actual retained representatives, never caller syntax. *)
  type policy_realization_plan
  type policy_source_realization
  val prepare_realization_with_policy : SmtReplayInvocationWork.portfolio ->
    block -> SmtReplayGraph.node -> edge -> policy_realization_plan
  val execute_realization_with_policy : SmtReplayInvocationWork.portfolio ->
    policy_realization_plan -> policy_source_realization
  val policy_source_realization_theorem_for :
    SmtReplayInvocationWork.portfolio -> policy_source_realization -> Thm.thm

  datatype policy_boolean_rule = PolicyImplicationMP | PolicyConjunction
    | PolicyConjunctLeft | PolicyConjunctRight
  type policy_boolean_plan
  val prepare_boolean_primitive_with_policy :
    SmtReplayInvocationWork.portfolio -> block -> policy_boolean_rule ->
    edge list -> policy_boolean_plan
  val execute_boolean_primitive_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_boolean_plan -> edge
  val compact_profile_with_policy : SmtReplayInvocationWork.portfolio ->
    block -> Term.term ->
    {raw:IntInf.int,inc:IntInf.int,ann:IntInf.int,ty:IntInf.int}
  val native_type_weight_with_policy : SmtReplayInvocationWork.portfolio ->
    block -> Type.hol_type -> IntInf.int

  (* Fixed local ASSUME/SPEC/DISCH programme. Inputs are genuine owned graph
     ports and an authentic edge in this Block; no native theorem is supplied.
     Both entry points require the caller's existing Work action. *)
  type policy_local_specialize_plan
  val prepare_local_specialize_with_policy :
    SmtReplayInvocationWork.portfolio -> block ->
    {premise:{node:SmtReplayGraph.node,edge:edge},
     arguments:SmtReplayGraph.node list,target:SmtReplayGraph.node,
     profiles:SmtReplayGraph.policy_opaque_profile list,
     check_type:Type.hol_type -> unit} -> policy_local_specialize_plan
  val execute_local_specialize_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_local_specialize_plan ->
    closed_fact

  (* Pure revocation of an actual same-Work policy Block. All old edges and
     naming handles fail their ordinary active guard afterwards. No native
     proof, realization receipt, allowance or credit is produced. *)
  val retire_policy_block_for : SmtReplayInvocationWork.portfolio ->
    block -> unit

  (* Only a genuine same-Work realized contradiction can prepare the fixed
     original Source CCONTR/SYM/EQ_MP closure. Both operations require the
     caller's existing Work action. Legacy Source.close stays unchanged. *)
  type policy_source_close_plan
  val prepare_source_close_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_source_realization ->
    {profiles:SmtReplayGraph.policy_opaque_profile list,
     check_type:Type.hol_type -> unit} -> policy_source_close_plan
  val execute_source_close_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_source_close_plan -> Thm.thm

  (* A closed universal-elimination schema over actual named Block nodes.
     No premise theorem or source proof is accepted or manufactured here.
     The existing executor performs the same admitted ASSUME/SPEC/DISCH
     programme and returns its genuine closed fact. Caller owns the action. *)
  val prepare_local_specialize_schema_with_policy :
    SmtReplayInvocationWork.portfolio -> block ->
    {source:SmtReplayGraph.node,arguments:SmtReplayGraph.node list,
     target:SmtReplayGraph.node,
     profiles:SmtReplayGraph.policy_opaque_profile list,
     check_type:Type.hol_type -> unit} -> policy_local_specialize_plan

  (* Additive Source fragments; UNSEALED. The layout is
     minted/continued only by actual same-Work Block producers. *)
  type policy_scope_slot
  type policy_scope_layout
  type policy_scope_snapshot
  type policy_scope_replay_plan
  val initial_scope_layout_with_policy_for :
    SmtReplayInvocationWork.portfolio -> block -> policy_scope_layout
  val scope_layout_sources_with_policy_for :
    SmtReplayInvocationWork.portfolio -> policy_scope_layout ->
    (SmtReplayGraph.node * policy_scope_slot) list
  val same_scope_slot_with_policy_for :
    SmtReplayInvocationWork.portfolio ->
    policy_scope_slot -> policy_scope_slot -> bool
  val rebuild_scope_layout_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_scope_layout ->
    {append:SmtReplayGraph.node list,roots:SmtReplayGraph.node list,
     closed_facts:closed_fact list,conversions:closed_conversion list,
     ordinal:int,check_type:Type.hol_type -> unit} ->
    {block:block,layout:policy_scope_layout,appended:policy_scope_slot list}
  val capture_scope_snapshot_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_scope_layout ->
    {indices:int list,outputs:{body:SmtReplayGraph.node,edge:edge} list,
     check_type:Type.hol_type -> unit} -> policy_scope_snapshot
  val prepare_scope_replay_batch_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_scope_layout ->
    {snapshots:policy_scope_snapshot list,ordinal:int,
     check_type:Type.hol_type -> unit} -> policy_scope_replay_plan
  val execute_scope_replay_batch_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_scope_replay_plan ->
    {block:block,layout:policy_scope_layout,
     outputs:{snapshot:policy_scope_snapshot,
       targets:(SmtReplayGraph.node * edge) list} list}

  (* Root-only actual binder-free result production. No caller target map.
     Caller owns the same Work action as the existing fixed SPEC preparer. *)
  val prepare_inferred_local_specialize_with_policy :
    SmtReplayInvocationWork.portfolio -> block ->
    {premise:{node:SmtReplayGraph.node,edge:edge},
     arguments:SmtReplayGraph.node list,
     profiles:SmtReplayGraph.policy_opaque_profile list,
     check_type:Type.hol_type -> unit} -> policy_local_specialize_plan

  datatype policy_clause_tree = PolicyClauseFalse of SmtReplayGraph.node
    | PolicyClauseLiteral of
        {node:SmtReplayGraph.node,atom:SmtReplayGraph.node,negative:bool}
    | PolicyClauseOr of
        {node:SmtReplayGraph.node,left:policy_clause_tree,
         right:policy_clause_tree}

  type policy_unit_resolution_plan
  (* Caller owns the actual Work action. Source trees retain recorded
     occurrence boundaries; the separate target expansion is authenticated
     against that same actual root before any rule/callback is executed. *)
  val prepare_unit_resolution_with_policy :
    SmtReplayInvocationWork.portfolio -> block ->
    {premises:{tree:policy_clause_tree,edge:edge} list,
     target:policy_clause_tree,target_expanded:policy_clause_tree option,
     check_type:Type.hol_type->unit} -> policy_unit_resolution_plan
  val execute_unit_resolution_with_policy :
    SmtReplayInvocationWork.portfolio -> policy_unit_resolution_plan -> edge

end
