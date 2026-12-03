(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtReplayGraph =
sig
  type graph
  eqtype node
  eqtype scope
  datatype variable_kind = RigidSource | SolverFlexible | Generated | Bound
  datatype view =
      Variable of variable_kind * Term.term
    | Constant of KernelSig.kernelid
    | Application of node * node
    | OpaqueRetained
    | AdmittedBinder of {binder : node, body : node, frame : scope}
  datatype metric = RawNodes | BinderInclusiveNodes
  datatype variable_summary = Known of Term.term list | Unknown
  type source = {node : node, original : Term.term, bridge : Thm.thm}
  (* Recorded syntax views are constructed inside this graph, including
     application recipes. Discovery may call existing binder primitives;
     this operation is not whole-packet early resource admission. *)
  val record_opened_view : graph -> scope -> int -> node -> source
  (* Exact completed annotation DATA, not opened/raw origin or Work.
     Discovery records no-op syntax; bounded native measurement below
     makes no assertion about rewrite applicability or normalization.
     Counts preserve repeated child incidences; getters perform no scan. *)
  type opaque_profile
  val opaque_profile_data : graph -> scope -> opaque_profile ->
    {node : node,raw : int,inc : int,ann : IntInf.int,ty : IntInf.int,
     type_bytes : IntInf.int,types : Type.hol_type list}
  (* Actual bounded retained native syntax only. A matching sealed bound
     precedes ordinary body projection and observed annotation measurement.
     No graph view or theorem is created. The observer is used only during
     measurement, never by saved getters. No rewrite/Source permission. *)
  val profile_bounded_native_observed : graph -> scope ->
    {node:node,bound:SmtReplayImport.raw_bound,
     maximum:int,observe:unit -> unit} -> opaque_profile
  (* Cached-only actual import/opened pair for this exact term and target.
     No arbitrary public source pair, discovery or first-anchor replacement. *)
  val imported_opened_source : graph -> scope -> Term.term -> node ->
    source * source
  (* Canonical closure frames captured only at genuine NEW construction.
     Old abstraction has no actual body-frame argument and gets no record.
     Known rehomes retain original creation frames, never a raw origin. *)
  val recorded_abstraction : graph -> scope -> int ->
    {binder : node,body : node,body_frame : scope} -> node
  type closure_child
  type binder_closure
  val closure_root : graph -> scope -> node -> closure_child
  val closure_child_node : graph -> scope -> closure_child -> node
  val closure_child_binder : graph -> scope -> closure_child -> binder_closure
  val binder_closure : graph -> scope -> node -> binder_closure
  (* Optional DATA lookup for bounded schema readers. NONE only means no
     recorded constructor. *)
  val recorded_binder_closure : graph -> scope -> node -> binder_closure option
  val binder_closure_data : graph -> scope -> binder_closure ->
    {node : node,node_frame : scope,creation_node : node,
     declaring_scope : scope,binder : node,binder_term : Term.term,
     binder_frame : scope,body : node,body_frame : scope,rehomed : bool}
  val binder_closure_body : graph -> scope -> binder_closure -> closure_child
  val cached_opened_view : graph -> scope -> node -> source
  datatype origin = ImportedSource | ConstructedSyntax
  val origin : graph -> node -> origin
  (* First admitted exact source occurrence and its checked origin bridge. *)
  val source_anchor : graph -> node -> source option

  val new : unit -> graph
  val root_scope : graph -> scope
  (* Registry publication and retirement counter; DATA only. It gives no
     proof, syntax admission, lifetime grant or prior Work credit. *)
  val validation_revision : graph -> IntInf.int
  (* The same counter for unmetered graph indices; NONE on metered ones. *)
  val unpriced_validation_revision : graph -> IntInf.int option
  (* Close lexical/proof lifetimes without deleting admitted binder metadata.
     A closed scope is not visible from any scope. *)
  val close_scope : graph -> scope -> unit
  val scope_visible : graph -> scope -> scope -> bool
  (* Each binding maps a typed variable to its interpretation in this frame.
     The parent and every bound node must belong to this graph. *)
  val new_scope : graph -> scope -> (Term.term * node) list -> scope
  (* Copy actual lexical binding tables into a NEW construction child of
     the authentic construction ancestor. No old frame is revived. *)
  val new_construction_scope : graph ->
    {lexical : scope,construction : scope} -> scope
  val node_id : node -> int
  val scope_id : scope -> int
  val node_scope : graph -> node -> scope
  val type_id : graph -> node -> int
  val type_of : graph -> node -> Type.hol_type
  val representative : graph -> node -> Term.term
  val view : graph -> node -> view
  val variable : graph -> scope -> variable_kind -> Term.term -> node
  (* Parser binder: preserve lexical lookup separately from fresh HOL name. *)
  val fresh_bound_variable : graph -> scope -> Term.term -> node
  (* Parser-private solver declaration: keep the lexical term in the parser
     namespace and use this fresh representative for the owned node. *)
  val fresh_flexible_variable : graph -> scope -> Term.term -> node
  val constant : graph -> scope -> Term.term -> node
  (* Fixed Boolean grammar only. Debit preparation and prospective legacy
     table/type/scope work BEFORE each constructor. Caller separately prepays
     Term.mk_comb operand/type walks. Paid graphs retain their internal meter.
     These bookkeeping fees grant no proof/native admission authority. *)
  val implication_with_graph_debit : graph -> scope ->
    (IntInf.int -> unit) ->
    node list -> node -> node
  (* Typed declaration identity, independent of lexical aliases. Interns
     only Type metadata, without creating a variable or reserving its name. *)
  val declaration_variable_key : graph -> scope -> Term.term -> string * int
  (* Resolve environments without claiming an alpha source bridge. *)
  val resolve_variable : graph -> scope -> Term.term -> node
  (* Lexical aliases retain their owned kind; a declaration is the checked
     default when this name has no binding in the active environment. *)
  val resolve_reference : graph -> scope -> Term.term -> node -> node
  val application : graph -> scope -> node * node -> node

  (* The caller owns application/closure admission. This imports exposed
     application nodes up to its existing DAG contract and retains binders
     opaquely. Incomplete imports raise HOL_ERR and certify no absence fact.
     It never opens an abstraction while hashing or importing. *)
  (* Metadata-only preflight precedes the first new import theorem.
     Batches may plan every source before executing any source bridge. *)
  type import_plan
  val plan_imports : graph -> scope -> int -> Term.term list ->
    import_plan list
  val plan_import : graph -> scope -> int -> Term.term -> import_plan
  val execute_import : import_plan -> source
  val import : graph -> scope -> int -> Term.term -> source
  (* Retain an actual uninterpreted operand without opening its syntax.
     New leaves intern only the public result Type, with UNKNOWN size/FV.
     Existing imports may retain their precise metadata. The exact native
     REFLEXIVITY bridge supplies no rewrite authority. *)
  val retain_source : graph -> scope -> Term.term -> source
  (* Raw-size admission precedes dest_abs and bounded alpha comparison.
     Nested binders are admitted under the same enclosing raw-size limit. *)
  val admit_binder : graph -> scope -> int -> Term.term -> source
  (* Parser-owned binders: the graph body must already be bounded and must
     contain no opaque node before construction of the HOL abstraction. *)
  val abstraction : graph -> scope -> int -> node * node -> node

  (* Closed, checked equality; IDs and pointer identity never establish a
     semantic rewrite. Opaque independent residues cannot be aligned. *)
  val equality : graph -> node * node -> Thm.thm
  (* Preserve owned variable IDs when a completed bounded block returns to
     an ancestor frame. Closed admitted binders remain retained atoms;
     applications use checked local congruence. Unknown dependencies cannot
     authorize a frame change. *)
  val rehome : graph -> scope -> node -> source
  val reachable : graph -> node list -> node list
  (* Enclosing proof blocks treat completed admitted binders as atoms. *)
  val block_reachable : graph -> node list -> node list
  val dag_nodes : graph -> node list -> int
  (* Saturates at limit + 1; NONE means an opaque node has unknown size. *)
  val unfolded_nodes : graph -> metric -> int -> node -> int option
  val unfolded_nodes_observed : (unit -> unit) -> graph -> metric -> int ->
    node -> int option
  (* Computed on demand over reachable IDs. Unknown is never closed. *)
  val free_variables : graph -> node -> variable_summary
  (* Identity/ownership-preserving version; NONE is an unknown opaque view. *)
  val free_variable_nodes : graph -> node -> node list option
  (* Optional query-local cost attribution, not proof/admission evidence.
     Compare counts scalar key comparisons (including list items).
     Excluded reports each materialized exclusion list; Visited reports the
     lists retained as fresh visited keys. Variable reports output-map writes
     by node ID; Type reports canonical type-ID reads for typed output keys.
     These are logical entries/items, not native heap bytes or a constant-time
     claim for maps, strings, type admission or public kernel primitives.
     No observer or full dependency set is retained at graph nodes. *)
  datatype dependency_event = DependencyVisit | DependencyCompare
    | DependencyExcluded of int list | DependencyVisited of int list
    | DependencyVariable of int
  val free_variable_nodes_observed : (dependency_event -> unit) ->
    graph -> node -> node list option

  (* Reserve admitted frame/schema variables before allocating placeholders.
     Known source variables and solver names are reserved automatically.
     An opaque source object's uninspected free names need not be reserved:
     closed simultaneous realization inserts it without recursive subst. *)
  val reserve_names : graph -> Term.term list -> unit
  (* Exact graph-owned placeholder/node pairs are already reserved.
     Other schema holes retain ordinary name-collision checks. No allocation. *)
  val reserve_schema_holes : graph -> (Term.term * node) list -> unit
  val placeholder : graph -> node -> Term.term
(* Graph-owned placeholder planning and one-shot publication. *)
type placeholder_plan
(* Additive SAME-meter planner. Each instruction is paid before its effect;
   Refusal retains its diagnostic and successful prefix. Costs include paid
   future mint/finish reservations: do NOT charge plan_cost again. *)
val plan_placeholders_with_meter : graph ->
  ReplayRedblackPrivateWork.scope_meter ->
  {nodes : node list} -> placeholder_plan
val placeholder_plan_bindings :
  placeholder_plan -> (node * string * Type.hol_type) list

(* Exact input order, held cached terms and newly minted terms. *)
val mint_placeholder_terms : graph -> placeholder_plan ->
  (node * Term.term) list

  (* Explicit optional import ceiling; same exposed application-DAG
     metric as old import, abstractions opaque. No default or Work grant. *)
  type policy_import_plan
  val plan_imports_with_policy : graph -> scope ->
    SmtReplayResourcePolicy.limit -> Term.term list -> policy_import_plan list
  val plan_import_with_policy : graph -> scope ->
    SmtReplayResourcePolicy.limit -> Term.term -> policy_import_plan
  val execute_import_with_policy : policy_import_plan -> source
  val import_with_policy : graph -> scope ->
    SmtReplayResourcePolicy.limit -> Term.term -> source

  val abstraction_with_policy : graph -> scope ->
    SmtReplayResourcePolicy.limit -> node * node -> node
  val recorded_abstraction_with_policy : graph -> scope ->
    SmtReplayResourcePolicy.limit ->
    {binder:node,body:node,body_frame:scope} -> node
  val record_opened_view_with_policy : graph -> scope ->
    SmtReplayResourcePolicy.limit -> node -> source
  type policy_opaque_profile

  (* SOME(cap+1) denotes finite excess; NONE denotes unknown geometry.
     Exact route never opens OpaqueRetained or trusts saturated int data. *)
  val unfolded_nodes_with_policy : graph -> metric ->
    SmtReplayResourcePolicy.limit -> node -> IntInf.int option

  type profiled_metric
  val profiled_metric_data : graph -> scope -> profiled_metric ->
    {node:node,raw:IntInf.int,inc:IntInf.int}

  val prepare_scoped_profiled_metric : graph -> scope ->
    {node:node,profiles:policy_opaque_profile list} -> profiled_metric

  (* Isolated metered metadata ports. The caller supplies a genuine R
     meter; no Work/Ready grant or aggregate tariff is minted.
     Node ports retain the independently qualified inherited13 programme. *)
  val root_scope_with_meter : graph ->
    ReplayRedblackPrivateWork.scope_meter -> scope
  val representative_with_meter : graph -> node ->
    ReplayRedblackPrivateWork.scope_meter -> Term.term

  (* Closed original Graph construction on the supplied opaque policy
     meter. No invocation, Work/Ready or native permission is returned. *)
  val new_with_bootstrap_meter :
    ReplayRedblackPrivateWork.scope_meter -> graph



  (* Fresh-only structural metadata storage with the captured SAME meter.
     The backing graph never escapes. *)
  type fixed_storage
  val new_fixed_storage_with_bootstrap_meter :
    ReplayRedblackPrivateWork.scope_meter -> fixed_storage * scope

  (* Fresh ORIGINAL birth bundle, never an existing-handle graph getter.
     This distinct factory deliberately returns its newly born graph alias;
     handles from the original fixed-only factory cannot be extracted. *)
  val new_original_with_fixed_storage_bootstrap_meter :
    ReplayRedblackPrivateWork.scope_meter ->
    {graph:graph,root:scope,storage:fixed_storage}

  (* FIRST-only genuine variable Source. The typed request is data, never
     authority; owned A supplies its captured original policy/history. *)
  type first_boolean_variable_limits =
    {construction_limits:SmtReplayResourcePolicy.graph_policy,
     semantic_limits:SmtReplayResourcePolicy.semantic_policy,
     native_limits:
       {semantic_limits:SmtReplayResourcePolicy.semantic_policy,
        import_limit:SmtReplayResourcePolicy.limit,
        type_work_limit:SmtReplayResourcePolicy.limit}}

  (* FIRST-only genuine canonical Bool constant. Reuses the identical
     original request record vocabulary; variable API remains literal. *)

  (* Exact captured original policy/list PREFIX, not native admission.
     No public quota debit/reset, graph extractor or executor is exported. *)
  type original_import_context
  type original_import_usage =
    {construction_import:IntInf.int,construction_literal:IntInf.int,
     construction_binder:IntInf.int,recipe_template:IntInf.int,
     recipe_index:IntInf.int,recipe_operand:IntInf.int,
     recipe_token:IntInf.int,semantic_input:IntInf.int,
     semantic_output:IntInf.int,semantic_template:IntInf.int,
     native_input:IntInf.int,native_output:IntInf.int,
     native_template:IntInf.int,native_import:IntInf.int,
     type_work:IntInf.int}
  val begin_original_import_context : fixed_storage -> scope ->
    {limits:first_boolean_variable_limits,originals:Term.term list} ->
    original_import_context
  val original_import_progress : fixed_storage -> scope ->
    original_import_context ->
    {completed:IntInf.int,usage:original_import_usage,
     revision:IntInf.int,denial_complete:bool}

  (* Authenticated completion data for the opaque A-owned context only.
     Fixed storage/root/context are all required; no adoption/native grant.
     A exposes none of these handles or the returned immutable rows. *)
  val original_source_preparation_data : fixed_storage -> scope ->
    original_import_context ->
    {originals:(source * int) list,denied:source * int,revision:IntInf.int}

  (* Closed atomic-class raw-F validation and genuine native finalisation.
     Raw theorem is data only, never a goal/Source/profile permission.
     No graph mutation or Ready publication; prototype budget qualifier. *)
  val finalise_original_boolean_goal : fixed_storage -> scope ->
    original_import_context -> Thm.thm -> Thm.thm

  (* Authentic fixed constructor birth; not a view-Application origin flag.
     Native f/x inputs are positive atoms with genuine fun(Bool,Bool)/Bool.
     Receipt, initial quota history and actual raw children stay opaque. *)
  type owned_application_birth
  val new_owned_boolean_application_with_bootstrap_meter :
    ReplayRedblackPrivateWork.scope_meter ->
    {function:Term.term,argument:Term.term,
     limits:first_boolean_variable_limits} ->
    {graph:graph,root:scope,storage:fixed_storage,original:Term.term,
     birth:owned_application_birth}
  val begin_owned_application_import_context :
    fixed_storage -> scope -> owned_application_birth -> original_import_context
  (* Real captured-child dependency preparation only. Does NOT complete
     an original App, produce its Source, or admit a function hypothesis. *)
  val prepare_owned_application_children : fixed_storage -> scope ->
    original_import_context -> owned_application_birth -> unit


  (* Genuine private argument REFL and local MK_COMB/ALPHA/TRANS App Source.
     Origin from actual constructor receipt only; no original occurrence,
     denial or Ready publication is claimed by this component port. *)
  val complete_owned_application_source : fixed_storage -> scope ->
    original_import_context -> owned_application_birth -> unit


  (* One closed occurrence+denial commit for the authentic constructor App.
     Atomic finalisation remains fenced; no App theorem/Ready grant. *)
  val complete_owned_application_denial : fixed_storage -> scope ->
    original_import_context -> owned_application_birth -> unit


  (* Genuine private programme witness; no caller constructor is exported. *)
  type owned_application_completion
  val classified_original_source_preparation_data : fixed_storage -> scope ->
    original_import_context ->
    {originals:(source * int) list,denied:source * int,revision:IntInf.int,
     application:owned_application_completion option}
  val finalise_owned_application_goal : fixed_storage -> scope ->
    original_import_context -> owned_application_completion ->
    Thm.thm -> Thm.thm

end
