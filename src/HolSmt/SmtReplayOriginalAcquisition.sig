(* Guarded atomic Ready proposal; general/default/full tariff deferred. *)
signature SmtReplayOriginalAcquisition =
sig
  type seed
  type work
  type native_limits =
    {semantic_limits:SmtReplayResourcePolicy.semantic_policy,
     import_limit:SmtReplayResourcePolicy.limit,
     type_work_limit:SmtReplayResourcePolicy.limit}
  type request =
    {construction_limits:SmtReplayResourcePolicy.graph_policy,
     semantic_limits:SmtReplayResourcePolicy.semantic_policy,
     work_limit:SmtReplayResourcePolicy.limit,native_limits:native_limits}
  (* Immutable metadata only: no Source node, bridge or admission receipt. *)
  val header_metadata : seed ->
    {graph:SmtReplayGraph.graph,root:SmtReplayGraph.scope}
  val original_metadata : seed -> Abbrev.goal
  val request_metadata : seed -> request
  val claim_work : seed -> work
  val with_action : work -> (unit -> 'a) -> 'a
  val charge : work -> IntInf.int -> unit
  (* Closed planners inside the caller's SAME action; no meter getter.
     A fixed callback-free phase header checks Busy before planning.
     Returned costs/future finish reservations are paid; do not debit them
     again. Failure retires and preserves R.Limit. *)
  val plan_lookup_int : work ->
    'a ReplayRedblackPrivateWork.int_map * int ->
    'a ReplayRedblackPrivateWork.int_lookup
  val plan_lookup_string : work ->
    ReplayRedblackPrivateWork.string_set * string ->
    ReplayRedblackPrivateWork.string_lookup
  val plan_insert_int : work ->
    'a ReplayRedblackPrivateWork.int_map * int ->
    'a ReplayRedblackPrivateWork.int_insertion
  val plan_insert_string : work ->
    ReplayRedblackPrivateWork.string_set * string ->
    ReplayRedblackPrivateWork.string_insertion
  val plan_insert_int_batch : work ->
    'a ReplayRedblackPrivateWork.int_map * int list ->
    'a ReplayRedblackPrivateWork.int_batch
  (* The underlying batch is separately paid, not charged again here. *)
  val plan_list_int_batch : work ->
    'a ReplayRedblackPrivateWork.int_batch ->
    'a ReplayRedblackPrivateWork.int_batch_listing
  val plan_placeholders : work -> SmtReplayGraph.graph ->
    {nodes:SmtReplayGraph.node list} -> SmtReplayGraph.placeholder_plan

  val request_for_work : work -> request
  val retire_work : work -> unit
  (* NONE is unknown unfolded geometry of an unopened opaque original,
     never a size-one classification or a finite native admission receipt. *)
  type shape = {raw:IntInf.int option,inc:IntInf.int option,
    ann:IntInf.int option,root_type:IntInf.int}
  type acquisition_portfolio =
    {originals:shape list,denied:shape,equalities:shape list,
     native_program:string list,qualified_initial_inspection:bool,
     full_tariff:bool}

  (* Additive SAME action guard/debit ports. Neither issues native authority. *)
  val charge_guard : work -> IntInf.int -> unit
  (* No raw native proof getter and no caller native/admission callback. *)


  (* FIRST attempt only; genuine canonical Bool Var/no assumptions.
     Actual Source is kept privately; no Ready or raw proof getter. *)

  (* FIRST-only fresh canonical Bool Const, same Pending original Work;
     no assumptions, denial, portfolio, Ready or caller-supplied proof. *)

  (* One-shot SAME Work owned ordered-original capture/progress PREFIX.
     No Source/native witness getter, executor, Ready or denial authority. *)
  type ordered_original_context

  (* Stable Pending Source binding. Minted inside SAME owned action.
     Semantic observations require the complete private Ready payload.
     Neither this binding nor its pure header grants native admission. *)
  type source_binding
  val bind_pending_sources : work -> source_binding
  val source_binding_header : source_binding ->
    {graph:SmtReplayGraph.graph,root:SmtReplayGraph.scope}
  val source_binding_claim_work : source_binding -> work
  val source_binding_refuse_legacy : source_binding -> unit
  val source_binding_sources : source_binding ->
    {graph:SmtReplayGraph.graph,root:SmtReplayGraph.scope,
     goal:SmtReplayGraph.source,assumptions:SmtReplayGraph.source list,
     denied:SmtReplayGraph.source}
  val source_binding_assumption_nodes :
    source_binding -> SmtReplayGraph.node list
  val source_binding_reconciliation :
    source_binding -> SmtReplayGraph.source list
  val source_binding_canonical_goal : source_binding -> Term.term
  val source_binding_original : source_binding -> Abbrev.goal
  val source_binding_check_goal : source_binding -> Thm.thm -> unit
  val source_binding_check_contradiction :
    source_binding -> Thm.thm -> unit

  (* Paid private membership/cache preparation. Success stays Acquiring;
     neither Sources, arrays, proofs nor a Ready setter are exposed. *)
  val prepare_ordered_original_sources : work -> ordered_original_context -> unit
  (* Closed producer completion, not a caller Ready setter. Requires the
     privately prepared context and admits the cumulative captured limits;
     preserves SAME Source/Work/counters. *)
  val complete_ordered_original_acquisition :
    work -> ordered_original_context -> unit
  (* Only S's opaque binding can select this closed captured programme.
     Original ordered Ready shares the same native quota/result latch;
     the existing all-Uncapped producer keeps its legacy closure semantics. *)
  val source_binding_close_contradiction :
    source_binding -> Thm.thm -> Thm.thm

  (* One constructor-owned raw application under the SAME original payer,
     before Seed publication; no replacement Work or caller origin flag. *)
  type owned_application_metadata
  val new_owned_boolean_application_metadata : request ->
    {function:Term.term,argument:Term.term} -> seed * owned_application_metadata
  val prepare_owned_application_context :
    work -> owned_application_metadata -> ordered_original_context


  (* Real private owned-App Source; SAME captured birth/context/payer.
     No Source/theorem getter, original completion or Ready setter. *)
  val complete_owned_application_source : work -> owned_application_metadata ->
    ordered_original_context -> unit


  (* SAME original Work/birth/context; actual App-aware denial programme.
     No caller Source/hash/term, no Ready or raw proof getter. *)
  val complete_owned_application_denial : work -> owned_application_metadata ->
    ordered_original_context -> unit

  (* Full proof suffix from the caller-owned, status-positioned stream.
     Exact EOF and the original finite Work pay before
     an opaque one-use immutable input can be opened. No Source authority. *)
  type paid_cpc_certificate
  val capture_cpc_certificate : work -> TextIO.instream ->
    paid_cpc_certificate
  val with_cpc_certificate_input : work -> paid_cpc_certificate ->
    ((unit -> char option) -> 'a) -> 'a
  (* Same finite payer and caller-owned status-positioned descriptor;
     this opaque format cannot be consumed through the CPC input API. *)
  type paid_z3_certificate
  val capture_z3_certificate : work -> TextIO.instream ->
    paid_z3_certificate
  val with_z3_certificate_input : work -> paid_z3_certificate ->
    ((unit -> char option) -> 'a) -> 'a

end
