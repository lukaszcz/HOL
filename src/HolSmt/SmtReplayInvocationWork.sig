(* Invocation accounting DATA, not Root issuance or whole-stage admission. *)
signature SmtReplayInvocationWork =
sig
  type portfolio
  type entitlement
  type limits =
    {input_limit : int,output_limit : int,template_limit : int}
  datatype role = FinalFreeze
  val begin : SmtReplaySource.sources -> {limits : limits,work_limit : int} ->
    portfolio
  val original_sources : portfolio -> SmtReplaySource.sources
  val semantic_limits : portfolio -> limits
  val work_limit : portfolio -> int
  (* An action owns the one active frame. Reentry/failure retires it forever.
     spend/reserve/consume may run inside it, not another action. *)
  val with_step : portfolio -> (unit -> 'a) -> 'a
  val spend : portfolio -> int -> unit
  val consume : portfolio -> entitlement -> int -> unit
  val close : portfolio -> unit
  (* Caller owns the existing action. Closed SAME-counter planners; a fixed
     callback-free phase header checks Busy before planning. Returned plans
     include future finish reservations: use R/G finishers without paying
     the cost again. Any failure retires Work and preserves the primary
     exception, including R.Limit. No meter or new action escapes. *)
  val plan_lookup_int : portfolio ->
    'a ReplayRedblackPrivateWork.int_map * int ->
    'a ReplayRedblackPrivateWork.int_lookup
  val plan_lookup_string : portfolio ->
    ReplayRedblackPrivateWork.string_set * string ->
    ReplayRedblackPrivateWork.string_lookup
  val plan_insert_int : portfolio ->
    'a ReplayRedblackPrivateWork.int_map * int ->
    'a ReplayRedblackPrivateWork.int_insertion
  val plan_insert_string : portfolio ->
    ReplayRedblackPrivateWork.string_set * string ->
    ReplayRedblackPrivateWork.string_insertion
  val plan_insert_int_batch : portfolio ->
    'a ReplayRedblackPrivateWork.int_map * int list ->
    'a ReplayRedblackPrivateWork.int_batch
  (* Pays only the listing; the underlying batch must already be paid. *)
  val plan_list_int_batch : portfolio ->
    'a ReplayRedblackPrivateWork.int_batch ->
    'a ReplayRedblackPrivateWork.int_batch_listing
  val plan_placeholders : portfolio -> SmtReplayGraph.graph ->
    {nodes:SmtReplayGraph.node list} -> SmtReplayGraph.placeholder_plan

  (* Reject a known exhausted private plan using the ordinary Work error.
     Retirement only: no debit, phase change to Busy or admission grant. *)
  val abort_work_limit : portfolio -> 'a
  (* Cached audit DATA remains readable after retirement; no admission grant. *)
  val audit : portfolio -> {charged : int,retired : bool}
  val begin_with_policy : SmtReplaySource.sources ->
    {limits : SmtReplayResourcePolicy.semantic_policy,
     work_limit : SmtReplayResourcePolicy.limit} ->
    portfolio
  val semantic_policy : portfolio ->
    SmtReplayResourcePolicy.semantic_policy
  val work_policy : portfolio ->
    SmtReplayResourcePolicy.limit

  (* Same inside and retirement sequence as the int payers; no
     IntInf.toInt conversion on the new route. Amounts are derived by
     owned programs exactly as today, not accepted as caller proof/fees. *)
  val spend_policy : portfolio -> IntInf.int -> unit
  val reserve_policy : portfolio ->
    {role : role, ordinal : int,
     amount : IntInf.int} -> entitlement
  val consume_policy : portfolio ->
    entitlement -> IntInf.int -> unit

  (* Same-counter bookkeeping in Idle or Busy, for all Work modes. No
     action, native permission or entitlement is created. Charges must
     precede the metered traversal. *)
  val spend_guard_policy : portfolio -> IntInf.int -> unit

  (* Claims the existing stable Pending Source exactly once. No new
     counter/meter/action/Source; SAME original A Work/request/header. *)
  val begin_original : SmtReplaySource.sources -> portfolio
  (* Closed ordered-original PREFIX, not native/denial/Ready authority.
     These A programmes own their action: do not nest inside with_step. *)
  type original_context
  val prepare_ordered_original_sources : portfolio -> original_context -> unit

  (* Complete only the authentic captured private prepared producer.
     SAME Source/Work/counters survive; A owns its action and all checks.
     No Source/array/G-context/proof/budget/Ready-flag argument exists. *)
  val complete_ordered_original_acquisition :
    portfolio -> original_context -> unit


  (* Genuine one-payer constructor route. The opaque application comes
     from the actual A constructor; no caller origin flag or Work getter. *)
  type owned_application
  val begin_owned_boolean_application : SmtReplayOriginalAcquisition.request ->
    {function:Term.term,argument:Term.term} ->
    {sources:SmtReplaySource.sources,portfolio:portfolio,
     application:owned_application}
  (* I issues exactly one opaque caller-to-CheckedGraph adoption token.
     Its Ready goal and OriginalPortfolio share the birth Work meter. *)
  type checked_owned_handoff
  val begin_ready_checked_owned_boolean_application :
    SmtReplayOriginalAcquisition.request ->
    {function:Term.term,argument:Term.term} -> checked_owned_handoff
  val take_ready_checked_owned_boolean_application :
    checked_owned_handoff ->
    {sources:SmtReplaySource.sources,portfolio:portfolio,goal:Abbrev.goal,
     owned:SmtReplayOriginalAcquisition.request}
  val close_ready_checked_owned_boolean_application :
    checked_owned_handoff -> unit

  val prepare_owned_application_context : portfolio -> owned_application ->
    original_context
  val complete_owned_application_source : portfolio -> owned_application ->
    original_context -> unit
  val complete_owned_application_denial : portfolio -> owned_application ->
    original_context -> unit

  (* Retains this exact OriginalPortfolio and Source binding around A's
     immutable paid full-proof receipt. The callback sees data only. *)
  type paid_cpc_certificate
  val capture_cpc_certificate : portfolio -> TextIO.instream ->
    paid_cpc_certificate
  val with_cpc_certificate_input : portfolio -> paid_cpc_certificate ->
    ((unit -> char option) -> 'a) -> 'a
  (* Same finite payer and caller-owned status-positioned descriptor;
     this opaque format cannot be consumed through the CPC input API. *)
  type paid_z3_certificate
  val capture_z3_certificate : portfolio -> TextIO.instream ->
    paid_z3_certificate
  val with_z3_certificate_input : portfolio -> paid_z3_certificate ->
    ((unit -> char option) -> 'a) -> 'a

end
