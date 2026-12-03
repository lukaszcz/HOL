structure SmtReplayInvocationWork :> SmtReplayInvocationWork =
struct
  structure RP = SmtReplayResourcePolicy
  structure A = SmtReplayOriginalAcquisition
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure R = ReplayRedblackPrivateWork
  val ERR = Feedback.mk_HOL_ERR "SmtReplayInvocationWork"
  type limits = {input_limit : int,output_limit : int,template_limit : int}
  datatype role = FinalFreeze
  datatype phase = Live | Retired
  datatype portfolio = Portfolio of
    {sources : S.sources,limits : limits,limit : int,used : int ref,
     meter:R.scope_meter,phase : phase ref,
     names : ((role * int) * entitlement) list ref}
    | PolicyPortfolio of
    {sources:S.sources,limits:RP.semantic_policy,limit:RP.limit,
     used:IntInf.int ref,meter:R.scope_meter,phase:phase ref,
     names:((role * int) * entitlement) list ref}
    | OriginalPortfolio of
    {sources:S.sources,work:A.work,request:A.request,
     names:((role * int) * entitlement) list ref}
  and entitlement = Entitlement of IntInf.int ref
    | PolicyEntitlement of IntInf.int ref
    | OriginalEntitlement of IntInf.int ref
  fun close (Portfolio {phase,...}) = phase := Retired
    | close (PolicyPortfolio {phase,...}) = phase := Retired
    | close (OriginalPortfolio {work,...}) = A.retire_work work
  fun fail portfolio operation text =
    (close portfolio;raise ERR operation text)
  fun abort_work_limit portfolio =
    fail portfolio "admit" "original cumulative work allowance exhausted"

  fun original_spend (p as OriginalPortfolio {work,...}) amount =
    ((A.charge work 32;A.charge work amount)
     handle primary => (close p;raise primary))
    | original_spend p _ = fail p "admit" "not an original portfolio"
  fun original_reserve (p as OriginalPortfolio {work,names,...})
      {role,ordinal,amount} =
    ((let
        val _ = A.charge work 64
        val _ = if ordinal >= 0 andalso amount > 0 then () else
          fail p "reserve" "malformed future entitlement"
        (* One admission on A, then retained token/table administration.
           Failure before publication cannot create usable token credit. *)
        val _ = A.charge work amount
        val _ = A.charge work 32
        val token = OriginalEntitlement (ref amount)
        val _ = names := ((role,ordinal),token):: !names
      in token end)
     handle primary => (close p;raise primary))
    | original_reserve p _ = fail p "reserve" "not an original portfolio"
  fun take_entitlement p remaining amount =
    if amount >= 0 andalso amount <= !remaining then
      remaining := !remaining-amount
    else fail p "consume" "future entitlement exceeds retained reservation"
  fun original_consume (p as OriginalPortfolio {work,...}) token amount =
    ((A.charge work 32;
      case token of OriginalEntitlement remaining =>
        take_entitlement p remaining amount
      | _ => fail p "consume" "foreign future entitlement")
     handle primary => (close p;raise primary))
    | original_consume p _ _ =
        fail p "consume" "not an original portfolio"
  fun original_int_refusal p operation =
    fail p operation "original route requires policy methods"

  (* Policy portfolios use one exact counter, including all genuine G/R
     programs. *)
  fun policy_debit (p as PolicyPortfolio {limit,used,...}) amount =
    if amount >= 0 andalso RP.allows limit (!used+amount) then
      used := !used+amount
    else fail p "admit" "original cumulative work allowance exhausted"
    | policy_debit p _ = fail p "admit" "not a policy portfolio"
  fun live p phase =
    case !phase of Retired => fail p "active" "work portfolio retired"
      | _ => ()
  fun active (p as Portfolio {phase,...}) = live p phase
    | active (p as PolicyPortfolio {phase,...}) = live p phase
    | active (OriginalPortfolio _) = ()
  fun policy_spend p amount = (active p;policy_debit p amount)
  fun policy_reserve (p as PolicyPortfolio {names,...})
      {role,ordinal,amount} =
    let
      val _ = active p
      val _ = if ordinal >= 0 andalso amount > 0 then () else
        fail p "reserve" "malformed future entitlement"
      val _ = policy_spend p 1
      val _ = policy_spend p amount
      val _ = policy_spend p 1
      val token = PolicyEntitlement (ref amount)
      val _ = names := ((role,ordinal),token):: !names
    in token end
    | policy_reserve p _ = fail p "reserve" "not a policy portfolio"

  fun sources_of (Portfolio {sources,...}) = sources
    | sources_of (PolicyPortfolio {sources,...}) = sources
    | sources_of (OriginalPortfolio {sources,...}) = sources
  fun original_sources p = (active p;sources_of p)
  fun semantic_limits (p as Portfolio {limits,...}) = (active p;limits)
    | semantic_limits (p as PolicyPortfolio _) =
        fail p "semantic_limits" "policy route has no int projection"
    | semantic_limits (p as OriginalPortfolio _) =
        original_int_refusal p "semantic_limits"
  fun work_limit (p as Portfolio {limit,...}) = (active p;limit)
    | work_limit (p as PolicyPortfolio _) =
        fail p "work_limit" "policy route has no int projection"
    | work_limit (p as OriginalPortfolio _) =
        original_int_refusal p "work_limit"
  fun audit (Portfolio {used,phase,...}) =
    {charged = !used,retired = case !phase of Retired => true | _ => false}
    | audit (PolicyPortfolio _) =
        raise ERR "audit" "policy route requires exact audit_policy"
    | audit (OriginalPortfolio _) =
        raise ERR "audit" "original route requires exact audit_policy"
  fun begin sources
      {limits = limits as {input_limit,output_limit,template_limit},
       work_limit} =
    let
      (* Malformed pre-work requests do NOT claim the Source. *)
      val _ = if input_limit > 0 andalso output_limit > 0 andalso
          template_limit > 0 andalso work_limit > 0 then () else
        raise ERR "begin" "malformed pre-work limits"
      val _ = S.claim_invocation_work sources
      val used = ref 0
      val meter = R.new_scope_meter {limit=work_limit,charged=used}
    in Portfolio {sources = sources,limits = limits,
      limit = work_limit,used = used,meter=meter,phase = ref Live,
      names = ref []} end
  (* An action that retires its Work fails even if it returns. *)
  fun owned_step p action =
    ((active p;
      let val result = action ()
      in active p;result end)
     handle primary => (close p;raise primary))
  fun with_step (p as Portfolio _) action = owned_step p action
    | with_step (p as PolicyPortfolio _) action = owned_step p action
    | with_step (OriginalPortfolio {work,...}) action =
        A.with_action work action
  fun spend (p as Portfolio {limit,used,...}) amount =
    (active p;
     if amount >= 0 andalso amount <= limit - !used then used := !used+amount
     else fail p "admit" "original cumulative work allowance exhausted")
    | spend (p as PolicyPortfolio _) amount =
        policy_spend p (IntInf.fromInt amount)
    | spend (p as OriginalPortfolio _) _ =
        original_int_refusal p "spend"
  fun consume (p as OriginalPortfolio _) _ _ =
        original_int_refusal p "consume"
    | consume p (Entitlement remaining) amount =
        (active p;take_entitlement p remaining (IntInf.fromInt amount))
    | consume p (PolicyEntitlement remaining) amount =
        (active p;take_entitlement p remaining (IntInf.fromInt amount))
    | consume p (OriginalEntitlement _) _ =
        (active p;fail p "consume" "foreign future entitlement")
  fun positive_policy ({input_limit,output_limit,template_limit}
      :RP.semantic_policy) limit =
    RP.positive input_limit andalso RP.positive output_limit andalso
    RP.positive template_limit andalso RP.positive limit
  fun begin_with_policy sources {limits,work_limit} =
    let
      val _ = if positive_policy limits work_limit then () else
        raise ERR "begin" "malformed pre-work limits"
      val _ = S.claim_invocation_work sources
      val used = ref (0:IntInf.int)
      val meter = R.new_scope_meter_with_policy
        {limit=work_limit,charged=used}
    in PolicyPortfolio {sources=sources,limits=limits,limit=work_limit,
      used=used,meter=meter,phase=ref Live,names=ref []} end
  (* Source already holds the caller's exact A.request/original.
     This never makes another A. *)
  fun begin_original sources =
    let val work = S.claim_original_work sources
    in
      (A.with_action work (fn () =>
        let
          (* Defined local construction reservation, not whole CPU tariff. *)
          val _ = A.charge work 128
          val request = A.request_for_work work
        in OriginalPortfolio {sources=sources,work=work,request=request,
          names=ref []} end)
       handle primary => (A.retire_work work;raise primary))
    end

  fun semantic_policy (OriginalPortfolio {request,...}) =
        #semantic_limits request
    | semantic_policy (p as PolicyPortfolio {limits,...}) =
        (active p;limits)
    | semantic_policy p = RP.semantic_from_ints (semantic_limits p)
  fun work_policy (OriginalPortfolio {request,...}) = #work_limit request
    | work_policy (p as PolicyPortfolio {limit,...}) = (active p;limit)
    | work_policy p = RP.from_int (work_limit p)
  fun spend_policy (p as OriginalPortfolio _) amount =
        original_spend p amount
    | spend_policy (p as PolicyPortfolio _) amount = policy_spend p amount
    | spend_policy (p as Portfolio {limit,used,...}) amount =
        (active p;
         if amount >= 0 andalso amount <= IntInf.fromInt (limit- !used) then
           used := !used+IntInf.toInt amount
         else fail p "admit" "original cumulative work allowance exhausted")
  (* Private dispatch only: callers cannot supply a program or obtain a
     meter. An exhausted plan retains its successful prefix debits and
     R.Limit. The plan/future finish is not debited twice. Original Work
     retains its A dispatch. *)
  fun paid_plan p program original =
    (case p of
        Portfolio {meter,...} => (active p;program meter)
      | PolicyPortfolio {meter,...} => (active p;program meter)
      | OriginalPortfolio {work,...} => original work)
    handle primary => (close p;raise primary)
  fun plan_lookup_int p args =
    paid_plan p (fn meter => R.scope_plan_lookup_int meter args)
      (fn work => A.plan_lookup_int work args)
  fun plan_lookup_string p args =
    paid_plan p (fn meter => R.scope_plan_lookup_string meter args)
      (fn work => A.plan_lookup_string work args)
  fun plan_insert_int p args =
    paid_plan p (fn meter => R.scope_plan_insert_int meter args)
      (fn work => A.plan_insert_int work args)
  fun plan_insert_string p args =
    paid_plan p (fn meter => R.scope_plan_insert_string meter args)
      (fn work => A.plan_insert_string work args)
  fun plan_insert_int_batch p args =
    paid_plan p (fn meter => R.scope_plan_insert_int_batch meter args)
      (fn work => A.plan_insert_int_batch work args)
  fun plan_list_int_batch p batch =
    paid_plan p (fn meter => R.scope_plan_list_int_batch meter batch)
      (fn work => A.plan_list_int_batch work batch)
  fun plan_placeholders p graph args =
    paid_plan p
      (fn meter => G.plan_placeholders_with_meter graph meter args)
      (fn work => A.plan_placeholders work graph args)

  fun reserve_finite_policy p names {role,ordinal,amount} =
    let
      val _=active p
      val _=if ordinal >= 0 andalso amount > 0 then () else
        fail p "reserve" "malformed future entitlement"
      val _=spend_policy p 1
      val _=spend_policy p amount
      val _=spend_policy p 1
      val token=Entitlement (ref amount)
      val _=names := ((role,ordinal),token):: !names
    in token end
  fun reserve_policy (p as OriginalPortfolio _) fields =
        original_reserve p fields
    | reserve_policy (p as PolicyPortfolio _) fields =
        policy_reserve p fields
    | reserve_policy (p as Portfolio {names,...}) fields =
        reserve_finite_policy p names fields
  fun consume_policy (p as OriginalPortfolio _) token amount =
        original_consume p token amount
    | consume_policy p (Entitlement remaining) amount =
        (active p;take_entitlement p remaining amount)
    | consume_policy p (PolicyEntitlement remaining) amount =
        (active p;take_entitlement p remaining amount)
    | consume_policy p (OriginalEntitlement _) _ =
        (active p;fail p "consume" "foreign future entitlement")

  (* Callback-free bookkeeping, not action/native authority. All
     representations debit their SAME actual counter. *)
  fun guard_payment (p as Portfolio {limit,used,...}) amount =
        (active p;
         if amount>=0 andalso amount<=IntInf.fromInt (limit- !used) then
           used := !used+IntInf.toInt amount
         else fail p "value_binding_guard"
           "original cumulative work allowance exhausted")
    | guard_payment (p as PolicyPortfolio _) amount =
        (active p;policy_debit p amount)
    | guard_payment (OriginalPortfolio {work,...}) amount =
        A.charge_guard work amount
  fun spend_guard_policy p amount =
    (guard_payment p amount handle primary => (close p;raise primary))

  (* Exact closed PREFIX forwarding. A owns its action and retained owner;
     no A Work, counter, proof, semantic Source or executor is exposed. *)
  type original_context = A.ordered_original_context
  fun prepare_ordered_original_sources
      (OriginalPortfolio {work,...}) context =
        A.prepare_ordered_original_sources work context
    | prepare_ordered_original_sources p _ =
        fail p "ordered_source_preparation" "not an original portfolio"

  (* Fixed producer completion on the SAME hidden Work/context. A owns
     actual action/admission/publication; no caller Ready flag or Source. *)
  fun complete_ordered_original_acquisition
      (OriginalPortfolio {work,...}) context =
        A.complete_ordered_original_acquisition work context
    | complete_ordered_original_acquisition p _ =
        fail p "ordered_acquisition" "not an original portfolio"

  (* One actual constructor birth, stable Source wrapper and OriginalWork.
     No old Source/Work is converted or supplied an origin flag. *)
  type owned_application = A.owned_application_metadata
  fun begin_owned_boolean_application request children =
    let
      val (seed,application) =
        A.new_owned_boolean_application_metadata request children
      val sources = S.new_pending seed
      val portfolio = begin_original sources
      val _ = case portfolio of OriginalPortfolio {work,...} =>
          A.with_action work (fn () => A.charge work 32)
        | _ => raise Fail "closed original factory returned another Work"
    in {sources=sources,portfolio=portfolio,application=application} end

  (* A owns each action. No nested with_step is introduced. *)
  fun prepare_owned_application_context
      (OriginalPortfolio {work,...}) application =
        A.prepare_owned_application_context work application
    | prepare_owned_application_context p _ =
        fail p "owned_application_context" "not an original portfolio"
  fun complete_owned_application_source
      (OriginalPortfolio {work,...}) application context =
        A.complete_owned_application_source work application context
    | complete_owned_application_source p _ _ =
        fail p "owned_application_source" "not an original portfolio"
  fun complete_owned_application_denial
      (OriginalPortfolio {work,...}) application context =
        A.complete_owned_application_denial work application context
    | complete_owned_application_denial p _ _ =
        fail p "owned_application_denial" "not an original portfolio"


  (* This token is minted only by the I factory. The CVC caller initiates
     birth; CheckedGraph takes ownership, after which close is a no-op. *)
  datatype checked_owned_handoff = CheckedOwnedHandoff of
    {sources:S.sources,portfolio:portfolio,goal:Abbrev.goal,
     owned:A.request,graph:G.graph,scope:G.scope,used:bool ref}
  fun begin_ready_checked_owned_boolean_application request children =
    let
      val {sources,portfolio,application} =
        begin_owned_boolean_application request children
      fun ready () =
        let
          val {graph,scope} = S.owner_for_scope_guard sources
          val context = prepare_owned_application_context
            portfolio application
          val _ = complete_owned_application_source
            portfolio application context
          val _ = complete_owned_application_denial
            portfolio application context
          val _ = prepare_ordered_original_sources portfolio context
          val _ = complete_ordered_original_acquisition portfolio context
          val goal = S.original_goal sources
        in CheckedOwnedHandoff
          {sources=sources,portfolio=portfolio,goal=goal,
           owned=request,graph=graph,scope=scope,used=ref false} end
    in ready () handle primary =>
      ((close portfolio handle _ => ());
       (let val {graph,scope}=S.owner_for_scope_guard sources
        in G.close_scope graph scope end handle _ => ());
       raise primary) end
  fun take_ready_checked_owned_boolean_application
      (CheckedOwnedHandoff {sources,portfolio,goal,owned,used,...}) =
    (used := true;
     {sources=sources,portfolio=portfolio,goal=goal,owned=owned})
  fun close_ready_checked_owned_boolean_application
      (CheckedOwnedHandoff {portfolio,graph,scope,used,...}) =
    if !used then () else
      (used := true;close portfolio;G.close_scope graph scope)

  (* A owns immutable paid chunks; distinct formats retain distinct types. *)
  datatype paid_cpc_certificate = PaidCpcCertificate of
    A.paid_cpc_certificate
  datatype paid_z3_certificate = PaidZ3Certificate of
    A.paid_z3_certificate

  fun capture_certificate operation capture make_receipt
      (p as OriginalPortfolio {work,...}) input =
    (make_receipt (capture work input)
     handle primary => (close p;raise primary))
    | capture_certificate operation _ _ p _ =
        fail p operation "not an original portfolio"

  fun with_certificate_input operation open_input
      (p as OriginalPortfolio {work,...}) held consume =
    (open_input work held consume
     handle primary => (close p;raise primary))
    | with_certificate_input operation _ p _ _ =
        fail p operation "not an original portfolio"

  fun capture_cpc_certificate work input =
    capture_certificate "capture_cpc_certificate" A.capture_cpc_certificate
      PaidCpcCertificate work input
  fun capture_z3_certificate work input =
    capture_certificate "capture_z3_certificate" A.capture_z3_certificate
      PaidZ3Certificate work input
  fun with_cpc_certificate_input work (PaidCpcCertificate held) consume =
    with_certificate_input "with_cpc_certificate_input"
      A.with_cpc_certificate_input work held consume
  fun with_z3_certificate_input work (PaidZ3Certificate held) consume =
    with_certificate_input "with_z3_certificate_input"
      A.with_z3_certificate_input work held consume
end
