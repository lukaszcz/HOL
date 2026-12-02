(* Solver-independent discovery/lifecycle extraction. Source draft only. *)
structure SmtLib_CheckedCarrierProducer :> SmtLib_CheckedCarrierProducer =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure K = SmtLib_CompactPositiveGoalSourceStage
  structure Legacy = SmtLib_OwnedPositiveGoalSourceStage
  structure GP = SmtLib_GraphPreprocess
  val _ = SmtLib_CompactPositiveGoalSourceStage.begin_provenance
  val _ = SmtLib_CompactCarrierScheduler.run_assumption_owned
  val _ = SmtReplayGraph.discover_compact_shared_partial
  val _ = SmtCheckedGraph.prepare_original
  val ERR = Feedback.mk_HOL_ERR "SmtLib_CheckedCarrierCallsite"
  type request =
    {limits : SmtCheckedGraph.limits,semantic_limits : W.limits,
     work_limit : int,check_type : Type.hol_type -> unit,
     scope_opened : G.scope -> unit}
  type owned_preprocessing =
    {work : W.portfolio,preprocessing : GP.validation}
  fun prepare_stage_with discovery constructor work
      {import_limit,check_type,scope_opened} =
    let
      val sources = W.original_sources work
      val graph = S.owning_graph sources val scope = S.owning_scope sources
      fun step () = W.spend work 1
      fun choices () = W.with_step work (fn () =>
        let
          val _ = if import_limit > 0 then () else
            raise ERR "prepare_stage" "nonpositive import discovery limit"
          val (denial,assumptions) = case S.reconciliation_sources sources of
              denied::rest => (denied,rest)
            | [] => raise ERR "prepare_stage" "original denial absent"
          val positive = S.goal_source sources
          fun discover (source : G.source) =
            G.partial_view graph scope (discovery graph scope
              {original = #node source,maximum = import_limit,
               scan_limit = W.work_limit work,step = step})
          (* Each NONE is a completed whole-root rule scan. Applications
             can retain unrelated opaque children in a private partial recipe.
             No unknown body or exhausted scan is mapped to NONE. *)
          val assumption_views = List.map discover assumptions
          val goal_view = discover positive
          (* A changed positive goal requires the authentic old denial recipe;
             discovery and fixed-denial transport remain last, respectively. *)
          val denial_view = case goal_view of NONE => NONE
            | SOME _ => discover denial
        in {assumption_views = assumption_views,goal_view = goal_view,
            denial_view = denial_view} end)
    in
      let val {assumption_views,goal_view,denial_view} = choices ()
      in constructor work
           {assumption_views = assumption_views,goal_view = goal_view,
            denial_view = denial_view,check_type = check_type,
            scope_opened = scope_opened}
      end handle primary => (W.close work;raise primary)
    end
  fun prepare_stage work request =
    prepare_stage_with G.discover_partial Legacy.begin_provenance work request
  fun prepare_compact_stage work request =
    prepare_stage_with G.discover_compact_shared_partial K.begin_provenance
      work request
  (* Checks the caller's limits; returns the request's Work maker. *)
  fun checked_request ({limits,semantic_limits,work_limit,...} : request) =
    let
      val _ = SmtCheckedGraph.validate limits
      val _ = if #template_limit semantic_limits =
          #template_limit (#recipe_limits limits) then () else
        raise ERR "run" "preprocessing and replay template contracts differ"
    in fn sources =>
         W.begin sources {limits = semantic_limits,work_limit = work_limit}
    end
  (* Each discover call owns a stage until `complete`. Existing optional
     wrappers run the real external solver; do not close the stage at
     discover return: GP evidence still needs the SAME live Work later. *)
  fun run_with close build
      (request as {limits,check_type,scope_opened,...} : request)
      prepare result solver original =
    let
      val begin = checked_request request
      val owner = ref NONE
      fun complete () = case !owner of
          SOME (_,SOME stage) => close stage
        | SOME (work,NONE) => W.close work
        | NONE => ()
      fun discover sources =
        let
          val work = begin sources
          val _ = owner := SOME (work,NONE)
          val stage = prepare work
            {import_limit = #import_limit limits,check_type = check_type,
             scope_opened = scope_opened}
          val _ = owner := SOME (work,SOME stage)
        in result work (build stage) end
    in SolverSpec.complete_owned complete (solver discover) original end
  fun run request =
    run_with K.close K.build request prepare_compact_stage (fn _ => fn v => v)
  fun owned work validation = {work = work,preprocessing = validation}
  fun run_cvc_with_work_using integer_division
      (request as {check_type,...} : request) =
    run_with K.close
      (fn stage => if integer_division then
          K.build_integer_division stage {check_type = check_type}
        else K.build stage)
      request prepare_compact_stage owned
  val run_cvc_with_work = run_cvc_with_work_using false
  val run_cvc_with_integer_division = run_cvc_with_work_using true
  val _ = SmtLib_OwnedFixedNumSourceStage.begin
  val _ = SmtLib_OwnedFixedNumSourceStage.build_needed
  fun prepare_fixed_num_stage work request =
    SmtLib_OwnedFixedNumSourceStage.begin work request
  (* Fixed internal producer only; no caller normalization callback. *)
  fun run_fixed_num_with_work request =
    run_with SmtLib_OwnedFixedNumSourceStage.close
      SmtLib_OwnedFixedNumSourceStage.build_needed request
      prepare_fixed_num_stage owned
  structure RP = SmtReplayResourcePolicy

  (* All discovery fuel is the actual caller's work policy. A NONE view is
     returned only by the completed G discovery, never by catching a limit
     error. The original ordered Source object is retained throughout. *)
  fun prepare_policy_discovery name work
      {import_limit,scan_limit,check_type,scope_opened} =
    let
      val sources = W.original_sources work
      val graph = S.owning_graph sources val scope = S.owning_scope sources
      val plans = ref ([] : G.policy_partial_discovery list)
      fun step () = W.spend_policy work 1
      fun choices () = W.with_step work (fn () =>
        let
          val _ = if RP.positive import_limit then () else
            raise ERR name "nonpositive import discovery limit"
          val (denial,assumptions) = case S.reconciliation_sources sources of
              denied::rest => (denied,rest)
            | [] => raise ERR name "original denial absent"
          val positive = S.goal_source sources
          fun discover (source:G.source) =
            let
              val plan = G.discover_partial_with_policy graph scope
                {original = #node source,maximum = import_limit,
                 scan_limit = scan_limit,step = step}
              val _ = plans := plan :: !plans
            in G.partial_view_with_policy graph scope plan end
          val assumption_views = List.map discover assumptions
          val goal_view = discover positive
          val denial_view = case goal_view of NONE => NONE
            | SOME _ => discover denial
        in {assumption_views=assumption_views,goal_view=goal_view,
            denial_view=denial_view} end)
    in
      let val {assumption_views,goal_view,denial_view} = choices ()
      in K.begin_provenance_with_policy work
           {assumption_views=assumption_views,goal_view=goal_view,
            denial_view=denial_view,check_type=check_type,
            scope_opened=scope_opened,discoveries=List.rev (!plans)}
      end handle primary => (W.close work;raise primary)
    end
  fun prepare_compact_stage_with_policy work
      {import_limit,check_type,scope_opened} =
    prepare_policy_discovery "prepare_compact_stage_with_policy" work
      {import_limit=import_limit,scan_limit=W.work_policy work,
       check_type=check_type,scope_opened=scope_opened}

  datatype native_policy_preparation = NativePolicyPreparation of
    {work:W.portfolio,prepared:K.policy_preparation,
     budget:SmtReplayNativeContract.contract}

  (* The two inputs have different jobs. The RP ceiling governs generic
     construction/discovery bookkeeping. The old caller's finite import
     contract still gates each actual opened native binder in G discovery. *)
  fun native_discovery_limit metadata (native:int) =
    case metadata of RP.Uncapped => RP.from_int native
      | RP.AtMost cap => RP.AtMost (IntInf.min (cap,IntInf.fromInt native))

  fun prepare_native name work
      ({limits,semantic_limits,work_limit,check_type,scope_opened}:request)
      budget {import_limit} =
    let
      val _ = SmtCheckedGraph.validate limits
      val _ = if #template_limit semantic_limits =
          #template_limit (#recipe_limits limits) then () else
        raise ERR name "preprocessing and replay template contracts differ"
      val budget = budget {semantic_limits=semantic_limits,
        import_limit= #import_limit limits,type_work_limit=work_limit}
      val opened_limit = native_discovery_limit import_limit
        (#import_limit limits)
      val scan_limit = native_discovery_limit (W.remaining_policy work)
        work_limit
      val prepared = prepare_policy_discovery
        "prepare_compact_stage_with_policy" work
        {import_limit=opened_limit,scan_limit=scan_limit,
         check_type=check_type,scope_opened=scope_opened}
    in NativePolicyPreparation
      {work=work,prepared=prepared,budget=budget} end
    handle primary => (W.close work;raise primary)

  fun prepare_compact_native_stage_with_policy work request =
    prepare_native "prepare_compact_native_stage_with_policy" work request
      (SmtReplayNativeContract.capture work)

  (* The actual captured request token travels with its genuine preparation.
     No detached prepared stage/caller replacement contract pair is adopted. *)
  fun native_build build (NativePolicyPreparation {work,prepared,budget}) =
    build prepared {native_contract=budget}
    handle primary=>(W.close work;raise primary)
  val build_compact_native_root_beta_with_policy =
    native_build K.build_root_beta_with_policy
  (* The actual request token, not a replacement budget with equal fields.
     This passive getter grants neither reusable credit nor native action. *)
  fun native_contract_with_policy_for (NativePolicyPreparation {budget,...}) =
    budget
  val build_compact_native_application_beta_with_policy =
    native_build K.build_application_beta_with_policy
  val build_compact_native_scope_beta_with_policy =
    native_build K.build_scope_beta_with_policy
  val build_compact_native_carrier_with_policy =
    native_build K.build_carrier_with_policy
  fun prepare_compact_native_stage_from_contract_with_policy work request
      budget =
    prepare_native "prepare_compact_native_stage_from_contract_with_policy"
      work request (fn native =>
        if SmtReplayNativeContract.for_work budget = native then budget else
          raise ERR "prepare_compact_native_stage_from_contract_with_policy"
            "different actual native caller request")
end
