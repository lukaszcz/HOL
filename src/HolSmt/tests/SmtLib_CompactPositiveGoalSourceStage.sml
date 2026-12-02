(* SAME original Source and Work; assertions precede positive Goal.
   Whole-assumption admission compatibility and full pipeline stay open. *)
structure SmtLib_CompactPositiveGoalSourceStage :>
    SmtLib_CompactPositiveGoalSourceStage =
struct
  structure T = SmtLib_CompactCarrierScheduler
  structure C = SmtReplayCanonGraph
  structure F = SmtLib_GraphSourcePortfolio
  structure GP = SmtLib_GraphPreprocess
  structure P = SmtReplayProof
  val _ = SmtReplaySource.goal_source
  val _ = SmtLib_CompactCarrierScheduler.run_goal_owned
  val _ = SmtLib_GraphSourcePortfolio.transport
  val _ = SmtLib_GraphPreprocess.from_portfolio
  structure Base = SmtLib_PositiveGoalSourceStageFn
    (struct open T val origin = "SmtLib_CompactPositiveGoalSourceStage" end)
  (* G, S, W and ERR come from `open Base`. *)
  open Base
  fun build_internal numeric (owner as Owner
      {graph,root,sources,work,traversal,rows,phase,assumption_mode,
       goal_view,denial,denial_index,...}) =
    protected owner (fn () =>
      let
        val _ = if !phase = Ready then phase := Building else
          raise ERR "build" "stage already used or reentrant"
        fun original index = meta owner (fn () =>
          (W.spend work 1;F.original sources index))
        fun transport plan fact = meta owner (fn () =>
          (W.spend work 1;F.transport plan fact))
        fun process ({occurrence,index,view,...} : row) =
          let val fact = original index
              val result = case assumption_mode of
                  OriginalProvenance => T.run_assumption_owned traversal
                    {occurrence = occurrence,view = view}
                | LegacyViews => (case view of SOME opened =>
                    T.run_assumption_owned traversal
                      {occurrence = occurrence,view = SOME opened}
                  | NONE => raise ERR "build" "legacy opened view absent")
          in case result of NONE => fact | SOME converted =>
            transport (T.graph_conversion_for converted) fact end
        (* The conversion of the denial [denied] = ~p from that of p. *)
        fun negate denied positive = meta owner (fn () =>
          let fun observe () = W.spend work 1
              val head = case G.view graph denied of
                  G.Application (head,_) => head
                | _ => raise ERR "build" "denial is not an application"
              val left = C.graph_identity graph root {observe = observe} head
          in C.graph_application graph root
            {source = denied,left = left,right = positive,
             observe = observe} end)
        (* Ordered assertions consume the SAME persistent traversal owner
           before positive Goal. The positive record never becomes P.Source. *)
        val normalize = numeric owner
        fun normalize_fact fact = case normalize (F.endpoint fact) of
            NONE => fact
          | SOME plan => transport plan fact
        val assumptions = List.map (normalize_fact o process) rows
        val denied = original denial_index
        val (goal,negative) =
          case T.run_goal_owned traversal {view = goal_view} of
            NONE => (#node (S.goal_source sources),denied)
          | SOME converted =>
            let val positive = T.graph_conversion_for converted
            in (C.graph_result positive,
                transport (negate (#node denial) positive) denied) end
        val (goal,negative) = case normalize goal of NONE => (goal,negative)
          | SOME positive =>
            (C.graph_result positive,
             transport (negate (F.endpoint negative) positive) negative)
        val validation = meta owner (fn () =>
          GP.from_portfolio (F.validate graph sources
            {assumptions = assumptions,goal = goal,denied = negative,
             template_limit = #template_limit (W.semantic_limits work)}))
        val _ = phase := Complete
      in validation end)
  fun build owner = build_internal (fn _ => fn _ => NONE) owner
  fun build_integer_division owner {check_type} =
    build_internal (fn owner as Owner {work,...} =>
      let val convert = meta owner (fn () =>
            SmtLib_GraphIntegerDivision.conversion work
              {check_type = check_type})
      in fn node => meta owner (fn () => convert node) end) owner
  val _ = SmtLib_GraphNeededCarrierDriver.begin
  fun build_needed (owner as Owner {work,traversal,...}) {check_type} =
    protected owner (fn () =>
      let val preprocessed = build owner
          val portfolio = meta owner (fn () =>
            case GP.portfolio_validation preprocessed of SOME value => value
              | NONE => raise ERR "build_needed"
                  "stage lost its original dependency portfolio")
          val driver = SmtLib_GraphNeededCarrierDriver.begin work
            {scheduler = traversal,portfolio = portfolio,
             check_type = check_type}
      in SmtLib_GraphNeededCarrierDriver.build driver end)

  (* Preparation is distinct from an executable legacy owner. In particular,
     retaining genuine views does not issue carrier conversions or a checked
     preprocessing portfolio. Those consumers still need policy entrypoints. *)
  structure PolicyScope = SmtReplayOwnedScopeReceipt
  type policy_row =
    {occurrence:IntInf.int,index:IntInf.int,original:G.source,
     view:G.source option}
  datatype policy_preparation = PolicyPreparation of
    {graph:G.graph,root:G.scope,sources:S.sources,work:W.portfolio,
     receipt:PolicyScope.receipt,rows:policy_row list,
     goal_view:G.source option,denial_view:G.source option,
     denial:G.source,denial_index:IntInf.int,
     check_type:Type.hol_type -> unit,scope_opened:G.scope -> unit,
     discoveries:G.policy_partial_discovery list,built:bool ref}

  fun close_preparation_with_policy (PolicyPreparation {work,...}) =
    W.close work

  fun begin_provenance_with_policy work
      {assumption_views,goal_view,denial_view,check_type,scope_opened,
       discoveries} =
    let
      val sources = W.original_sources work
      fun prepare () = W.with_step work (fn () =>
        let
          val (denial,assumptions) = case S.reconciliation_sources sources of
              denied::rest => (denied,rest)
            | [] => raise ERR "begin_with_policy" "original denial missing"
          fun rows [] [] (index:IntInf.int) = ([],index)
            | rows ((original:G.source)::rest)
                ((view:G.source option)::more) index =
              let
                val _ = W.spend_policy work 2
                val (tail,total) = rows rest more (index+1)
              in ({occurrence=index+1,index=index,original=original,
                   view=view}::tail,total) end
            | rows _ _ _ = raise ERR "begin_with_policy"
                "assumption view count differs"
          val (rows,total) = rows assumptions assumption_views 0
          val _ = List.app (fn _ => W.spend_policy work 1) rows
          val _ = case (goal_view,denial_view) of
              (SOME _,SOME _) => W.spend_policy work 2
            | (SOME _,NONE) => raise ERR "begin_with_policy"
                "opened positive Goal requires original denial view"
            | (NONE,SOME _) => W.spend_policy work 1
            | (NONE,NONE) => ()
        in (rows,denial,total) end)
      fun create () =
        let
          val (rows,denial,total) = prepare ()
          val receipt = PolicyScope.root_with_policy work
        in PolicyPreparation
            {graph=S.owning_graph sources,root=S.owning_scope sources,
             sources=sources,work=work,receipt=receipt,rows=rows,
             goal_view=goal_view,denial_view=denial_view,denial=denial,
             denial_index=total,check_type=check_type,
             scope_opened=scope_opened,discoveries=discoveries,
             built=ref false}
        end
    in create () handle primary => (W.close work;raise primary) end

  fun preparation_with_policy_for (PolicyPreparation {sources,receipt,rows,
      goal_view,denial_view,denial,denial_index,...}) =
    {sources=sources,receipt=receipt,rows=rows,goal_view=goal_view,
     denial_view=denial_view,denial=denial,denial_index=denial_index}

  fun use label built =
    if !built then raise ERR label "preparation already used or reentrant"
    else built := true

  (* A checked original-only portfolio is useful when genuine discovery
     found no conversion. Changed views require the actual carrier owner
     migration; refusing them cannot fabricate an executable stage. *)
  fun build_original_with_policy (PolicyPreparation
      {work,sources,rows,goal_view,denial_view,built,...}) =
    (use "build_original_with_policy" built;
     W.with_step work (fn () =>
       let
         val _ = if List.all
               (fn ({view,...}:policy_row)=>not (Option.isSome view)) rows
             andalso not (Option.isSome goal_view)
             andalso not (Option.isSome denial_view) then () else
           raise ERR "build_original_with_policy"
             "changed views require policy carrier execution"
         val _ = List.app (fn _=>W.spend_policy work 1) rows
         val _ = W.spend_policy work 1
         val {assumptions,denied} = F.originals_with_policy work
       in GP.from_portfolio (F.validate_portfolio_with_policy work
           {assumptions=assumptions,goal= #node (S.goal_source sources),
            denied=denied}) end))
    handle primary => (W.close work;raise primary)

  (* One scheduler traversal over the retained rows and positive Goal;
     unchanged rows retain their exact original facts. [ops] are the
     scheduler's entrypoints for one traversal kind. *)
  fun build_policy label (PolicyPreparation {work,graph,root,sources,rows,
      discoveries,goal_view,denial_view,check_type,scope_opened,built,...})
      {native_contract} ops =
    (let
      val {begin,run_assumption,run_goal,source_conversion,
           denial_conversion} = ops
      val _ = use label built
      val profiles = List.concat (List.map
        (G.partial_profiles_with_policy graph root) discoveries)
      val scheduler = begin work
        {native_contract=native_contract,profiles=profiles,
         check_type=check_type,scope_opened=scope_opened}
      fun transport conversion fact = W.with_step work (fn () =>
        (W.spend_policy work 1;
         F.binder_transport_with_policy work conversion fact))
      val {assumptions=originals,denied} = W.with_step work (fn () =>
        F.originals_with_policy work)
      fun process [] [] = []
        | process ((row:policy_row)::rest) (original::more) =
            let val result = case #view row of NONE => NONE
                  | SOME view => run_assumption scheduler
                      {occurrence= #occurrence row,view=SOME view}
                val fact = case result of NONE => original
                  | SOME actual => transport
                      (source_conversion scheduler actual) original
            in fact::process rest more end
        | process _ _ = raise ERR label "original assumption count changed"
      val assumptions = process rows originals
      val positive = case goal_view of NONE => NONE
        | SOME view => run_goal scheduler {view=SOME view}
      val (goal,negative) = case positive of
          NONE => (#node (S.goal_source sources),denied)
        | SOME actual =>
            let val view = case denial_view of SOME view => view
                  | NONE => raise ERR label
                      "missing actual original denial view"
                val conversion = denial_conversion scheduler actual view
                val goal = T.target_with_policy_for actual
            in (goal,transport conversion denied) end
    in W.with_step work (fn () =>
        GP.from_portfolio (F.validate_portfolio_with_policy work
          {assumptions=assumptions,goal=goal,denied=negative}))
    end)
    handle primary => (W.close work;raise primary)

  fun beta_with_policy label run_assumption run_goal prepared contract =
    build_policy label prepared contract
      {begin=T.begin_with_policy,run_assumption=run_assumption,
       run_goal=run_goal,
       source_conversion=T.source_conversion_with_policy_for,
       denial_conversion=T.denial_conversion_with_policy_for}

  (* Genuine root-beta execution only. Carrier rules and recursive descent
     remain separate. *)
  fun build_root_beta_with_policy prepared =
    beta_with_policy "build_root_beta_with_policy"
      T.run_root_beta_assumption_with_policy
      T.run_root_beta_goal_with_policy prepared
  (* Genuine application descent plus beta execution. Standalone binder
     bodies and carrier rules remain separate. *)
  fun build_application_beta_with_policy prepared =
    beta_with_policy "build_application_beta_with_policy"
      T.run_recursive_application_beta_assumption_with_policy
      T.run_recursive_application_beta_goal_with_policy prepared
  (* Genuine application/body traversal. Native admission remains the same
     actual captured caller contract. *)
  fun build_scope_beta_with_policy prepared =
    beta_with_policy "build_scope_beta_with_policy"
      T.run_recursive_scope_beta_assumption_with_policy
      T.run_recursive_scope_beta_goal_with_policy prepared
  (* Complete carrier then beta traversal. Native admission remains the
     same actual captured caller contract. *)
  fun build_carrier_with_policy prepared contract =
    build_policy "build_carrier_with_policy" prepared contract
      {begin=T.begin_carrier_with_policy,
       run_assumption=T.run_carrier_assumption_with_policy,
       run_goal=T.run_carrier_goal_with_policy,
       source_conversion=T.carrier_source_conversion_with_policy_for,
       denial_conversion=T.carrier_denial_conversion_with_policy_for}
end
