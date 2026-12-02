(* SAME original Source and Work; assertions precede positive Goal.
   Whole-assumption admission compatibility and full pipeline stay open. *)
structure SmtLib_OwnedPositiveGoalSourceStage :>
    SmtLib_OwnedPositiveGoalSourceStage =
struct
  structure T = SmtLib_OwnedCarrierTraversal
  structure F = SmtLib_GraphSourcePortfolio
  structure GP = SmtLib_GraphPreprocess
  val _ = SmtReplaySource.goal_source
  val _ = SmtLib_OwnedCarrierTraversal.run_goal_owned
  val _ = SmtLib_OwnedCarrierTraversal.denial_conversion
  val _ = SmtLib_GraphSourcePortfolio.binder_transport
  val _ = SmtLib_GraphPreprocess.from_portfolio
  structure Base = SmtLib_PositiveGoalSourceStageFn
    (struct open T val origin = "SmtLib_OwnedPositiveGoalSourceStage" end)
  (* G, S, W and ERR come from `open Base`. *)
  open Base
  fun build (owner as Owner
      {graph,sources,work,traversal,rows,phase,assumption_mode,goal_view,
       denial_view,denial_index,...}) =
    protected owner (fn () =>
      let
        val _ = if !phase = Ready then phase := Building else
          raise ERR "build" "stage already used or reentrant"
        fun original index = meta owner (fn () =>
          (W.spend work 1;F.original sources index))
        fun transport plan fact = meta owner (fn () =>
          (W.spend work 1;F.binder_transport plan fact))
        fun process ({occurrence,index,view,...} : row) =
          let val fact = original index
              val result = case assumption_mode of
                  OriginalProvenance => T.run_assumption_owned traversal
                    {occurrence = occurrence,view = view}
                | LegacyViews => (case view of SOME opened =>
                    T.run_owned traversal
                      {occurrence = occurrence,view = opened}
                  | NONE => raise ERR "build" "legacy opened view absent")
          in case result of NONE => fact | SOME converted =>
            transport (T.source_conversion traversal converted) fact end
        (* Ordered assertions consume the SAME persistent traversal owner
           before positive Goal. The positive record never becomes P.Source. *)
        val assumptions = List.map process rows
        val denied = original denial_index
        val (goal,negative) =
          case T.run_goal_owned traversal {view = goal_view} of
            NONE => (#node (S.goal_source sources),denied)
          | SOME converted =>
            let val {target,...} = T.canonical_endpoints traversal converted
                val view = case denial_view of SOME view => view
                  | NONE => raise ERR "build" "denial view missing"
                val plan = T.denial_conversion traversal converted
                  {denial_view = view}
            in (target,transport plan denied) end
        val validation = meta owner (fn () =>
          GP.from_portfolio (F.validate graph sources
            {assumptions = assumptions,goal = goal,denied = negative,
             template_limit = #template_limit (W.semantic_limits work)}))
        val _ = phase := Complete
      in validation end)
end
