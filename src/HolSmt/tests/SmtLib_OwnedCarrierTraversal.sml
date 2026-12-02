(* Canonical owned carrier traversal followed by the complete beta stage.
   Unequal-cap and whole-stage resource/cost qualification remain open. *)
structure SmtLib_OwnedCarrierTraversal :> SmtLib_OwnedCarrierTraversal =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure F = SmtReplayFocusAdmission
  structure D = SmtReplayOwnedTransport
  structure R = SmtLib_TraversalRootRecognition
  structure B = SmtReplayRecordedBeta
  structure C = SmtLib_GraphCarrierRoot
  structure Laws = SmtLib_CarrierLaws
  val _ = SmtReplayFocusAdmission.initial
  val _ = SmtReplayOwnedTransport.lift_lambda_admitted
  val _ = SmtReplayOwnedTransport.start
  val _ = SmtLib_TraversalRootRecognition.inspect
  val _ = SmtLib_CarrierLaws.begin
  val _ = SmtLib_GraphCarrierRoot.prepare_closure
  val _ = SmtLib_CarrierTopDepthFn.loaded

  structure T =
  struct
    datatype owner = Owner of
      {graph : G.graph,root : G.scope,sources : S.sources,
       work : W.portfolio,laws : Laws.owner,next : int ref,
       check_type : Type.hol_type -> unit,
       scope_opened : G.scope -> unit}
    datatype origin = SourceRoot | UnopenedSourceRoot
                    | OpenedPositiveRoot | UnopenedPositiveRoot
    datatype focus = Focus of
      {dynamic : D.focus,admission : F.focus,
       node : G.node,traversal : G.scope,origin : origin}
    datatype conversion = Conversion of
      {dynamic : D.conversion,initial : focus,target : focus}
    datatype shape = Atomic | Application of focus * focus | Binder of focus

    fun retire (Owner {work,...}) = W.close work
    fun protected owner action =
      action () handle primary => (retire owner;raise primary)
    fun expected (Owner {graph,sources,work,...}) traversal =
      {graph = graph,scope = traversal,sources = sources,work = work}
    fun unwrap_focus (Focus {dynamic,...}) = dynamic
    fun capture owner origin traversal dynamic admission =
      protected owner (fn () =>
        let val data = F.describe_for (expected owner traversal) admission
        in Focus {dynamic = dynamic,admission = admission,node = #node data,
                  traversal = traversal,origin = origin} end)
    fun unopened (Focus {origin,...}) = case origin of
        UnopenedPositiveRoot => true | UnopenedSourceRoot => true
      | _ => false
    fun unwrap_conversion (Conversion {dynamic,...}) = dynamic
    fun policy (owner as Owner {check_type,...}) ty =
      protected owner (fn () => check_type ty)
    fun observer (owner as Owner {scope_opened,...}) scope =
      protected owner (fn () => scope_opened scope)
    fun control (Owner {work,...}) =
      W.with_step work (fn () => W.spend work 1)
    fun ordinal (Owner {work,next,...}) =
      W.with_step work (fn () =>
        (W.spend work 1;
         let val value = !next
             val _ = next := value+1
         in value end))
    (* This wrapper owns each generated receipt: semantic equality proof
       is quoted/debited now, then F.generated uses a separate SAME W action.
       There is no externally supplied theorem/receipt or renewed allowance. *)
    fun wrap_conversion owner
        (initial as Focus {traversal,admission,origin,...}) converted =
      protected owner (fn () =>
        let val fact = D.closed_fact converted
              {ordinal = ordinal owner,check_type = policy owner}
            val generated = F.generated (expected owner traversal) admission fact
            val target = capture owner origin traversal
              (D.target_focus converted)
              generated
        in Conversion {dynamic = converted,initial = initial,target = target}
        end)
    fun view owner
        (Focus {dynamic = current,admission,node,traversal,origin}) =
      protected owner (fn () =>
      let val Owner {graph,...} = owner
      in if origin = UnopenedPositiveRoot orelse
          origin = UnopenedSourceRoot then Atomic else
        case G.view graph node of
          G.Application _ =>
            let val (left,right) = D.application_children current
                val (a,b) = F.application_children
                  (expected owner traversal) admission
            in Application (capture owner origin traversal left a,
                            capture owner origin traversal right b) end
        | G.AdmittedBinder _ =>
            let val closure = G.closure_child_binder graph traversal
                  (#child (F.describe_for (expected owner traversal) admission))
                val data = G.binder_closure_data graph traversal closure
                val dynamic = D.binder_body current
                val lower = F.binder_body (expected owner traversal) admission
            in Binder (capture owner origin
              (#body_frame data) dynamic lower) end
        | _ => Atomic
      end)
    fun inspect (owner as Owner {graph,sources,work,...})
        (Focus {traversal,admission,...}) =
      protected owner (fn () =>
        R.inspect_admitted
          {graph = graph,scope = traversal,sources = sources,
           work = work,admission = admission})
    fun beta owner focus = if unopened focus then NONE else
      let val probe = inspect owner focus
      in if not (R.beta probe) then NONE else protected owner (fn () =>
        let val Owner {graph,sources,work,...} = owner
            val Focus {dynamic = current,admission,...} = focus
            val result = B.execute (B.prepare_admitted
              {graph = graph,scope = D.scope current,sources = sources,
               work = work,ordinal = ordinal owner,
               admission = admission,
               check_type = policy owner,
               scope_opened = observer owner})
        in SOME (wrap_conversion owner focus (D.adopt_beta current result)) end)
      end
    fun carrier owner focus = if unopened focus then NONE else
      let val probe = inspect owner focus
      in case R.carrier probe of NONE => NONE
        | SOME kind => protected owner (fn () =>
          let
            val Owner {graph,sources,work,laws,...} = owner
            val Focus {dynamic = current,admission,...} = focus
            val traversal = D.scope current
            val flags = case kind of
                R.NumForall => {natural = true,universal = true}
              | R.NumExists => {natural = true,universal = false}
              | R.BagForall => {natural = false,universal = true}
              | R.BagExists => {natural = false,universal = false}
            val law = Laws.get laws flags
            val result = C.execute (C.prepare_closure_admitted
              {graph = graph,scope = traversal,sources = sources,work = work,
               ordinal = ordinal owner,
               admission = admission,law = law,
               check_type = policy owner,
               scope_opened = observer owner})
          in SOME (wrap_conversion owner focus (D.adopt_carrier current result)) end)
      end
    fun target _ (Conversion {target,...}) = target
    fun compose owner (Conversion {initial,dynamic = a,...})
        (Conversion {dynamic = b,...}) =
      protected owner (fn () =>
        wrap_conversion owner initial (D.compose
          {first = a,second = b,ordinal = ordinal owner,
           check_type = policy owner}))
    fun lift_application owner focus (left,right) =
      protected owner (fn () =>
        let val a = Option.map unwrap_conversion left
            val b = Option.map unwrap_conversion right
        in wrap_conversion owner focus (D.execute_application
          (D.prepare_application
            {parent = unwrap_focus focus,left = a,right = b,
             ordinal = ordinal owner,check_type = policy owner})) end)
    fun lift_binder owner (focus as Focus {dynamic = parent,admission,...})
        body =
      protected owner (fn () =>
        let val record_ordinal = ordinal owner
            val lift_ordinal = ordinal owner
        in wrap_conversion owner focus (D.lift_lambda_admitted
          {parent = parent,admission = admission,
           body = unwrap_conversion body,record_ordinal = record_ordinal,
           lift_ordinal = lift_ordinal,check_type = policy owner}) end)
    fun alpha_changed owner (Focus {admission,...}) conversion =
      protected owner (fn () =>
        D.alpha_changed_admitted
          {conversion = unwrap_conversion conversion,admission = admission})
  end

  structure Traverse = SmtLib_CarrierTopDepthFn (T)
  type owner = T.owner
  fun begin work {check_type,scope_opened} =
    let val sources = W.original_sources work
    in T.Owner
         {graph = S.owning_graph sources,root = S.owning_scope sources,
          sources = sources,work = work,
          laws = Laws.begin work {check_type = check_type},next = ref 4,
          check_type = check_type,scope_opened = scope_opened}
    end
  type result = T.conversion
  fun traverse owner origin dynamic lower =
    let val T.Owner {root,...} = owner
        val focus = T.capture owner origin root dynamic lower
    in Traverse.run (Traverse.start owner focus) end
  fun perform (owner as T.Owner {work,...}) {occurrence,view} finish =
    T.protected owner (fn () =>
      finish (traverse owner T.SourceRoot
        (D.start work {occurrence = occurrence,view = view})
        (F.initial work {occurrence = occurrence,view = view})))
  fun run_owned owner input = perform owner input (fn result => result)
  (* Genuine original assumption provenance; no opened recipe for NONE. *)
  fun run_assumption_owned (owner as T.Owner {work,...}) {occurrence,view} =
    T.protected owner (fn () =>
      let val dynamic = D.start_assumption work
            {occurrence = occurrence,view = view}
          val lower = F.initial_assumption work
            {occurrence = occurrence,view = view}
          val origin = case view of NONE => T.UnopenedSourceRoot
            | SOME _ => T.SourceRoot
      in traverse owner origin dynamic lower end)
  (* Only this constructor chooses positive provenance from a genuine
     registered view option. NONE is unchanged raw Goal DATA, never a
     fabricated opened recipe or a widened local-operation allowance. *)
  fun run_goal_owned (owner as T.Owner {work,...}) {view} =
    T.protected owner (fn () =>
      let val dynamic = D.start_goal work {view = view}
          val lower = F.initial_goal work {view = view}
          val origin = case view of NONE => T.UnopenedPositiveRoot
            | SOME _ => T.OpenedPositiveRoot
      in traverse owner origin dynamic lower end)
  fun canonical_endpoints _ result =
    let val {source,target,...} = D.endpoints (T.unwrap_conversion result)
    in {source = source,target = target} end
  fun canonical_fact owner result =
    T.protected owner (fn () =>
      D.closed_fact (T.unwrap_conversion result)
        {ordinal = T.ordinal owner,check_type = T.policy owner})
  fun source_conversion owner result =
    T.protected owner (fn () =>
      D.source_conversion (T.unwrap_conversion result)
        {ordinal = T.ordinal owner,check_type = T.policy owner})
  fun denial_conversion owner result {denial_view} =
    T.protected owner (fn () =>
      D.denial_conversion (T.unwrap_conversion result)
        {denial_view = denial_view,ordinal = T.ordinal owner,
         check_type = T.policy owner})
  fun restore_original owner result =
    T.protected owner (fn () =>
      D.restore_original (T.unwrap_conversion result)
        {ordinal = T.ordinal owner,check_type = T.policy owner})
  fun run owner input =
    perform owner input (Option.map (restore_original owner))
  val close = T.retire
end
