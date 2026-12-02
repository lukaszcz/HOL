(* Root-frame compact scheduling. Private/kernel/full PLAN costs stay open. *)
structure SmtLib_CompactCarrierScheduler :> SmtLib_CompactCarrierScheduler =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure D = SmtReplayOwnedTransport
  structure Q = SmtReplayFocusAdmission
  structure R = SmtLib_TraversalRootRecognition
  structure B = SmtReplayRecordedBeta
  structure Carrier = SmtLib_GraphCarrierRoot
  structure Laws = SmtLib_CarrierLaws
  structure C = SmtReplayCanonGraph
  structure P = SmtReplayProof
  structure Core = SmtReplayOwnedLargeProofCore
  structure Scope = SmtReplayOwnedScopeReceipt
  structure Lambda = SmtReplayOwnedRealizedLambda
  val _ = SmtLib_GraphSelectedAuxiliary.describe_for
  val _ = SmtReplayOwnedTransport.start_auxiliary
  val _ = SmtReplayFocusAdmission.initial_auxiliary
  val _ = SmtReplayGraph.record_opened_type_projection
  val _ = SmtReplayCanonGraph.graph_realized_leaf
  val _ = SmtReplayCanonGraph.graph_realized_sequence
  val _ = SmtReplayOwnedLargeProofCore.realization_for
  val _ = SmtReplayGraph.carrier_alpha_source_for
  val _ = SmtReplayOwnedTransport.start_assumption
  val _ = SmtLib_TraversalRootRecognition.inspect_admitted
  val _ = SmtReplayRecordedBeta.prepare_admitted
  val _ = SmtLib_GraphCarrierRoot.prepare_closure_admitted
  val _ = SmtLib_CarrierLaws.begin
  val _ = SmtReplayOwnedRealizedLambda.prepare_admitted
  val ERR = Feedback.mk_HOL_ERR "SmtLib_CompactCarrierScheduler"
  datatype owner = Owner of
    {graph : G.graph,scope : G.scope,sources : S.sources,
     work : W.portfolio,limits : W.limits,laws : Laws.owner,next : int ref,
     root_receipt : Scope.receipt,
     local_receipts : (P.closed_fact * D.conversion) list ref,
     check_type : Type.hol_type -> unit,scope_opened : G.scope -> unit}
  type description =
    {node:G.node,child:G.closure_child,dynamic:D.focus,admission:Q.focus,
     frame:G.scope,receipt:Scope.receipt,category:Q.category}
  datatype focus = Focus of description
  datatype result = Result of C.graph_conversion
  type outcome = {source : focus,target : focus,recipe : C.graph_conversion,
                  original_recipe : C.graph_conversion,
                  bounded : D.conversion option,
                  body_result : Core.result option}
  datatype aux_target = AuxTarget of {target:focus,converted:D.conversion}
  datatype source_target = SourceTarget of
    {target:focus,raw:C.graph_conversion option}
  datatype raw_completion = RawReady of C.graph_conversion
    | RawPhases of C.graph_conversion * C.graph_conversion
  datatype raw_plan = RawAlpha of G.carrier_alpha * D.focus
    | RawApplication of G.node * raw_plan * raw_plan
    | RawClosed of G.carrier_alpha * D.conversion * G.node
  fun close (Owner {work,...}) = W.close work
  fun protected owner action = action ()
    handle primary => (close owner;raise primary)
  fun expected (Owner {graph,sources,work,...}) frame =
    {graph = graph,scope = frame,sources = sources,work = work}
  fun describe (Focus description) = description
  fun capture owner frame receipt dynamic admission =
    let val expectation = expected owner frame
        val lower = Q.describe_for expectation admission
        val upper = D.description_for dynamic
    in Focus {node = #node upper,child = #child lower,
        dynamic = dynamic,admission = admission,frame = frame,
        receipt = receipt,category = #category lower}
    end
  fun control (Owner {work,...}) = W.with_step work (fn () => W.spend work 1)
  fun ordinal (Owner {work,next,...}) = W.with_step work (fn () =>
    (W.spend work 1;let val n = !next in next := n+1;n end))
  fun normalization_ordinal owner = protected owner (fn () => ordinal owner)
  fun policy (Owner {check_type,...}) = check_type
  fun in_action (Owner {work,...}) action =
    W.with_step work (fn () => action (fn () => W.spend work 1))
  fun identity (owner as Owner {graph,...}) focus =
    let val data = describe focus
    in in_action owner (fn observe => C.graph_identity graph
      (#frame data) {observe = observe} (#node data)) end
  fun realize (owner as Owner {work,...}) focus recipe =
    let val data = describe focus
        val plan = Core.prepare_in_scope work
          {frame = #receipt data,conversion = recipe,
          ordinal = ordinal owner,check_type = policy owner}
        val receipt = Core.execute work plan
        (* Both generated admissions below retain this SAME Core receipt. *)
        val dynamic = D.adopt_compact (#dynamic data) receipt
        val admission = Q.generated_compact (expected owner (#frame data))
          (#admission data) receipt
        val target = capture owner (#frame data) (#receipt data)
          (D.target_focus dynamic) admission
    in {source = focus,target = target,recipe = recipe,
      original_recipe = recipe,bounded = SOME dynamic,
      body_result = SOME receipt}
      : outcome end
  (* The only closed-phase constructor prepares and executes this exact
     program, then wraps the SAME opaque result receipt. No theorem/node
     pair, semantic-node witness table or caller phase token is accepted. *)
  fun seal_program (owner as Owner {work,...}) focus program =
    let val data = describe focus
        val plan = Core.prepare_in_scope work
          {frame = #receipt data,conversion = program,
           ordinal = ordinal owner,check_type = policy owner}
        val result = Core.execute work plan
        val closed = in_action owner (fn observe =>
          C.graph_realized_leaf work
            {realization = Core.realization_for result,
             observe = observe})
    in (closed,result) end
  (* A composed parent closes with its ALREADY executed Core result.
     The next ancestor sees one genuine leaf, rather than every old parent
     equality frame. Coherent legacy/fused parents retain their old route. *)
  fun close_application (owner as Owner {work,...}) focus
      (result : outcome) =
    let val body = case #body_result result of SOME receipt => receipt
          | NONE => raise ERR "close_application"
              "missing already executed application result"
        val closed = in_action owner (fn observe =>
          C.graph_realized_leaf work
            {realization = Core.realization_for body,
             observe = observe})
    in {source = #source result,target = #target result,recipe = closed,
      original_recipe = #original_recipe result,bounded = #bounded result,
      body_result = SOME body} : outcome end
  fun join owner original NONE second = second
    | join owner original first NONE = first
    | join (owner as Owner {graph,...}) original
        (SOME (a : outcome)) (SOME (b : outcome)) =
        let val middle = describe (#target a)
            (* Retain the exact phase recipes independently of their closed
               realization leaves. Same-node phases keep distinct objects. *)
            val history = in_action owner (fn observe =>
              C.graph_sequence graph (#frame middle)
                {first = #original_recipe a,second = #original_recipe b,
                 observe = observe})
            val (left,_) = seal_program owner (#source a) (#recipe a)
            val (right,_) = seal_program owner (#source b) (#recipe b)
            val sequence = in_action owner (fn observe =>
              C.graph_sequence graph (#frame middle)
                {first = left,second = right,observe = observe})
            val converted = realize owner original sequence
            val Owner {work,...} = owner
            val body = case #body_result converted of SOME result => result
              | NONE => raise ERR "join" "missing genuine closed phase result"
            val closed = in_action owner (fn observe =>
              C.graph_realized_leaf work
                {realization = Core.realization_for body,
                 observe = observe})
        in SOME {source = original,target = #target converted,recipe = closed,
          original_recipe = history,bounded = #bounded converted,
          body_result = SOME body} end
  fun local_result (owner as Owner {graph,work,limits,...}) focus converted =
    let val data = describe focus
        val expectation = expected owner (#frame data)
        val fact = D.closed_fact converted
          {ordinal = ordinal owner,check_type = policy owner}
        val Owner {local_receipts,...} = owner
        val _ = local_receipts := (fact,converted) :: !local_receipts
        val admission = Q.generated expectation (#admission data) fact
        val target = capture owner (#frame data) (#receipt data)
          (D.target_focus converted) admission
        val recipe = in_action owner (fn observe =>
          C.graph_conversion_with_closed graph (#frame data)
            {template_limit = #template_limit limits,revisit = false,
             propose = fn node =>
               if node = #node data then SOME fact else NONE,
             observe = observe} (#node data))
    in {source = focus,target = target,recipe = recipe,
      original_recipe = recipe,bounded = SOME converted,body_result = NONE}
      : outcome end
  fun probe owner carrier focus =
    let val _ = control owner
        val Owner {graph,sources,work,laws,scope_opened,...} = owner
        val data = describe focus
        val checked = R.inspect_admitted
          {graph = graph,scope = #frame data,sources = sources,work = work,
           admission = #admission data}
    in if carrier then case R.carrier checked of NONE => NONE
      | SOME kind =>
        let val flags = case kind of
                R.NumForall => {natural = true,universal = true}
              | R.NumExists => {natural = true,universal = false}
              | R.BagForall => {natural = false,universal = true}
              | R.BagExists => {natural = false,universal = false}
            val law = Laws.get laws flags
            val receipt = Carrier.execute (Carrier.prepare_closure_admitted
              {graph = graph,scope = #frame data,sources = sources,work = work,
               ordinal = ordinal owner,admission = #admission data,law = law,
               check_type = policy owner,
               scope_opened = scope_opened})
        in SOME (local_result owner focus
          (D.adopt_carrier (#dynamic data) receipt)) end
      else if R.beta checked then
        let val receipt = B.execute (B.prepare_admitted
              {graph = graph,scope = #frame data,sources = sources,work = work,
               ordinal = ordinal owner,admission = #admission data,
               check_type = policy owner,
               scope_opened = scope_opened})
        in SOME (local_result owner focus
          (D.adopt_beta (#dynamic data) receipt)) end
      else NONE
    end
  (* Compare actual canonical constructor incidence. Equal retained holes
     are reflexive aliases; unequal IDs alone never decide alpha inequality.
     A differing binder/opaque boundary uses the existing bounded decision. *)
  fun same (owner as Owner {graph,work,...}) left right =
    let val a = describe left val b = describe right
        val frame = #frame a
    in W.with_step work (fn () =>
      let val memo = ref ([] : (G.node * G.node * bool) list)
          fun tick () = W.spend work 1
          fun lookup _ _ [] = NONE
            | lookup x y ((a,b,result)::rest) =
                (tick ();if x = a andalso y = b then SOME result
                 else lookup x y rest)
          fun compare x y =
            let val _ = tick ()
                val nx = G.closure_child_node graph frame x
                val ny = G.closure_child_node graph frame y
            in if nx = ny then true else
              case lookup nx ny (!memo) of SOME result => result | NONE =>
                let val result = if G.type_id graph nx <> G.type_id graph ny
                      then false else case (G.view graph nx,G.view graph ny) of
                      (G.Application _,G.Application _) =>
                        let val (xf,xx) =
                              G.closure_application_children graph frame x
                            val (yf,yx) =
                              G.closure_application_children graph frame y
                        in compare xf yf andalso compare xx yx end
                    | (G.Application _,_) => false
                    | (_,G.Application _) => false
                    | _ => SmtReplayOwnedAlpha.same_inside work
                        {caller = frame,traversal = frame,left = x,right = y}
                    val _ = tick ()
                    val _ = memo := (nx,ny,result) :: !memo
                in result end
            end
      in compare (#child a) (#child b) end)
    end
  fun after original NONE = original
    | after _ (SOME (result : outcome)) = #target result
  fun repeat owner carrier original =
    let fun loop current accumulated = case probe owner carrier current of
            NONE => (current,accumulated)
          | SOME result =>
              loop (#target result)
                (join owner original accumulated (SOME result))
    in loop original NONE end
  fun top owner cache carrier original =
    let val data = describe original
        fun lookup [] = NONE
          | lookup ((node,frame,category,result)::rest) =
              (control owner;if node = #node data andalso frame = #frame data
                andalso category = #category data then SOME result
               else lookup rest)
    in case lookup (!cache) of SOME NONE => NONE
      | SOME (SOME (result : outcome)) => SOME
          {source = original,target = #target result,recipe = #recipe result,
           original_recipe = #original_recipe result,
           bounded = #bounded result,body_result = #body_result result}
      | NONE =>
        let val result = top_fresh owner cache carrier original
            val _ = control owner
            val _ = cache := (#node data,#frame data,#category data,result)
              :: !cache
        in result end
    end
  and top_fresh owner cache carrier original =
    let val _ = control owner
        val (middle,initial) = repeat owner carrier original
        val descent = descend owner cache carrier middle
    in case descent of NONE => initial | SOME changed =>
      if same owner middle (#target changed) then initial else
      let val prefix = join owner original initial (SOME changed)
          val target = #target changed
      in case probe owner carrier target of NONE => prefix | SOME retry =>
        let val prefix = join owner original prefix (SOME retry)
            val suffix = top owner cache carrier (#target retry)
        in join owner original prefix suffix end
      end end
  and descend (owner as Owner {graph,...}) cache carrier focus =
    let val _ = control owner val data = describe focus
        val frame = #frame data
    in case G.view graph (#node data) of
        G.Application _ =>
          let val (a,b) = D.application_children (#dynamic data)
              val (qa,qb) = Q.application_children (expected owner frame)
                (#admission data)
              val left = capture owner frame (#receipt data) a qa
              val right = capture owner frame (#receipt data) b qb
              (* The original right focus is used after the left finishes. *)
              val l = top owner cache carrier left
              val r = top owner cache carrier right
          in case (l,r) of (NONE,NONE) => NONE | _ =>
            let val lr = case l of NONE => identity owner left
                  | SOME result => #recipe result
                val rr = case r of NONE => identity owner right
                  | SOME result => #recipe result
                val recipe = in_action owner (fn observe =>
                  C.graph_application_fused graph frame
                    {source = #node data,left = lr,right = rr,
                     observe = observe})
                val converted = realize owner focus recipe
                val composed = in_action owner (fn observe =>
                  let val descriptor = C.graph_recipe_steps
                        {observe = observe} recipe
                      fun root [] = raise ERR "application"
                            "missing authentic root recipe frame"
                        | root ((row : C.recipe_step) :: rest) =
                            (observe ();
                             if #id row = #root descriptor then #kind row
                             else root rest)
                  in root (#steps descriptor) <> C.LegacyStep end)
            in SOME (if composed then close_application owner focus converted
              else converted) end
          end
      | G.AdmittedBinder _ =>
          let val body = D.binder_body (#dynamic data)
              val qb = Q.binder_body (expected owner frame) (#admission data)
              val Owner {work,...} = owner
              val body_receipt = Scope.body work
                (#receipt data) (#child data)
              val body_focus =
                capture owner (D.scope body) body_receipt body qb
          in case top owner cache carrier body_focus of NONE => NONE
            | SOME result =>
              let val body_result = case #body_result result of
                    SOME proof => proof
                  | NONE => case #body_result (realize owner body_focus
                      (#recipe result)) of SOME proof => proof
                    | NONE => raise ERR "binder" "missing opaque Core body"
                  val plan = Lambda.prepare_admitted work
                    {frame = #receipt data,admission = #admission data,
                     body = body_result,ordinal = ordinal owner,
                     check_type = policy owner}
                  val receipt = Lambda.execute work plan
              in SOME (local_result owner focus
                (D.adopt_realized_lambda (#dynamic data) receipt)) end
          end
      | _ => NONE
    end
  fun raw_rebase (owner as Owner
      {graph,scope,work,limits,local_receipts,...}) focus semantic compact =
    let
      val dynamic = #dynamic (describe focus)
      val saved = D.root_sources dynamic
      val raw = #node (#original saved)
      val recipe = W.with_step work (fn () =>
        let
          val cap = #template_limit limits
          fun tick () = W.spend work 1
          fun allowance () =
            W.work_limit work - #charged (W.audit work)
          fun retain result =
            let val data = G.carrier_alpha_data graph scope result
                val _ = W.spend work (#visits data)
            in data end
          val root_receipt = G.carrier_alpha_for graph scope (allowance ())
            {original = raw,source = #opened saved}
          val _ = ignore (retain root_receipt)
          fun plus a b = if a > cap orelse b > cap-a then
              raise ERR "raw_prefix" "bounded Alpha leaf exceeds template"
            else a+b
          (* Actual profile/type inventories are callback-free; each
             inventory unit is paid. *)
          fun type_size ty =
            (W.spend work 1;if Type.is_vartype ty then 1 else
              List.foldl (fn (ty,n) => plus n (type_size ty)) 1
                (#2 (Type.dest_type ty)))
          val types = ref ([] : Type.hol_type list)
          fun profile child =
            let val _ = W.spend work 1
                val node = G.closure_child_node graph scope child
                val ty = G.type_of graph node val ann = type_size ty
                val _ = types := ty :: !types
            in case G.view graph node of G.Application _ =>
                  let val (f,x) = G.closure_application_children
                        graph scope child
                      val (ar,ai,aa) = profile f
                      val (br,bi,ba) = profile x
                  in (plus 1 (plus ar br),plus 1 (plus ai bi),
                    plus ann (plus aa ba)) end
              | G.AdmittedBinder _ =>
                  let val binder = G.closure_child_binder graph scope child
                      val data = G.binder_closure_data graph scope binder
                      val variable_type = G.type_of graph (#binder data)
                      val _ = types := variable_type :: !types
                      val variable_ann = type_size variable_type
                      val (r,i,a) = profile
                        (G.binder_closure_body graph scope binder)
                  in (plus 1 r,plus 2 i,plus ann (plus variable_ann a)) end
              | G.OpaqueRetained => raise ERR "raw_prefix"
                  "different opaque Alpha leaf lacks bounded closure"
              | _ => (1,1,ann)
            end
          fun equation (ar,ai,aa) (br,bi,ba) ty =
            (plus 3 (plus ar br),plus 3 (plus ai bi),
             plus 6 (plus (plus ty (plus ty ty)) (plus aa ba)))
          fun alpha_leaf raw rich
              (data : {original : G.node,source : G.source,
                       annotation : G.closure_child,visits : int}) converted =
            let val source_view = #source data
                val target_child = G.closure_root graph scope rich
                val _ = types := []
                val a = profile (#annotation data)
                val b = profile target_child
                val ty = type_size (G.type_of graph rich)
                (* Keep the original full raw/rich Alpha operand envelope,
                   even when the local semantic result is much smaller. *)
                val quotes = [equation a a ty,equation b b ty,
                  equation a b ty,equation a b ty]
                val _ = List.app (fn (_,i,a) =>
                  (W.spend work i;W.spend work a)) quotes
                val identity = G.plan_identity_closure_view graph scope cap
                  {target = target_child,retain = [#annotation data]}
                val _ = List.app (policy owner) (!types)
                val target_view = G.execute_identity_closure_view identity
                val theorem = case converted of NONE => #bridge source_view
                  | SOME leaf =>
                      let val _ = tick ()
                          val actual = D.endpoints leaf
                          val _ = tick ()
                      in Thm.TRANS (#bridge source_view) (#theorem actual) end
                val converted = P.record_typed_conversion graph scope
                  {source = raw,source_view = source_view,target = rich,
                   target_view = target_view,theorem = theorem,
                   template_limit = cap,check_type = policy owner}
            in C.graph_leaf graph scope {conversion = converted,
              template_limit = cap,observe = tick} end
          (* These private searches are callback-free; pay each probe. *)
          fun lookup node [] = (W.spend work 1;NONE)
            | lookup node ((old,recipe)::rest) =
                (W.spend work 1;
                 if old = node then SOME recipe else lookup node rest)
          val memo = ref ([] : (G.node * C.graph_conversion) list)
          fun visit receipt current =
            let val _ = tick ()
                val data = G.carrier_alpha_data graph scope receipt
                val raw = #original data
                val rich = #node (D.description_for current)
            in case lookup raw (!memo) of SOME recipe => recipe | NONE =>
              let val result = if raw = rich then C.graph_identity graph scope
                    {observe = tick} raw else case G.view graph raw of
                    G.Application (f,x) =>
                      let val (a,b) = D.application_children current
                          val (left,right) =
                            G.carrier_alpha_application_children graph scope
                              (allowance ()) receipt
                          val _ = retain left val _ = retain right
                          val l = visit left a val r = visit right b
                      in C.graph_application_fused graph scope
                        {source = raw,left = l,right = r,observe = tick} end
                  | _ =>
                      let val leaf = alpha_leaf raw rich data NONE
                          val projection = G.record_opened_type_projection
                            graph scope (allowance ()) receipt
                          val _ = W.spend work
                            (G.opened_type_projection_visits graph scope
                              projection)
                      in leaf end
                  val _ = memo := (raw,result) :: !memo
              in result end
            end
          (* Fixed recipe/receipt correspondence precedes proof and policy.
             A slot is selected by exact private fact identity, never by a
             caller theorem/node or merely matching semantic endpoints. *)
          val {root,steps} = C.graph_recipe_steps {observe = tick} semantic
          fun row id [] =
                (W.spend work 1;
                 raise ERR "raw_rebase" "missing private recipe ID")
            | row id ((item : C.recipe_step)::rest) =
                (W.spend work 1;
                 if #id item = id then item else row id rest)
          fun leaf held [] = (W.spend work 1;NONE)
            | leaf held ((fact,converted)::rest) =
                (W.spend work 1;if Portable.pointer_eq (held,fact) then
                  SOME converted else leaf held rest)
          val planned = ref ([] : (int * G.node * raw_plan option) list)
          fun cached_plan id raw [] = (W.spend work 1;NONE)
            | cached_plan id raw ((old,node,answer)::rest) =
                (W.spend work 1;if old = id andalso node = raw then SOME answer
                 else cached_plan id raw rest)
          fun plan id alpha current =
            let val _ = tick ()
                val data = G.carrier_alpha_data graph scope alpha
                val step = row id steps
                fun children (a,b) =
                  let val (left,right) =
                        G.carrier_alpha_application_children graph scope
                          (allowance ()) alpha
                      val _ = ignore (retain left)
                      val _ = ignore (retain right)
                      val (f,x) = D.application_children current
                  in case (plan a left f,plan b right x) of
                      (SOME a,SOME b) =>
                        SOME (RawApplication (#original data,a,b))
                    | _ => NONE end
            in case cached_plan id (#original data) (!planned) of
                SOME answer => answer
              | NONE =>
                let val answer = if #kind step = C.SequenceRecipe orelse
                Option.isSome (#prefix step) orelse
                Option.isSome (#continuation step) then NONE
              else case (#closed step,#conversion step) of
                  (SOME fact,NONE) =>
                    if #kind step = C.LegacyStep andalso
                        #current step = #source step then
                      (case leaf fact (!local_receipts) of NONE => NONE
                       | SOME converted => SOME (RawClosed
                           (alpha,converted,#result step)))
                    else NONE
                | (NONE,NONE) =>
                    if #current step <> #result step then NONE else
                      (case #children step of SOME pair => children pair
                       | NONE => if #source step = #result step then
                           SOME (RawAlpha (alpha,current)) else NONE)
                | _ => NONE
                    val _ = planned :=
                      (id,#original data,answer) :: !planned
                in answer end
            end
          val assembled = ref ([] : (raw_plan * C.graph_conversion) list)
          fun cached_assembly item [] = (W.spend work 1;NONE)
            | cached_assembly item ((old,recipe)::rest) =
                (W.spend work 1;
                 if Portable.pointer_eq (item,old) then SOME recipe
                 else cached_assembly item rest)
          fun assemble item =
            case cached_assembly item (!assembled) of SOME recipe => recipe
              | NONE =>
                let val recipe = assemble_fresh item
                    val _ = assembled := (item,recipe) :: !assembled
                in recipe end
          and assemble_fresh (RawAlpha (alpha,current)) = visit alpha current
            | assemble_fresh (RawApplication (source,a,b)) =
                let val left = assemble a val right = assemble b
                in C.graph_application_fused graph scope
                  {source = source,left = left,right = right,
                   observe = tick} end
            | assemble_fresh (RawClosed (alpha,converted,target)) =
                let val _ = tick ()
                    val data = G.carrier_alpha_data graph scope alpha
                in alpha_leaf (#original data) target data (SOME converted) end
          val result = case plan root root_receipt dynamic of
              SOME plan => RawReady (assemble plan)
            | NONE => RawPhases (visit root_receipt dynamic,compact)
        in result end)
      (* The raw Alpha prefix is closed on the original Root receipt. It
         is proof assembly only, never adopted as a forged D target focus. *)
      val result = case recipe of RawReady ready => ready
        | RawPhases (prefix,continuation) =>
          let val (first,_) = seal_program owner focus prefix
              val (second,_) = seal_program owner focus continuation
          in in_action owner (fn observe =>
            C.graph_realized_sequence work
              {first = first,second = second,observe = observe}) end
    in result end
  fun begin work {check_type,scope_opened} =
    let val sources = W.original_sources work
        val root_receipt = Scope.root work
    in Owner {graph = S.owning_graph sources,scope = S.owning_scope sources,
        sources = sources,work = work,limits = W.semantic_limits work,
        laws = Laws.begin work {check_type = check_type},next = ref 4,
        root_receipt = root_receipt,local_receipts = ref [],
        check_type = check_type,scope_opened = scope_opened}
    end
  fun perform (owner as Owner {work,scope,root_receipt,...}) goal
      occurrence view = protected owner (fn () =>
    case view of NONE => NONE
      | SOME _ =>
       let val dynamic = if goal then D.start_goal work {view = view}
             else D.start_assumption work {occurrence = occurrence,view = view}
           val admission = if goal then Q.initial_goal work {view = view}
             else Q.initial_assumption work
               {occurrence = occurrence,view = view}
           val original = capture owner scope root_receipt dynamic admission
           val carrier_cache = ref []
           val carrier = top owner carrier_cache true original
           val middle = after original carrier
           (* Complete carrier phase precedes the first beta probe. *)
           val beta_cache = ref []
           val beta = top owner beta_cache false middle
           val complete = join owner original carrier beta
       in case complete of NONE => NONE | SOME converted =>
            if same owner original (#target converted) then NONE else
            SOME (Result (raw_rebase owner original
              (#original_recipe converted) (#recipe converted)))
       end)
  fun run_assumption_owned owner {occurrence,view} =
    perform owner false occurrence view
  fun run_goal_owned owner {view} = perform owner true (~1) view
  (* Exact selected auxiliary entry. The fixed producer traversal completes
     before selecting changed/identity syntax. Both routes close by the SAME
     scoped Core and return a genuine D equality for the fixed continuation;
     no exception or unsupported branch is mapped to identity. *)
  fun run_aux_target_owned (owner as Owner {work,scope,root_receipt,...})
      {law} = protected owner (fn () =>
    let val dynamic = D.start_auxiliary work {law = law}
        val admission = Q.initial_auxiliary work {law = law}
        val original = capture owner scope root_receipt
          dynamic admission
        val carrier_cache = ref []
        val carrier = top owner carrier_cache true original
        val middle = after original carrier
        val beta_cache = ref []
        val beta = top owner beta_cache false middle
        val complete = join owner original carrier beta
        val (target,recipe) = case complete of NONE =>
              (original,identity owner original)
          | SOME changed => if same owner original (#target changed) then
              (original,identity owner original)
            else (#target changed,#recipe changed)
        val closed = realize owner original recipe
        val converted = case #bounded closed of SOME converted => converted
          | NONE => raise ERR "run_aux_owned" "missing owned D result"
    in AuxTarget {target=target,converted=converted} end)
  fun run_aux_owned owner request =
    case run_aux_target_owned owner request of
      AuxTarget {converted,...} => converted
  fun aux_target_for (AuxTarget {target,converted}) =
    let val {dynamic,admission,receipt,...} = describe target
    in {dynamic=dynamic,admission=admission,frame=receipt,
        conversion=converted} end

  (* Additive whole NUM handoff. The old perform/run APIs remain exact.
     The numeric consumer needs the actual original pair even when the
     carrier scan proved NONE; it must not reconstruct that pair later. *)
  fun perform_source_target (owner as Owner
      {work,scope,root_receipt,...}) goal occurrence view =
    protected owner (fn () =>
    let val dynamic = if goal then D.start_goal work {view=view}
          else D.start_assumption work {occurrence=occurrence,view=view}
        val admission = if goal then Q.initial_goal work {view=view}
          else Q.initial_assumption work {occurrence=occurrence,view=view}
        val original = capture owner scope root_receipt
          dynamic admission
        val (target,raw) = case view of NONE => (original,NONE)
          | SOME _ =>
            let val carrier = top owner (ref []) true original
                val middle = after original carrier
                val beta = top owner (ref []) false middle
                val complete = join owner original carrier beta
                val (target,history,recipe) = case complete of NONE =>
                      let val identity = identity owner original
                      in (original,identity,identity) end
                  | SOME converted =>
                      if same owner original (#target converted) then
                        let val identity = identity owner original
                        in (original,identity,identity) end
                      else (#target converted,#original_recipe converted,
                        #recipe converted)
            in (target,SOME (raw_rebase owner original history recipe)) end
    in SourceTarget {target=target,raw=raw} end)
  fun run_assumption_target_owned owner {occurrence,view} =
    perform_source_target owner false occurrence view
  fun run_goal_target_owned owner {view} =
    perform_source_target owner true (~1) view
  fun source_target_for (SourceTarget {target,raw}) =
    let val {dynamic,admission,receipt,...} = describe target
    in {dynamic=dynamic,admission=admission,frame=receipt,raw=raw} end
  fun graph_conversion_for (Result raw) = raw
  structure PolicyScheduler =
  struct
    structure NC=SmtReplayNativeContract
    structure RP=SmtReplayResourcePolicy
    datatype owner=Owner of
      {work:W.portfolio,graph:G.graph,root:G.scope,
       sources:S.sources,limits:RP.semantic_policy,contract:NC.contract,
       profiles:G.policy_opaque_profile list,frame:Scope.receipt,
       next:int ref,
       check_type:Type.hol_type -> unit,scope_opened:G.scope -> unit}
    datatype focus=Focus of
      {dynamic:D.policy_focus,admission:Q.policy_focus}
    type result=D.policy_conversion

    fun protected work action=action () handle primary=>
      (W.close work;raise primary)
    fun expected (Owner {work,graph,root,sources,...})=
      {graph=graph,scope=root,sources=sources,work=work}
    fun ordinal (Owner {work,next,...})=
      W.with_step work (fn()=>
        (W.spend_policy work 1;
         let val value= !next in next:=value+1;value end))
    fun begin work {native_contract,profiles,check_type,scope_opened}=
      protected work (fn()=>
        let val sources=W.original_sources work
        in Owner {work=work,graph=S.owning_graph sources,
             root=S.owning_scope sources,sources=sources,
             limits=W.semantic_policy work,contract=native_contract,
             profiles=profiles,frame=Scope.root_with_policy work,
             next=ref 0,check_type=check_type,scope_opened=scope_opened}
        end)
    fun policy (Owner {check_type,...})=check_type
    fun observe (Owner {scope_opened,...})=scope_opened

    (* This first executable slice reduces actual ROOT redexes only. It
       does not claim carrier recognition, descent, or full normalization.
       The Beta producer admits the genuine shape. *)
    fun probe (owner as Owner {work,graph,root,sources,contract,...})
        (Focus {dynamic,admission})=
      let val node= #node (D.description_with_policy_for dynamic)
          val beta=W.with_step work (fn()=>
            (W.spend_policy work 1;
             case G.view graph node of
               G.Application (operator,_)=>
                 (W.spend_policy work 1;
                  case G.view graph operator of
                    G.AdmittedBinder _=>true | _=>false)
             | _=>false))
      in if not beta then NONE else
        let val receipt=B.execute_with_policy
              (B.prepare_admitted_with_policy
                {graph=graph,scope=root,sources=sources,work=work,
                 ordinal=ordinal owner,admission=admission,
                 native_budget=contract,check_type=policy owner,
                 scope_opened=observe owner})
            val conversion=D.adopt_beta_with_policy dynamic receipt
            val fact=D.closed_fact_with_policy_for conversion
              {ordinal=ordinal owner,check_type=policy owner}
            val generated=Q.generated_with_policy (expected owner)
              admission fact
        in SOME (Focus {dynamic=D.target_focus_with_policy conversion,
          admission=generated},conversion) end
      end
    fun run (owner as Owner {work,...}) original=
      protected work (fn()=>
        let fun loop current saved=case probe owner current of
                NONE=>saved
              | SOME (target,step)=>
                  loop target (SOME (case saved of NONE=>step
                    | SOME first=>D.compose_with_policy
                        {first=first,second=step,ordinal=ordinal owner,
                         check_type=policy owner}))
        in loop original NONE end)
    fun assumption (owner as Owner {work,contract,profiles,...})
        {occurrence,view}=
      protected work (fn()=>
        let val dynamic=D.start_assumption_with_policy work
              {occurrence=occurrence,view=view,native_contract=contract,
               profiles=profiles}
            val admission=Q.initial_assumption_with_policy work
              {occurrence=occurrence,view=view}
        in run owner (Focus {dynamic=dynamic,admission=admission}) end)
    fun goal (owner as Owner {work,contract,profiles,...}) {view}=
      protected work (fn()=>
        let val dynamic=D.start_goal_with_policy work
              {view=view,native_contract=contract,profiles=profiles}
            val admission=Q.initial_goal_with_policy work {view=view}
        in run owner (Focus {dynamic=dynamic,admission=admission}) end)
    fun source_for owner conversion=
      D.source_conversion_with_policy conversion
        {ordinal=ordinal owner,check_type=policy owner}
    fun denial_for owner conversion denial_view=
      D.denial_conversion_with_policy conversion
        {denial_view=denial_view,ordinal=ordinal owner,
         check_type=policy owner}
    fun target_for conversion= #target (D.endpoints_with_policy conversion)
  end
  type policy_owner=PolicyScheduler.owner
  type policy_result=PolicyScheduler.result
  val begin_with_policy=PolicyScheduler.begin
  val run_root_beta_assumption_with_policy=PolicyScheduler.assumption
  val run_root_beta_goal_with_policy=PolicyScheduler.goal
  val source_conversion_with_policy_for=PolicyScheduler.source_for
  val denial_conversion_with_policy_for=PolicyScheduler.denial_for
  val target_with_policy_for=PolicyScheduler.target_for
  (* Application descent keeps paired genuine D/Q paths. An abstraction
     which is not the operator of a beta redex remains unchanged here;
     descending its body requires the separate exact-body Lambda producer. *)
  structure RecursiveApplicationScheduler =
  struct
    structure PS=PolicyScheduler
    fun describe owner (PS.Focus {dynamic,...})=
      let val d=D.description_with_policy_for dynamic
      in {node= #node d,provenance= #provenance d} end
    fun publish owner (PS.Focus {admission,...}) conversion=
      let val fact=D.closed_fact_with_policy_for conversion
            {ordinal=PS.ordinal owner,check_type=PS.policy owner}
          val generated=Q.generated_with_policy (PS.expected owner)
            admission fact
      in PS.Focus {dynamic=D.target_focus_with_policy conversion,
          admission=generated} end
    fun view (owner as PS.Owner {work,graph,...}) focus=
      W.with_step work (fn()=>
        let val d=describe owner focus val _=W.spend_policy work 1
        in G.view graph (#node d) end)
    fun beta (owner as PS.Owner {work,graph,root,sources,contract,...})
        (focus as PS.Focus {dynamic,admission})=
      let val receipt=B.execute_with_policy
            (B.prepare_admitted_with_policy
              {graph=graph,scope=root,sources=sources,work=work,
               ordinal=PS.ordinal owner,admission=admission,
               native_budget=contract,check_type=PS.policy owner,
               scope_opened=PS.observe owner})
          val converted=D.adopt_beta_with_policy dynamic receipt
      in (publish owner focus converted,converted) end
    fun children owner (PS.Focus {dynamic,admission})=
      let val (dl,dr)=D.application_children_with_policy dynamic
          val (ql,qr)=Q.application_children_with_policy
            (PS.expected owner) admission
      in (PS.Focus {dynamic=dl,admission=ql},
          PS.Focus {dynamic=dr,admission=qr}) end

    fun run (owner as PS.Owner {work,graph,...}) original=
      PS.protected work (fn()=>
      let (* This cache belongs to ONE traversal of ONE original occurrence.
             A hit is an immutable constructor result. *)
          val done=ref ([]:(G.node * D.provenance *
            (PS.focus * D.policy_conversion) option) list)
          fun saved node provenance []=NONE
            | saved node provenance ((held,kind,result)::rest)=
                (W.with_step work (fn()=>W.spend_policy work 1);
                 if node=held andalso provenance=kind then SOME result
                 else saved node provenance rest)
          fun merge NONE next=next
            | merge (SOME first) (target,second)=
                (target,D.compose_with_policy
                  {first=first,second=second,ordinal=PS.ordinal owner,
                   check_type=PS.policy owner})
          fun normalize focus=
            let val d=describe owner focus
            in case saved (#node d) (#provenance d) (!done) of
                SOME result=>result
              | NONE=>
                let val result=reduce focus NONE
                    val _=W.with_step work (fn()=>
                      (W.spend_policy work 1;
                       done:=(#node d,#provenance d,result):: !done))
                in result end
            end
          and reduce current accumulated=
            case view owner current of
              G.Application (operator,_)=>
                let val immediate=W.with_step work (fn()=>
                      (W.spend_policy work 1;
                       case G.view graph operator of
                         G.AdmittedBinder _=>true | _=>false))
                in if immediate then
                    let val step=beta owner current
                        val combined=merge accumulated step
                    in reduce (#1 step) (SOME (#2 combined)) end
                  else
                    let val (left,right)=children owner current
                        val lc=normalize left
                        val rc=normalize right
                    in case (lc,rc) of (NONE,NONE)=>
                         Option.map (fn proof=>(current,proof)) accumulated
                       | _=>
                         let val PS.Focus {dynamic,...}=current
                             val plan=D.prepare_application_with_policy
                               {parent=dynamic,
                                left=Option.map #2 lc,
                                right=Option.map #2 rc,
                                ordinal=PS.ordinal owner,
                                check_type=PS.policy owner}
                             val converted=
                               D.execute_application_with_policy plan
                             val target=publish owner current converted
                             val combined=merge accumulated
                               (target,converted)
                         in reduce target (SOME (#2 combined)) end
                    end
                end
            | _=>Option.map (fn proof=>(current,proof)) accumulated
      in Option.map #2 (normalize original) end)
    fun assumption (owner as PS.Owner {work,contract,profiles,...})
        {occurrence,view}=
      PS.protected work (fn()=>
        let val dynamic=D.start_assumption_with_policy work
              {occurrence=occurrence,view=view,native_contract=contract,
               profiles=profiles}
            val admission=Q.initial_assumption_with_policy work
              {occurrence=occurrence,view=view}
        in run owner (PS.Focus {dynamic=dynamic,admission=admission}) end)
    fun goal (owner as PS.Owner {work,contract,profiles,...}) {view}=
      PS.protected work (fn()=>
        let val dynamic=D.start_goal_with_policy work
              {view=view,native_contract=contract,profiles=profiles}
            val admission=Q.initial_goal_with_policy work {view=view}
        in run owner (PS.Focus {dynamic=dynamic,admission=admission}) end)
  end
  val run_recursive_application_beta_assumption_with_policy=
    RecursiveApplicationScheduler.assumption
  val run_recursive_application_beta_goal_with_policy=
    RecursiveApplicationScheduler.goal
  (* Every traversal frame is an actual root/body Scope receipt. Native
     Lambda lifting consumes the canonical equality of that SAME body. *)
  structure RecursiveScopedScheduler =
  struct
    structure PS=PolicyScheduler
    datatype focus=Focus of
      {dynamic:D.policy_focus,admission:Q.policy_focus,frame:Scope.receipt}
    fun expected (PS.Owner {work,graph,sources,...}) (Focus {frame,...})=
      {graph=graph,sources=sources,work=work,
       scope= #scope (Scope.description_with_policy_for work frame)}
    fun describe owner (focus as Focus {dynamic,admission,...})=
      let val e=expected owner focus
          val d=D.description_with_policy_for dynamic
      in {node= #node d,scope= #scope e,provenance= #provenance d,
          dynamic=dynamic,admission=admission} end
    fun publish owner (parent as Focus {admission,frame,...}) conversion=
      let val e=expected owner parent
          val fact=D.closed_generated_equality_with_policy_for conversion
            {ordinal=PS.ordinal owner,check_type=PS.policy owner}
          val generated=Q.generated_scoped_with_policy e admission fact
      in Focus {dynamic=D.target_focus_with_policy conversion,
          admission=generated,frame=frame} end
    fun view (owner as PS.Owner {work,graph,...}) focus=
      W.with_step work (fn()=>
        let val d=describe owner focus val _=W.spend_policy work 1
        in G.view graph (#node d) end)
    fun beta (owner as PS.Owner {work,graph,sources,contract,...}) focus=
      let val d=describe owner focus
          val receipt=B.execute_with_policy
            (B.prepare_admitted_with_policy
              {graph=graph,scope= #scope d,sources=sources,work=work,
               ordinal=PS.ordinal owner,admission= #admission d,
               native_budget=contract,check_type=PS.policy owner,
               scope_opened=PS.observe owner})
          val converted=D.adopt_beta_with_policy (#dynamic d) receipt
      in (publish owner focus converted,converted) end
    fun children owner (focus as Focus {dynamic,admission,frame})=
      let val (dl,dr)=D.application_children_with_policy dynamic
          val (ql,qr)=Q.application_children_with_policy
            (expected owner focus) admission
      in (Focus {dynamic=dl,admission=ql,frame=frame},
          Focus {dynamic=dr,admission=qr,frame=frame}) end

    fun body (owner as PS.Owner {work,...})
        (parent as Focus {dynamic,admission,frame})=
      let val body_frame=Scope.body_with_policy work frame
            (D.child_with_policy dynamic)
      in Focus {dynamic=D.binder_body_with_policy dynamic,
          admission=Q.binder_body_with_policy (expected owner parent)
            admission,
          frame=body_frame} end

    fun run (owner as PS.Owner {work,graph,...}) original=
      PS.protected work (fn()=>
      let (* This cache belongs to ONE traversal of ONE original occurrence.
             A hit is an immutable constructor result. *)
          val done=ref ([]:(G.node * G.scope * D.provenance *
            (focus * D.policy_conversion) option) list)
          fun saved node scope provenance []=NONE
            | saved node scope provenance ((held,frame,kind,result)::rest)=
                (W.with_step work (fn()=>W.spend_policy work 1);
                 if node=held andalso scope=frame andalso provenance=kind
                   then SOME result
                 else saved node scope provenance rest)
          fun merge NONE next=next
            | merge (SOME first) (target,second)=
                (target,D.compose_with_policy
                  {first=first,second=second,ordinal=PS.ordinal owner,
                   check_type=PS.policy owner})
          fun normalize focus=
            let val d=describe owner focus
            in case saved (#node d) (#scope d) (#provenance d) (!done) of
                SOME result=>result
              | NONE=>
                let val result=reduce focus NONE
                    val _=W.with_step work (fn()=>
                      (W.spend_policy work 1;
                       done:=(#node d,#scope d,#provenance d,result):: !done))
                in result end
            end
          and reduce current accumulated=
            case view owner current of
              G.Application (operator,_)=>
                let val immediate=W.with_step work (fn()=>
                      (W.spend_policy work 1;
                       case G.view graph operator of
                         G.AdmittedBinder _=>true | _=>false))
                in if immediate then
                    let val step=beta owner current
                        val combined=merge accumulated step
                    in reduce (#1 step) (SOME (#2 combined)) end
                  else
                    let val (left,right)=children owner current
                        val lc=normalize left
                        val rc=normalize right
                    in case (lc,rc) of (NONE,NONE)=>
                         Option.map (fn proof=>(current,proof)) accumulated
                       | _=>
                         let val Focus {dynamic,...}=current
                             val plan=D.prepare_application_with_policy
                               {parent=dynamic,
                                left=Option.map #2 lc,
                                right=Option.map #2 rc,
                                ordinal=PS.ordinal owner,
                                check_type=PS.policy owner}
                             val converted=
                               D.execute_application_with_policy plan
                             val target=publish owner current converted
                             val combined=merge accumulated
                               (target,converted)
                         in reduce target (SOME (#2 combined)) end
                    end
                end
            | G.AdmittedBinder _=>
                (case normalize (body owner current) of NONE=>
                    Option.map (fn proof=>(current,proof)) accumulated
                  | SOME (_,body_conversion)=>
                      let val Focus {dynamic,admission,...}=current
                          val converted=
                            D.lift_lambda_canonical_admitted_with_policy
                              {parent=dynamic,admission=admission,
                               body=body_conversion,
                               record_ordinal=PS.ordinal owner,
                               lift_ordinal=PS.ordinal owner,
                               check_type=PS.policy owner}
                          val target=publish owner current converted
                          val combined=merge accumulated
                            (target,converted)
                      in reduce target (SOME (#2 combined)) end)
            | _=>Option.map (fn proof=>(current,proof)) accumulated
      in Option.map #2 (normalize original) end)
    fun assumption (owner as PS.Owner {work,contract,profiles,frame,...})
        {occurrence,view}=
      PS.protected work (fn()=>
        let val dynamic=D.start_assumption_with_policy work
              {occurrence=occurrence,view=view,native_contract=contract,
               profiles=profiles}
            val admission=Q.initial_assumption_with_policy work
              {occurrence=occurrence,view=view}
        in run owner
          (Focus {dynamic=dynamic,admission=admission,frame=frame}) end)
    fun goal (owner as PS.Owner {work,contract,profiles,frame,...}) {view}=
      PS.protected work (fn()=>
        let val dynamic=D.start_goal_with_policy work
              {view=view,native_contract=contract,profiles=profiles}
            val admission=Q.initial_goal_with_policy work {view=view}
        in run owner
          (Focus {dynamic=dynamic,admission=admission,frame=frame}) end)
  end
  val run_recursive_scope_beta_assumption_with_policy=
    RecursiveScopedScheduler.assumption
  val run_recursive_scope_beta_goal_with_policy=
    RecursiveScopedScheduler.goal
  (* Complete carrier traversal precedes the first beta probe, matching
     the finite scheduler. One invocation shares one lazy law owner. *)
  structure CarrierScopedScheduler =
  struct
    open RecursiveScopedScheduler
    structure RP=SmtReplayResourcePolicy
    datatype owner=Owner of
      {scheduler:PS.owner,laws:Laws.native_policy_owner}
    (* Structural decline before the one-attempt native producer. This is
       the finite recognizer's four actual fixed declarations, not a name
       spelling test or a whole Source-DAG acceptance cutoff. *)
    val all_id= #Name(Term.dest_thy_constid boolSyntax.universal)
    val exists_id= #Name(Term.dest_thy_constid boolSyntax.existential)
    val num_id= #Tyop(Type.dest_thy_typeid numSyntax.num)
    val fun_id= #Tyop(Type.dest_thy_typeid
      (Term.type_of boolSyntax.negation))
    fun carrier_kind (owner as PS.Owner
        {graph,work,contract,profiles,...}) focus operator=
      W.with_step work (fn()=>
      let val d=describe owner focus
          val q=Q.describe_with_policy_for (expected owner focus)
            (#admission d)
          val frame= #scope d
          val limits= #semantic_limits(SmtReplayNativeContract.for_work
            contract)
          val native_cap=case #category q of Q.Original=> #input_limit limits
            | Q.Generated=> #output_limit limits
            | Q.Auxiliary=> #template_limit limits
          fun spend n=W.spend_policy work n
          fun same_id(a,b)=
            let val _=spend 1
                fun bytes {Thy,Name}=IntInf.fromInt(String.size Thy)+
                  IntInf.fromInt(String.size Name)
                val _=spend(1+bytes(KernelSig.name_of_id a)+
                  bytes(KernelSig.name_of_id b))
            in KernelSig.id_compare(a,b)=EQUAL end
          fun view child=
            let val _=spend 1
                val node=G.closure_child_node graph frame child
            in (node,G.view graph node)end
          fun number ty=
            (spend 1;if Type.is_vartype ty then false else
             let val {Tyop,Args,...}=Type.dest_thy_typeid ty
             in same_id(Tyop,num_id)andalso null Args end)
          fun carrier_type ty=
            if number ty then SOME true else
            (spend 1;if Type.is_vartype ty then NONE else
             let val {Tyop,Args,...}=Type.dest_thy_typeid ty
             in if same_id(Tyop,fun_id)then
                  (case Args of [_,range]=>
                     if number range then SOME false else NONE
                   | _=>raise ERR "carrier_kind"
                       "malformed function type metadata")
                else NONE end)
          fun predicate_domain child=
            let val(node,_)=view child
                val ty=G.type_of graph node
                val _=spend 1
                val _=if Type.is_vartype ty then
                    raise ERR "carrier_kind"
                      "quantifier predicate lacks function type" else ()
                val {Tyop,Args,...}=Type.dest_thy_typeid ty
            in if same_id(Tyop,fun_id)then
                 (case Args of [domain,_]=>domain
                  | _=>raise ERR "carrier_kind"
                    "malformed predicate function type")
               else raise ERR "carrier_kind"
                 "quantifier predicate is not a function" end
          fun applicable_input ()=
            let val _=spend 1
                val data=G.profiled_metric_data graph frame
                  (G.prepare_scoped_profiled_metric graph frame
                    {node= #node d,profiles=profiles})
            in if #raw data<=IntInf.fromInt native_cap andalso
                #inc data<=IntInf.fromInt native_cap andalso
                RP.allows(#source_limit q)(#raw data)andalso
                RP.allows(#source_limit q)(#inc data)then () else
              raise ERR "carrier_kind" "applicable root exceeds original cap"
            end
          fun quantify universal child=
            case carrier_type(predicate_domain child)of NONE=>NONE
              | SOME natural=>
              (case #2(view child)of
                 G.OpaqueRetained=>raise ERR "carrier_kind"
                   "applicable opaque binder requires recorded discovery"
               | G.AdmittedBinder _=>
                   (applicable_input();
                    SOME{natural=natural,universal=universal})
               | _=>NONE)
      in case G.view graph operator of
           G.Constant id=>
             if same_id(id,all_id)then
               quantify true (#2(G.closure_application_children
                 graph frame (#child q)))
             else if same_id(id,exists_id)then
               quantify false (#2(G.closure_application_children
                 graph frame (#child q)))
             else NONE
         | G.OpaqueRetained=>raise ERR "carrier_kind"
             "applicable opaque operator requires recorded discovery"
         | _=>NONE
      end)
    fun begin work {native_contract,profiles,check_type,scope_opened}=
      PS.protected work (fn()=>
        Owner{scheduler=PS.begin work
            {native_contract=native_contract,profiles=profiles,
             check_type=check_type,scope_opened=scope_opened},
          laws=Laws.begin_native_with_policy work
            {native_contract=native_contract,check_type=check_type}})
    fun normalization_ordinal_for (Owner{scheduler,...})=
      PS.ordinal scheduler
    fun carrier (owner as PS.Owner
        {work,graph,sources,contract,profiles,...}) laws focus operator=
      case carrier_kind owner focus operator of NONE=>NONE|SOME flags=>
        let val d=describe owner focus
            val law=Laws.get_native_with_policy_for work laws flags
            val receipt=Carrier.execute_profiled_with_policy
              (Carrier.prepare_closure_profiled_admitted_with_policy
                {graph=graph,scope= #scope d,sources=sources,work=work,
                 ordinal=PS.ordinal owner,admission= #admission d,law=law,
                 native_contract=contract,profiles=profiles,
                 check_type=PS.policy owner,
                 scope_opened=PS.observe owner})
            val converted=D.adopt_profiled_carrier_with_policy
              (#dynamic d) receipt
        in SOME(publish owner focus converted,converted)end
    fun traverse (Owner{scheduler=owner as PS.Owner{work,graph,...},laws})
        original=
      let
          fun phase carrier_mode original=
          let
          (* This cache belongs to ONE traversal of ONE original occurrence.
             A hit is an immutable constructor result. *)
          val done=ref ([]:(G.node * G.scope * D.provenance *
            (focus * D.policy_conversion) option) list)
          fun saved node scope provenance []=NONE
            | saved node scope provenance ((held,frame,kind,result)::rest)=
                (W.with_step work (fn()=>W.spend_policy work 1);
                 if node=held andalso scope=frame andalso provenance=kind
                   then SOME result
                 else saved node scope provenance rest)
          fun merge NONE next=next
            | merge (SOME first) (target,second)=
                (target,D.compose_with_policy
                  {first=first,second=second,ordinal=PS.ordinal owner,
                   check_type=PS.policy owner})
          fun normalize focus=
            let val d=describe owner focus
            in case saved (#node d) (#scope d) (#provenance d) (!done) of
                SOME result=>result
              | NONE=>
                let val result=reduce focus NONE
                    val _=W.with_step work (fn()=>
                      (W.spend_policy work 1;
                       done:=(#node d,#scope d,#provenance d,result):: !done))
                in result end
            end
          and reduce current accumulated=
            case view owner current of
              G.Application (operator,_)=>
                let val step=if carrier_mode then
                      carrier owner laws current operator
                    else
                      let val immediate=W.with_step work (fn()=>
                            (W.spend_policy work 1;
                             case G.view graph operator of
                               G.AdmittedBinder _=>true|_=>false))
                      in if immediate then SOME(beta owner current)
                         else NONE end
                in case step of SOME actual=>
                    let val combined=merge accumulated actual
                    in reduce (#1 actual) (SOME (#2 combined)) end
                  | NONE=>
                    let val (left,right)=children owner current
                        val lc=normalize left
                        val rc=normalize right
                    in case (lc,rc) of (NONE,NONE)=>
                         Option.map (fn proof=>(current,proof)) accumulated
                       | _=>
                         let val Focus {dynamic,...}=current
                             val plan=D.prepare_application_with_policy
                               {parent=dynamic,
                                left=Option.map #2 lc,
                                right=Option.map #2 rc,
                                ordinal=PS.ordinal owner,
                                check_type=PS.policy owner}
                             val converted=
                               D.execute_application_with_policy plan
                             val target=publish owner current converted
                             val combined=merge accumulated
                               (target,converted)
                         in reduce target (SOME (#2 combined)) end
                    end
                end
            | G.AdmittedBinder _=>
                (case normalize (body owner current) of NONE=>
                    Option.map (fn proof=>(current,proof)) accumulated
                  | SOME (_,body_conversion)=>
                      let val Focus {dynamic,admission,...}=current
                          val converted=
                            D.lift_lambda_canonical_admitted_with_policy
                              {parent=dynamic,admission=admission,
                               body=body_conversion,
                               record_ordinal=PS.ordinal owner,
                               lift_ordinal=PS.ordinal owner,
                               check_type=PS.policy owner}
                          val target=publish owner current converted
                          val combined=merge accumulated
                            (target,converted)
                      in reduce target (SOME (#2 combined)) end)
            | _=>Option.map (fn proof=>(current,proof)) accumulated
          in normalize original end
          val carried=phase true original
          val middle=case carried of NONE=>original|SOME(target,_)=>target
          (* This fresh cache cannot confuse carrier and beta outcomes. *)
          val reduced=phase false middle
      in case(carried,reduced)of
           (NONE,result)=>result|(result,NONE)=>result
         | (SOME(_,first),SOME(target,second))=>
             SOME(target,D.compose_with_policy
               {first=first,second=second,ordinal=PS.ordinal owner,
                check_type=PS.policy owner})
      end
    fun run (held as Owner{scheduler=PS.Owner{work,...},...}) original=
      PS.protected work (fn()=>Option.map #2 (traverse held original))
    fun assumption (held as Owner{scheduler=PS.Owner
        {work,contract,profiles,frame,...},...}) {occurrence,view}=
      PS.protected work (fn()=>
      let val dynamic=D.start_assumption_with_policy work
            {occurrence=occurrence,view=view,native_contract=contract,
             profiles=profiles}
          val admission=Q.initial_assumption_with_policy work
            {occurrence=occurrence,view=view}
      in run held (Focus{dynamic=dynamic,admission=admission,frame=frame})end)
    fun goal (held as Owner{scheduler=PS.Owner
        {work,contract,profiles,frame,...},...}) {view}=
      PS.protected work (fn()=>
      let val dynamic=D.start_goal_with_policy work
            {view=view,native_contract=contract,profiles=profiles}
          val admission=Q.initial_goal_with_policy work{view=view}
      in run held (Focus{dynamic=dynamic,admission=admission,frame=frame})end)
    fun source_for (Owner{scheduler,...}) result=
      PS.source_for scheduler result
    fun denial_for (Owner{scheduler,...}) result view=
      PS.denial_for scheduler result view
  end
  type policy_carrier_owner=CarrierScopedScheduler.owner
  val begin_carrier_with_policy=CarrierScopedScheduler.begin
  val carrier_normalization_ordinal_with_policy_for=
    CarrierScopedScheduler.normalization_ordinal_for
  val run_carrier_assumption_with_policy=CarrierScopedScheduler.assumption
  val run_carrier_goal_with_policy=CarrierScopedScheduler.goal
  val carrier_source_conversion_with_policy_for=
    CarrierScopedScheduler.source_for
  val carrier_denial_conversion_with_policy_for=
    CarrierScopedScheduler.denial_for
  (* Only a completed selected-law traversal mints this target. The actual
     root pair remains held even when no syntax changed. *)
  structure AuxiliaryCarrierScheduler =
  struct
    structure CS=CarrierScopedScheduler
    structure PS=PolicyScheduler
    structure RS=RecursiveScopedScheduler
    datatype target=Target of
      {target:RS.focus,conversion:D.policy_conversion}
    fun run (holder as CS.Owner{scheduler=base as PS.Owner
        {work,contract,profiles,frame,...},...}) {law}=
      PS.protected work (fn()=>
      let val dynamic=D.start_auxiliary_native_with_policy work
            {law=law,native_contract=contract,profiles=profiles}
          val admission=Q.initial_auxiliary_with_policy work {law=law}
          val original=RS.Focus
            {dynamic=dynamic,admission=admission,frame=frame}
          val(target,conversion)=case CS.traverse holder original of
              SOME actual=>actual
            | NONE=>(original,D.identity_auxiliary_with_policy_for dynamic
                {ordinal=PS.ordinal base,check_type=PS.policy base})
      in Target{target=target,conversion=conversion}end)
    fun for_work (Target{target=RS.Focus{dynamic,admission,frame},
        conversion})=
      {dynamic=dynamic,admission=admission,frame=frame,
       conversion=conversion}
  end
  type policy_carrier_aux_target=AuxiliaryCarrierScheduler.target
  val run_carrier_aux_target_with_policy=AuxiliaryCarrierScheduler.run
  val carrier_aux_target_with_policy_for=AuxiliaryCarrierScheduler.for_work
  fun native_contract_carrier_with_policy_for
      (CarrierScopedScheduler.Owner
        {scheduler=PolicyScheduler.Owner{contract,...},...})=contract
  val _=SmtReplayProof.closed_fact_cut_with_policy_for
  val _=SmtReplayOwnedTransport.adopt_core_with_policy_for
  structure PolicySourceCarrierTraversal=
  struct
    structure PS=PolicyScheduler
    structure RS=RecursiveScopedScheduler
    structure CS=CarrierScopedScheduler
    type outcome={target:RS.focus,recipe:C.graph_conversion,
      converted:D.policy_conversion option}
    fun action(PS.Owner{work,...})operation=
      W.with_step work(fn()=>operation(fn()=>W.spend_policy work 1))
    fun identity(owner as PS.Owner{graph,...})focus=
      let val data=RS.describe owner focus
      in action owner(fn observe=>C.graph_identity graph(#scope data)
        {observe=observe}(#node data))end
    (* A local native producer has already admitted its actual operation.
       Reuse ONE scoped fact for both Q publication and its typed cut. *)
    fun local_result(owner as PS.Owner{work,graph,limits,...})
        source converted=
      let val data=RS.describe owner source
          val RS.Focus{frame,...}=source
          val expected_request=RS.expected owner source
          val generated=D.closed_generated_equality_with_policy_for
            converted{ordinal=PS.ordinal owner,check_type=PS.policy owner}
          val same=P.scoped_generated_equality_for graph(#scope data)
            (#template_limit limits)generated
          val cut=P.closed_fact_cut_with_policy_for work
            {frame=frame,fact= #fact same}
          val recipe=action owner(fn observe=>
            C.graph_closed_fact_cut_with_policy work{cut=cut,observe=observe})
          val admission=Q.generated_scoped_with_policy expected_request
            (#admission data)generated
          val target=RS.Focus{dynamic=D.target_focus_with_policy converted,
            admission=admission,frame=frame}
      in {target=target,recipe=recipe,converted=SOME converted}:outcome end
    (* Compact Core, not a D whole-parent MK_COMB reservation, publishes a
       semantic parent focus when traversal needs to inspect it again. *)
    fun realize(owner as PS.Owner{work,contract,profiles,...})
        (source as RS.Focus{dynamic,admission,frame})recipe=
      let val result=Core.execute_with_policy work
            (Core.prepare_in_scope_with_policy work
              {frame=frame,conversion=recipe,ordinal=PS.ordinal owner,
               native_contract=contract,profiles=profiles,
               check_type=PS.policy owner})
          val wrapper=action owner(fn observe=>
            (observe();P.policy_source_realization_generated_equality_for
              work(Core.realization_with_policy_for result)
              {profiles=profiles}))
          val generated=Q.generated_scoped_with_policy
            (RS.expected owner source)admission wrapper
          val converted=D.adopt_core_with_policy_for dynamic result
          val target=RS.Focus{dynamic=D.target_focus_with_policy converted,
            admission=generated,frame=frame}
          val closed=action owner(fn observe=>
            C.graph_realized_leaf_with_policy work
              {realization=Core.realization_with_policy_for result,
               observe=observe})
      in ({target=target,recipe=closed,converted=SOME converted}:outcome,
          converted)end
    fun join(owner as PS.Owner{work,...})(first:outcome)(second:outcome)=
      {target= #target second,
       recipe=action owner(fn observe=>
         C.graph_cut_sequence_with_policy work
           {first= #recipe first,second= #recipe second,observe=observe}),
       converted=NONE}:outcome
    fun carrier(owner as PS.Owner
        {work,graph,sources,contract,profiles,...})laws focus operator=
      case CS.carrier_kind owner focus operator of NONE=>NONE|SOME flags=>
        let val data=RS.describe owner focus
            val law=Laws.get_native_with_policy_for work laws flags
            val receipt=Carrier.execute_profiled_with_policy
              (Carrier.prepare_closure_profiled_admitted_with_policy
                {graph=graph,scope= #scope data,sources=sources,work=work,
                 ordinal=PS.ordinal owner,admission= #admission data,law=law,
                 native_contract=contract,profiles=profiles,
                 check_type=PS.policy owner,
                 scope_opened=PS.observe owner})
            val converted=D.adopt_profiled_carrier_with_policy
              (#dynamic data)receipt
        in SOME(local_result owner focus converted)end
    fun beta(owner as PS.Owner
        {work,graph,sources,contract,...})focus=
      let val data=RS.describe owner focus
          val receipt=B.execute_with_policy(B.prepare_admitted_with_policy
            {graph=graph,scope= #scope data,sources=sources,work=work,
             ordinal=PS.ordinal owner,admission= #admission data,
             native_budget=contract,check_type=PS.policy owner,
             scope_opened=PS.observe owner})
          val converted=D.adopt_beta_with_policy(#dynamic data)receipt
      in local_result owner focus converted end
    fun traverse(CS.Owner{scheduler=owner as PS.Owner{graph,...},laws})
        original=
      let
          fun phase carrier_mode initial=
            let
              val memo=ref([]:(G.node*G.scope*D.provenance*
                outcome option)list)
              fun saved _ _ _ []=NONE
                | saved node scope provenance((n,s,p,result)::rest)=
                    (action owner(fn observe=>observe());
                     if node=n andalso scope=s andalso provenance=p then
                       SOME result else saved node scope provenance rest)
              fun merge NONE next=next
                | merge(SOME previous)next=join owner previous next
              fun normalize focus=
                let val data=RS.describe owner focus
                in case saved(#node data)(#scope data)(#provenance data)
                    (!memo)of SOME result=>result
                  | NONE=>
                    let val result=reduce focus NONE
                        val _=action owner(fn observe=>
                          (observe();memo:=(#node data,#scope data,
                            #provenance data,result):: !memo))
                    in result end
                end
              and reduce current accumulated=
                case RS.view owner current of
                  G.Application(operator,_)=>
                    let val step=if carrier_mode then
                          carrier owner laws current operator else
                          let val immediate=action owner
                                (fn observe=>(observe();
                                  case G.view graph operator of
                                    G.AdmittedBinder _=>true|_=>false))
                          in if immediate then SOME(beta owner current)
                             else NONE end
                    in case step of SOME actual=>
                        reduce(#target actual)(SOME(merge accumulated actual))
                      | NONE=>
                        let val(left,right)=RS.children owner current
                            val lc=normalize left val rc=normalize right
                        in case(lc,rc)of(NONE,NONE)=>accumulated | _=>
                          let val data=RS.describe owner current
                              val l=case lc of NONE=>identity owner left
                                | SOME result=> #recipe result
                              val r=case rc of NONE=>identity owner right
                                | SOME result=> #recipe result
                              val recipe=action owner(fn observe=>
                                C.graph_application graph(#scope data)
                                  {source= #node data,left=l,right=r,
                                   observe=observe})
                              val(actual,_)=realize owner current recipe
                          in reduce(#target actual)
                               (SOME(merge accumulated actual))end
                        end
                    end
                | G.AdmittedBinder _=>
                    let val body=RS.body owner current
                    in case normalize body of NONE=>accumulated
                      | SOME result=>
                        let val body_conversion=case #converted result of
                                SOME actual=>actual
                              | NONE=> #2(realize owner body(#recipe result))
                            val RS.Focus{dynamic,admission,...}=current
                            val converted=
                              D.lift_lambda_canonical_admitted_with_policy
                                {parent=dynamic,admission=admission,
                                 body=body_conversion,
                                 record_ordinal=PS.ordinal owner,
                                 lift_ordinal=PS.ordinal owner,
                                 check_type=PS.policy owner}
                            val actual=local_result owner current converted
                        in reduce(#target actual)
                             (SOME(merge accumulated actual))end
                    end
                | _=>accumulated
            in normalize initial end
          val carried=phase true original
          val middle=case carried of NONE=>original
            | SOME result=> #target result
          (* A fresh cache preserves carrier-complete then whole-beta order. *)
          val reduced=phase false middle
      in case(carried,reduced)of(NONE,answer)=>answer
          | (answer,NONE)=>answer
          | (SOME first,SOME second)=>SOME(join owner first second)
      end
  end

  (* The raw Source prefix remains the SAME genuine saved discovery. The
     suffix below starts at its actual view, not at a caller raw node. *)
  structure PolicyMetadataSourceTarget=
  struct
    structure MT=PolicySourceCarrierTraversal
    structure CS=CarrierScopedScheduler
    structure PS=PolicyScheduler
    structure RS=RecursiveScopedScheduler
    datatype target=Target of
      {original:RS.focus,partial:G.policy_partial_discovery,
       alpha:G.carrier_alpha option,result:MT.outcome option}
    fun ports(RS.Focus{dynamic,...})=D.root_sources_with_policy_for dynamic
    fun run holder goal occurrence partial=
      let val CS.Owner{scheduler=PS.Owner
            {work,graph,root,contract,profiles,frame,...},...}=holder
      in PS.protected work(fn()=>
        let val header=G.partial_source_header_with_policy graph root partial
            val alpha=G.carrier_alpha_from_partial_with_policy
              graph root partial
            val dynamic=if goal then D.start_goal_with_policy work
                {view= #view header,native_contract=contract,
                 profiles=profiles}
              else D.start_assumption_with_policy work
                {occurrence=occurrence,view= #view header,
                 native_contract=contract,profiles=profiles}
            val admission=if goal then
                Q.initial_goal_with_policy work{view= #view header}
              else Q.initial_assumption_with_policy work
                {occurrence=occurrence,view= #view header}
            val original=RS.Focus
              {dynamic=dynamic,admission=admission,frame=frame}
        in Target{original=original,partial=partial,alpha=alpha,
            result=MT.traverse holder original}end)
      end
    fun assumption holder{occurrence,partial}=
      run holder false occurrence partial
    fun goal holder{partial}=run holder true (~1) partial
    fun for_work(Target{original,partial,alpha,result})=
      let val ports=ports original
          val RS.Focus{dynamic,admission,frame}=case result of
              NONE=>original
            | SOME actual=> #target actual
      in {dynamic=dynamic,admission=admission,frame=frame,
          original= #original ports,view= #view ports,
          partial=partial,alpha=alpha,
          suffix=Option.map #recipe result,
          conversion=case result of NONE=>NONE
            | SOME value=> #converted value}end
  end
  type policy_metadata_source_target=PolicyMetadataSourceTarget.target
  val run_carrier_assumption_metadata_with_policy=
    PolicyMetadataSourceTarget.assumption
  val run_carrier_goal_metadata_with_policy=PolicyMetadataSourceTarget.goal
  val carrier_metadata_source_target_with_policy_for=
    PolicyMetadataSourceTarget.for_work

  val _=SmtReplayProof.prepare_alpha_leaf_with_policy
  val _=SmtReplayProof.execute_alpha_leaf_with_policy
  val _=SmtReplayProof.policy_source_realization_closed_fact_for
  structure PolicyCompleteSourceTarget=
  struct
    structure PS=PolicyScheduler
    structure CS=CarrierScopedScheduler
    structure ST=PolicyMetadataSourceTarget
    type part={source:G.node,target:G.node,bridge:Thm.thm,
      recipe:C.graph_conversion option}
    datatype target=Complete of
      {metadata:ST.target,source:G.node,target:G.node,
       recipe:C.graph_conversion option}
    fun complete holder(metadata as ST.Target{original,alpha,result,...})=
      let val CS.Owner{scheduler=base as PS.Owner
            {work,graph,root,contract,profiles,frame,...},...}=holder
      in PS.protected work(fn()=>
      let
        val memo=ref([]:part list)
        fun action operation=W.with_step work(fn()=>
          operation(fn()=>W.spend_policy work 1))
        fun tick()=action(fn observe=>observe())
        (* Close only this actual immediate application on compact names.
           Child proofs enter as genuine cut leaves, not re-INSTed
           expanded theorems. *)
        fun close_application recipe=
          let val result=Core.execute_with_policy work
                (Core.prepare_in_scope_with_policy work
                  {frame=frame,conversion=recipe,ordinal=PS.ordinal base,
                   native_contract=contract,profiles=profiles,
                   check_type=PS.policy base})
              val fact=P.policy_source_realization_closed_fact_for work
                (Core.realization_with_policy_for result)
              val cut=P.closed_fact_cut_with_policy_for work
                {frame=frame,fact=fact}
          in action(fn observe=>C.graph_closed_fact_cut_with_policy work
               {cut=cut,observe=observe})end
        fun lookup (_:{original:G.node,source:G.source,
              annotation:G.closure_child,visits:int}) []=(tick();NONE)
          | lookup data((saved:part)::rest)=
              (tick();if #source saved= #original data andalso
                  #target saved= #node(#source data)andalso
                  Portable.pointer_eq(#bridge saved,#bridge(#source data))
                then SOME(#recipe saved)else lookup data rest)
        fun build saved=
          let val _=tick()
              val data=G.carrier_alpha_data graph root saved
          in case lookup data(!memo)of SOME cached=>cached
            | NONE=>
              let
                val source= #original data
                val target= #node(#source data)
                val converted=if source=target then NONE else
                  case G.view graph source of
                    G.Application _=>
                      let
                        val(left,right)=
                          G.carrier_alpha_application_children_with_policy
                            graph root saved
                        val l=build left val r=build right
                        fun child _(SOME recipe)=recipe
                          | child actual NONE=action(fn observe=>
                              C.graph_identity graph root{observe=observe}
                                (#original
                                  (G.carrier_alpha_data graph root actual)))
                        val a=child left l val b=child right r
                        val recipe=action(fn observe=>
                          C.graph_application graph root
                            {source=source,left=a,right=b,observe=observe})
                      in SOME(close_application recipe)end
                  | G.OpaqueRetained=>
                      let
                        val _=case G.view graph target of
                            G.AdmittedBinder _=>()
                          | _=>raise ERR "source_alpha_prefix"
                              "changed opaque leaf is not opened binder"
                        (* This captures existing rich graph DATA and
                           retained authentic profiles. It performs no
                           raw opening or new profile acquisition. *)
                        val capture=action(fn observe=>
                          (observe();G.prepare_scoped_profiled_metric
                            graph root{node=target,profiles=profiles}))
                        val plan=P.prepare_alpha_leaf_with_policy work
                          {frame=frame,alpha=saved,capture=capture,
                           native_contract=contract,
                           check_type=PS.policy base}
                        val fact=P.execute_alpha_leaf_with_policy work plan
                        val cut=P.closed_fact_cut_with_policy_for work
                          {frame=frame,fact=fact}
                      in SOME(action(fn observe=>
                        C.graph_closed_fact_cut_with_policy work
                          {cut=cut,observe=observe}))end
                  | _=>raise ERR "source_alpha_prefix"
                      "changed leaf lacks supported saved Alpha producer"
                val _=tick()
                val _=memo:={source=source,target=target,
                  bridge= #bridge(#source data),recipe=converted}:: !memo
              in converted end
          end
        val ports=ST.ports original
        val source= #node(#original ports)
        val view=case #view ports of NONE=>source
          | SOME value=> #node value
        val prefix=case alpha of NONE=>
              if source=view then NONE else
                raise ERR "source_alpha_prefix" "missing saved Alpha"
          | SOME saved=>build saved
        val recipe=case(prefix,Option.map #recipe result)of
            (SOME first,SOME second)=>SOME(action(fn observe=>
              C.graph_cut_sequence_with_policy work
                {first=first,second=second,observe=observe}))
          | (SOME actual,NONE)=>SOME actual
          | (NONE,suffix)=>suffix
        val target=case recipe of NONE=>source
          | SOME actual=>C.graph_result actual
      in Complete{metadata=metadata,source=source,target=target,
          recipe=recipe}end)
      end
    fun for_work(Complete{metadata,source,target,recipe})=
      let val actual=ST.for_work metadata
      in {dynamic= #dynamic actual,admission= #admission actual,
        frame= #frame actual,original= #original actual,view= #view actual,
        source=source,target=target,recipe=recipe}end
  end
  type policy_complete_source_target=PolicyCompleteSourceTarget.target
  val complete_carrier_metadata_source_target_with_policy=
    PolicyCompleteSourceTarget.complete
  val carrier_complete_source_target_with_policy_for=
    PolicyCompleteSourceTarget.for_work

end
