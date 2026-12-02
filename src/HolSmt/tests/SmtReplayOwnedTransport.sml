structure SmtReplayOwnedTransport :> SmtReplayOwnedTransport =
struct
  structure G = SmtReplayGraph
  structure P = SmtReplayProof
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure B = SmtReplayRecordedBeta
  structure C = SmtLib_GraphCarrierRoot
  structure L = SmtReplayOwnedLambda
  structure A = SmtReplayOwnedAlpha
  structure Q = SmtReplayFocusAdmission
  val _ = SmtReplayFocusAdmission.describe_for
  val _ = SmtReplayOwnedLambda.prepare_admitted
  val _ = SmtReplayOwnedLambda.prepare
  val _ = SmtReplayOwnedAlpha.same_inside
  val _ = SmtReplaySource.goal_source
  val ERR = Feedback.mk_HOL_ERR "SmtReplayOwnedTransport"
  datatype provenance = OriginalOccurrence | OriginalDescendant
                      | GeneratedResult | GeneratedDescendant
                      | OriginalPositiveGoal | PositiveGoalDescendant
                      | UnopenedPositiveGoal | UnopenedGoalDescendant
                      | UnopenedOriginalOccurrence
                      | UnopenedOriginalDescendant
                      | ClosedAuxiliaryRoot | ClosedAuxiliaryDescendant
  type owner =
    {graph : G.graph,root : G.scope,sources : S.sources,
     work : W.portfolio,limits : W.limits}
  datatype focus = Focus of
    {owner : owner,traversal : G.scope,child : G.closure_child,node : G.node,
     original : G.source,opened : G.source,root_ordinal : int,
     provenance : provenance,goal_unopened : bool}
  datatype conversion = Conversion of
    {initial : focus,target : focus,theorem : Thm.thm}
  type footprint =
    {raw : IntInf.int,inc : IntInf.int,ann : IntInf.int,ty : IntInf.int}
  datatype application_plan = ApplicationPlan of
    {parent : focus,old_left : focus,old_right : focus,
     new_left : focus,new_right : focus,left : conversion option,
     right : conversion option,policy : Type.hol_type -> unit,
     types : Type.hol_type list,result_types : Type.hol_type list,
     ordinal : int}

  fun owner_of (Focus {owner,...}) = owner
  fun work_of f = #work (owner_of f)
  fun protected work operation =
    operation () handle primary => (W.close work;raise primary)
  fun spend focus amount = W.spend (work_of focus) amount
  fun description_for (Focus {traversal,node,provenance,root_ordinal,...}) =
    {node = node,scope = traversal,provenance = provenance,
     occurrence = if root_ordinal >= 0 then SOME root_ordinal else NONE}
  fun node (Focus {node,...}) = node
  fun scope (Focus {traversal,...}) = traversal
  fun child (Focus {child,...}) = child
  fun provenance (Focus {provenance,...}) = provenance
  fun original_occurrence (f as Focus {root_ordinal,...}) =
    protected (work_of f) (fn () =>
      if root_ordinal >= 0 then root_ordinal else
        raise ERR "original_occurrence" "positive Goal is not a Source slot")
  fun root_sources (f as Focus
      {original,opened,goal_unopened,provenance,...}) =
    protected (work_of f) (fn () =>
      if goal_unopened then raise ERR "root_sources"
          (case provenance of
              UnopenedOriginalOccurrence =>
                "unopened assumption Source has no opened view"
            | UnopenedOriginalDescendant =>
                "unopened assumption Source has no opened view"
            | _ => "unopened positive Source has no opened view")
       else {original = original,opened = opened})

  (* Every derived focus normalizes its own handle to the actual traversal
     frame. It does not infer body frames from node_scope of constants or
     adopt a first source_anchor. *)
  fun at (Focus {owner,original,opened,root_ordinal,goal_unopened,...})
      traversal current provenance =
    Focus {owner = owner,traversal = traversal,
           child = G.closure_root (#graph owner) traversal current,
           node = current,original = original,opened = opened,
           root_ordinal = root_ordinal,provenance = provenance,
           goal_unopened = goal_unopened}
  fun descend parent traversal incoming_caller incoming provenance =
    at parent traversal (G.closure_child_node (#graph (owner_of parent))
      incoming_caller incoming) provenance
  fun at_node parent current = at parent (scope parent) current GeneratedResult
  fun descendant parent = case provenance parent of
      OriginalOccurrence => OriginalDescendant
    | OriginalDescendant => OriginalDescendant
    | OriginalPositiveGoal => PositiveGoalDescendant
    | PositiveGoalDescendant => PositiveGoalDescendant
    | UnopenedPositiveGoal => UnopenedGoalDescendant
    | UnopenedGoalDescendant => UnopenedGoalDescendant
    | UnopenedOriginalOccurrence => UnopenedOriginalDescendant
    | UnopenedOriginalDescendant => UnopenedOriginalDescendant
    | ClosedAuxiliaryRoot => ClosedAuxiliaryDescendant
    | ClosedAuxiliaryDescendant => ClosedAuxiliaryDescendant
    | _ => GeneratedDescendant

  fun start work {occurrence,view} = W.with_step work (fn () =>
    let val sources = W.original_sources work
        val graph = S.owning_graph sources val root = S.owning_scope sources
        val limits = W.semantic_limits work
        val _ = if occurrence >= 0 then () else
          raise ERR "start" "negative original occurrence"
        fun select [] _ = raise ERR "start" "absent original occurrence"
          | select (item::rest) n =
              (W.spend work 1;if n = 0 then item else select rest (n-1))
        val original = select (S.reconciliation_sources sources) occurrence
        val current = #node view
        val _ = List.app (fn metric =>
          (W.spend work 1;
           case G.unfolded_nodes graph metric (#input_limit limits) current of
               SOME count => if count <= #input_limit limits then () else
                 raise ERR "start" "initial canonical Source exceeds input cap"
             | NONE => raise ERR "start"
                 "initial Source needs rich admission"))
          [G.RawNodes,G.BinderInclusiveNodes]
    in Focus
         {owner = {graph = graph,root = root,sources = sources,work = work,
                   limits = limits},
          traversal = root,child = G.closure_root graph root current,
          node = current,original = original,opened = view,
          root_ordinal = occurrence,provenance = OriginalOccurrence,
          goal_unopened = false}
    end)
  (* The shared start worker for the two original Source roots. A caller
     supplies [limits] (the limits read before the owner Source), the
     one-unit [spend] and the focus constructor [make]; [select] picks the
     original Source (see [goal_original] and [assumption_original]). *)
  fun start_worker {limits,spend,make} work view select
      (unopened,opened_provenance) =
    W.with_step work (fn () =>
    let val env = limits ()
        val sources = W.original_sources work
        val graph = S.owning_graph sources val root = S.owning_scope sources
        val original = select sources
        val opened = case view of NONE => original | SOME saved => saved
        val current = #node opened
        val root_child = G.closure_root graph root current
        val _ = spend ()
    in make env
         {graph = graph,root = root,sources = sources,original = original,
          opened = opened,current = current,child = root_child,
          provenance = (case view of NONE => unopened
            | SOME _ => opened_provenance),
          goal_unopened = (case view of NONE => true | SOME _ => false)}
    end)
  (* The positive Goal Source. *)
  fun goal_original sources = S.goal_source sources
  (* Select the retained original assumption [occurrence] (>= 1), paying
     one unit through [spend] per inspected slot. Opaque S retains this
     immutable occurrence portfolio. *)
  fun assumption_original spend (occurrence : IntInf.int) sources =
    let val _ = if occurrence >= 1 then () else
          raise ERR "start_assumption" "not an original assumption index"
        fun select [] _ = raise ERR "start_assumption"
              "absent original assumption"
          | select (source::rest) (i : IntInf.int) =
              (spend ();if i = 0 then source else select rest (i-1))
    in select (S.reconciliation_sources sources) occurrence end
  (* The same Source-root start for the ordinary (int) limits. *)
  fun start_source work view select ordinal provenances =
    start_worker
      {limits = fn () => W.semantic_limits work,
       spend = fn () => W.spend work 1,
       make = fn limits => fn {graph,root,sources,original,opened,current,
                               child,provenance,goal_unopened} =>
         Focus
          {owner = {graph = graph,root = root,sources = sources,work = work,
                    limits = limits},
           traversal = root,child = child,node = current,
           original = original,opened = opened,root_ordinal = ordinal,
           provenance = provenance,goal_unopened = goal_unopened}}
      work view select provenances
  fun start_goal work {view} =
    start_source work view goal_original ~1
      (UnopenedPositiveGoal,OriginalPositiveGoal)
  (* The supplied ordinal must name a retained assumption (>=1).
     The option selects genuine opened syntax or explicitly unopened DATA,
     never a caller category/cap override. SAME Work owns the action. *)
  fun start_assumption work {occurrence,view} =
    start_source work view (assumption_original (fn () => W.spend work 1)
      (IntInf.fromInt occurrence)) occurrence
      (UnopenedOriginalOccurrence,OriginalOccurrence)

  (* A checked selected stock-law receipt is not an ordinary Source slot.
     Its whole import/opened and P evidence were admitted by the SAME W. *)
  fun start_auxiliary work {law} = W.with_step work (fn () =>
    let val sources = W.original_sources work
        val graph = S.owning_graph sources val root = S.owning_scope sources
        val limits = W.semantic_limits work
        val data = SmtLib_GraphSelectedAuxiliary.describe_for law
        val opened = #opened data
        val current = #node opened
        val _ = W.spend work 1
    in Focus
         {owner = {graph = graph,root = root,sources = sources,work = work,
                   limits = limits},
          traversal = root,child = G.closure_root graph root current,
          node = current,original = #imported data,opened = opened,
          root_ordinal = ~2,provenance = ClosedAuxiliaryRoot,
          goal_unopened = false}
    end)

  fun application_children (parent as Focus {traversal,child,...}) =
    protected (work_of parent) (fn () =>
    let val (f,x) = G.closure_application_children
          (#graph (owner_of parent)) traversal child
    in (descend parent traversal traversal f (descendant parent),
        descend parent traversal traversal x (descendant parent)) end)
  fun binder_body (parent as Focus {traversal,child,...}) =
    protected (work_of parent) (fn () =>
    let val graph = #graph (owner_of parent)
        val closure = G.closure_child_binder graph traversal child
        val data = G.binder_closure_data graph traversal closure
        val body = G.binder_closure_body graph traversal closure
    in descend parent (#body_frame data) traversal body (descendant parent)
    end)

  fun checked (initial,target,theorem) =
    Conversion {initial = initial,target = target,theorem = theorem}
  fun endpoints (Conversion {initial,target,theorem}) =
    {source = node initial,target = node target,theorem = theorem}
  fun theorem_of (Conversion {theorem,...}) = theorem
  fun conversion_description_for (Conversion {initial,target,...}) =
    {source = node initial,target = node target,scope = scope initial}

  fun target_focus (Conversion {target,...}) = target
  fun initial_focus (Conversion {initial,...}) = initial

  fun adopt_beta focus receipt = W.with_step (work_of focus) (fn () =>
    let val {source,target,theorem} = B.endpoints receipt
        val _ = if source = node focus then () else
          raise ERR "adopt_beta" "different owned source focus"
    in checked (focus,at_node focus target,theorem) end)
  fun adopt_carrier focus receipt = W.with_step (work_of focus) (fn () =>
    let val {source,target,theorem} = C.endpoints receipt
        val _ = if source = node focus then () else
          raise ERR "adopt_carrier" "different owned source focus"
    in checked (focus,at_node focus target,theorem) end)

  fun adopt_compact focus receipt = W.with_step (work_of focus) (fn () =>
    let val data =
          SmtReplayOwnedLargeProofCore.conversion_description_for receipt
        val _ = if #scope data = scope focus andalso
            #source data = node focus then () else
          raise ERR "adopt_compact" "different result source/frame"
        val theorem = SmtReplayOwnedLargeProofCore.theorem_for
          (work_of focus) receipt
    in checked (focus,at_node focus (#target data),theorem) end)

  fun adopt_realized_lambda focus receipt =
    W.with_step (work_of focus) (fn () =>
    let val work = work_of focus
        val data = SmtReplayOwnedRealizedLambda.conversion_description_for
          work receipt
        val _ = if #scope data = scope focus andalso
            #source data = node focus then () else
          raise ERR "adopt_realized_lambda" "different source/frame"
        val theorem = SmtReplayOwnedRealizedLambda.theorem_for work receipt
    in checked (focus,at_node focus (#target data),theorem) end)

  (* The largest of the three semantic scalar limits. *)
  fun max_limit ({input_limit,output_limit,template_limit} : W.limits) =
    Int.max (input_limit,Int.max (output_limit,template_limit))
  (* The footprint walk shared by both inventories. A caller supplies the
     owner-specific operations: [graph], the paid [spend], the traversal
     [scope], [begin_root] (the per-root cache check or capture), the Work
     [ceiling] of the footprint arithmetic, the opaque-profile lookup and data
     ([profile_for], [profile_data], read for a requester ['r]) and how the
     requester descends under a binder ([body_requester]); [requester0] is
     the requester a root starts with, from its traversal scope. It returns
     the footprints and the quoted types. *)
  fun inventory_worker {graph,ceiling,spend,scope,begin_root,
                        profile_for,profile_data,body_requester,
                        requester0} roots =
    let fun plus a b = IntInf.min (ceiling+1,a+b)
        val types = ref ([] : Type.hol_type list)
        val memo = ref ([] : (G.node * footprint) list)
        fun weight ty =
          let fun walk [] n = n
                | walk (pending::more) n =
                  (spend 1;case pending of [] => walk more n
                   | current::rest =>
                     let val next = plus n 1
                         val _ = if next <= ceiling then () else
                           raise ERR "inventory" "type footprint exceeds Work"
                     in if Type.is_vartype current
                        then walk (rest::more) next
                        else walk ((#2 (Type.dest_type current))::rest::more)
                          next end)
          in walk [[ty]] 0 end
        fun annotation current =
          let val ty = G.type_of graph current
              val count = weight ty val _ = spend 1
              val _ = types := ty :: !types
          in count end
        fun lookup current [] = NONE
          | lookup current ((old,value)::rest) =
              (spend 1;if current = old then SOME value
               else lookup current rest)
        fun visit caller requester child =
          let val _ = spend 1
              val current = G.closure_child_node graph caller child
          in case lookup current (!memo) of SOME value => value
           | NONE =>
            let val kind = G.view graph current
                val profile = case kind of G.OpaqueRetained =>
                    profile_for requester current
                  | _ => NONE
                val ty = case profile of SOME held =>
                    #ty (profile_data requester held)
                  | NONE => annotation current
                val value : footprint = case kind of
                    G.Application _ =>
                      let val (f,x) =
                            G.closure_application_children graph caller child
                          val a = visit caller requester f
                          val b = visit caller requester x
                      in {raw = plus 1 (plus (#raw a) (#raw b)),
                          inc = plus 1 (plus (#inc a) (#inc b)),
                          ann = plus ty (plus (#ann a) (#ann b)),ty = ty}
                      end
                  | G.AdmittedBinder _ =>
                      let val binder =
                            G.closure_child_binder graph caller child
                          val d = G.binder_closure_data graph caller binder
                          val bt = annotation (#binder d)
                          val b = visit caller
                            (body_requester requester (#body_frame d))
                            (G.binder_closure_body graph caller binder)
                      in {raw = plus 1 (#raw b),inc = plus 2 (#inc b),
                          ann = plus ty (plus bt (#ann b)),ty = ty} end
                  | G.OpaqueRetained => (case profile of NONE =>
                      raise ERR "inventory"
                        "unrecorded opaque annotation portfolio"
                    | SOME held =>
                      let val data = profile_data requester held
                          val _ = spend 1
                          val _ = List.app (fn ty =>
                            (spend 1;types := ty :: !types)) (#types data)
                      in {raw = #raw data,inc = #inc data,
                          ann = #ann data,ty = #ty data} end)
                  | _ => {raw = 1,inc = 1,ann = ty,ty = ty}
                val _ = spend 1
                val _ = memo := (current,value) :: !memo
            in value end end
        fun root current =
          let val _ = begin_root current
          in visit scope (requester0 scope)
               (G.closure_root graph scope current) end
        val values = List.map root roots
    in (values,!types) end

  (* Full repeated syntax/type footprints; memo shares discovery, never
     occurrence sums. Private closure/map/name costs remain unclosed. *)
  fun inventory (focus as Focus {traversal,...}) roots =
    let val work = work_of focus
        val graph = #graph (owner_of focus)
        val maximum = max_limit (#limits (owner_of focus))
        fun begin_root current =
          List.app (fn metric =>
            (W.spend work 1;case G.unfolded_nodes graph metric maximum
                current of
                SOME count => if count <= maximum then () else
                  raise ERR "inventory" "cached syntax exceeds caps"
              | NONE => raise ERR "inventory" "unknown cached syntax"))
            [G.RawNodes,G.BinderInclusiveNodes]
        fun profile_data () held =
          let val data = G.opaque_profile_data graph traversal held
          in {raw = IntInf.fromInt (#raw data),
              inc = IntInf.fromInt (#inc data),
              ann = #ann data,ty = #ty data,types = #types data} end
    in inventory_worker
         {graph = graph,ceiling = IntInf.fromInt (W.work_limit work),
          spend = fn amount => W.spend work amount,
          scope = traversal,begin_root = begin_root,
          profile_for = fn () => fn current =>
            G.opaque_profile_for graph traversal current,
          profile_data = profile_data,
          body_requester = fn requester => fn _ => requester,
          requester0 = fn _ => ()} roots
    end

  (* Only the internal quoted role changes the node bound. Both paths
     retain the original Work debit; semantic result and checked evidence
     are separate portfolios, never a caller scalar-cap override. *)
  datatype quoted_role = SemanticResult | ClosedEquation of footprint
  fun reserve_role role focus ordinal target proofs =
    let val owner = owner_of focus val limits = #limits owner
        val ceiling = IntInf.fromInt (W.work_limit (#work owner))
        fun plus a b = IntInf.min (ceiling+1,a+b)
        fun bound label maximum (value : footprint) =
          if #raw value <= IntInf.fromInt maximum andalso
              #inc value <= IntInf.fromInt maximum then () else
            raise ERR "reserve" (label ^ " exceeds original semantic cap")
        val _ = case role of SemanticResult =>
            bound "target" (#output_limit limits) target
          | ClosedEquation result =>
            (bound "target" (#output_limit limits) result;
             bound "closed equality" (#template_limit limits) target)
        val _ = List.app (bound "proof" (#template_limit limits)) proofs
        val amount = List.foldl (fn (value : footprint,total) =>
          plus total (plus (#raw value) (plus (#inc value) (#ann value))))
          (plus (#raw target) (plus (#inc target) (#ann target))) proofs
        val _ = if ordinal >= 0 andalso amount > 0 andalso amount <= ceiling
          then () else raise ERR "reserve" "malformed/exhausted footprint"
        val token = W.reserve (#work owner)
          {role = W.LocalCarrier,ordinal = ordinal,
           amount = IntInf.toInt amount}
    in W.consume (#work owner) token (IntInf.toInt amount) end
  fun reserve focus ordinal target proofs =
    reserve_role SemanticResult focus ordinal target proofs
  fun equation (a : footprint) (b : footprint) : footprint =
    {raw = 3 + #raw a + #raw b,inc = 3 + #inc a + #inc b,
     ann = 6 + 3 * #ty a + #ann a + #ann b,ty = 1}
  fun policies focus types result_types ordinal future_count policy =
    let
        fun count [] n = n
          | count (_::rest) n = (spend focus 1;count rest (n+1))
        val count_types = count types 0
        val count_results = count result_types 0
        val amount = IntInf.fromInt count_types +
          11 * IntInf.fromInt count_results + IntInf.fromInt future_count
        val _ = if amount > 0 andalso
            amount <= IntInf.fromInt (W.work_limit (work_of focus)) then ()
          else raise ERR "policies" "policy/render portfolio exceeds Work"
        val work = work_of focus
        val token = W.reserve work
          {role = W.FactAssembly,ordinal = ordinal,
           amount = IntInf.toInt amount}
        fun consume amount = W.consume work token amount
        fun call ty = (consume 1;policy ty)
        (* Render only the fixed prospective equality shell AFTER reserving
           its full annotation portfolio. Type internals remain unclosed. *)
        fun render result_type =
          let val _ = consume 4
              val inner = Type.mk_type ("fun",[result_type,Type.bool])
              val _ = consume 4
              val outer = Type.mk_type ("fun",[result_type,inner])
          in [Type.bool,inner,outer] end
        val generated = List.map render result_types
        val _ = List.app call types
        val _ = List.app (List.app call) generated
    in call end

  (* The shared composition worker. Each caller passes the focus and
     conversion operations of its own owner type; the order of every
     reservation and callback is fixed here. *)
  fun compose_worker {initial_focus,work_of,target_focus,node,scope,
                      inventory,reserve,equation,policies,graph_of,
                      theorem_of,checked}
      {first,second,ordinal,check_type} =
    let val initial = initial_focus first
        val work = work_of initial
    in protected work (fn () =>
      let val next = initial_focus second
          val middle = target_focus first val target = target_focus second
      in W.with_step work (fn () =>
      let val _ = if node middle = node next andalso
              scope initial = scope next then () else
            raise ERR "compose" "different exact middle node/frame"
          val (sizes,types) = inventory initial [node initial,node target]
          val (a,b) = case sizes of [a,b] => (a,b)
            | _ => raise ERR "compose" "internal size portfolio"
          val _ = reserve initial ordinal b [equation a b]
          val graph = graph_of initial
          val _ = policies initial types
            [G.type_of graph (node initial)] ordinal 0 check_type
          val theorem = Thm.TRANS (theorem_of first) (theorem_of second)
      in checked (initial,target,theorem) end) end) end
  val compose = compose_worker
    {initial_focus = initial_focus,work_of = work_of,
     target_focus = target_focus,node = node,scope = scope,
     inventory = inventory,reserve = reserve,equation = equation,
     policies = policies,
     graph_of = fn focus => #graph (owner_of focus),
     theorem_of = theorem_of,checked = checked}

  fun prepare_application {parent,left,right,ordinal,check_type} =
    W.with_step (work_of parent) (fn () =>
    let val (old_left,old_right) = application_children parent
        fun chosen old NONE = old
          | chosen old (SOME converted) =
              let val initial = initial_focus converted
                  val _ = if node old = node initial andalso
                      scope old = scope initial then () else
                    raise ERR "application" "different immediate child"
              in target_focus converted end
        val new_left = chosen old_left left
        val new_right = chosen old_right right
        val graph = #graph (owner_of parent)
        val (sizes,types) = inventory parent
          [node parent,node new_left,node new_right]
        val (old,f,x) = case sizes of [a,b,c] => (a,b,c)
          | _ => raise ERR "application" "internal size portfolio"
        val target : footprint =
          {raw = 1 + #raw f + #raw x,inc = 1 + #inc f + #inc x,
           ann = #ty old + #ann f + #ann x,ty = #ty old}
        (* MK_COMB, source ALPHA, target ALPHA and BOTH TRANS results. *)
        val reflexivities =
          (case left of NONE => [equation f f] | SOME _ => []) @
          (case right of NONE => [equation x x] | SOME _ => [])
        val _ = reserve parent ordinal target
          ([equation old target,equation old old,equation target target,
            equation old target,equation old target] @ reflexivities)
    in ApplicationPlan {parent = parent,old_left = old_left,
      old_right = old_right,new_left = new_left,new_right = new_right,
      left = left,right = right,policy = check_type,types = types,
      result_types = G.type_of graph (node parent) ::
        ((case left of NONE => [G.type_of graph (node new_left)]
          | SOME _ => []) @
         (case right of NONE => [G.type_of graph (node new_right)]
          | SOME _ => [])),ordinal = ordinal} end)

  fun execute_application (ApplicationPlan
      {parent,old_left,old_right,new_left,new_right,left,right,
       policy,types,result_types,ordinal}) =
    let val work = work_of parent val graph = #graph (owner_of parent)
        fun proof old NONE = Thm.REFL (G.representative graph (node old))
          | proof _ (SOME converted) = theorem_of converted
    in protected work (fn () => W.with_step work (fn () =>
      let val _ = policies parent types result_types ordinal 0 policy
          val target_node = G.application graph
            (scope parent) (node new_left,node new_right)
          val target = at_node parent target_node
          (* Kernel MK_COMB rebuilds OUTER applications; align both ends
             with the canonical representatives. *)
          val theorem =
            Thm.MK_COMB (proof old_left left,proof old_right right)
          val (a,b) = boolSyntax.dest_eq (Thm.concl theorem)
          val align_left = Thm.ALPHA (G.representative graph (node parent)) a
          val align_right = Thm.ALPHA b (G.representative graph target_node)
          val complete =
            Thm.TRANS align_left (Thm.TRANS theorem align_right)
      in checked (parent,target,complete) end)) end

  fun closed_fact converted {ordinal,check_type} =
    let val initial = initial_focus converted
        val target = target_focus converted
        val work = work_of initial val graph = #graph (owner_of initial)
        val limits = #limits (owner_of initial)
    in W.with_step work (fn () =>
      let val (sizes,types) = inventory initial [node initial,node target]
          val (a,b) = case sizes of [a,b] => (a,b)
            | _ => raise ERR "closed_fact" "internal size portfolio"
          val equality = equation a b
          val _ = reserve_role (ClosedEquation b) initial ordinal equality
            [equality]
          (* The future P type-policy portfolio has at most every held
             unique annotation node plus the THREE new equality nodes.
             Inventory includes binder VARIABLE annotations too. Reserve
             this incidence ceiling before the FIRST supplied policy. *)
          fun policy_count [] n = n
            | policy_count (_::rest) n =
                (spend initial 1;policy_count rest (n+1))
          val future_count = policy_count types 3
          val policy = policies initial types
            [G.type_of graph (node initial)] ordinal future_count check_type
          val theorem = theorem_of converted
          val operator = Term.rator (Term.rator (Thm.concl theorem))
          val head = G.constant graph (scope initial) operator
          val partial =
            G.application graph (scope initial) (head,node initial)
          val equality_node =
            G.application graph (scope initial) (partial,node target)
      in P.record_closed graph (scope initial)
           {node = equality_node,theorem = theorem,
            template_limit = #template_limit limits,check_type = policy}
      end) end

  (* The body conversion must be the one under the parent's own binder. *)
  fun binder_of parent body =
    let val graph = #graph (owner_of parent)
        val Focus {traversal,child,...} = parent
        val closure = G.closure_child_binder graph traversal child
        val captured = G.binder_closure_data graph traversal closure
        val initial = initial_focus body
        val _ = if node initial = #body captured andalso
            scope initial = #body_frame captured then () else
          raise ERR "lambda" "different owned body node/frame"
    in closure end

  fun lift_lambda {parent,body,record_ordinal,lift_ordinal,check_type} =
    protected (work_of parent) (fn () =>
    let val owner = owner_of parent
        val closure = binder_of parent body
        val evidence = closed_fact body
          {ordinal = record_ordinal,check_type = check_type}
        val result = L.execute (L.prepare
          {graph = #graph owner,caller = scope parent,scope = scope parent,
           sources = #sources owner,work = #work owner,ordinal = lift_ordinal,
           binder = closure,body_fact = evidence,check_type = check_type})
        val {target,theorem,...} = L.endpoints result
    in checked (parent,at_node parent target,theorem) end)

  (* The parent's lineage category, as recorded by Q. *)
  fun category_of parent = case provenance parent of
      OriginalOccurrence => Q.Original
    | OriginalDescendant => Q.Original
    | OriginalPositiveGoal => Q.Original
    | PositiveGoalDescendant => Q.Original
    | UnopenedPositiveGoal => Q.Original
    | UnopenedGoalDescendant => Q.Original
    | UnopenedOriginalOccurrence => Q.Original
    | UnopenedOriginalDescendant => Q.Original
    | ClosedAuxiliaryRoot => Q.Auxiliary
    | ClosedAuxiliaryDescendant => Q.Auxiliary
    | _ => Q.Generated
  fun expected focus : Q.expected =
    let val owner = owner_of focus
    in {graph = #graph owner,scope = scope focus,sources = #sources owner,
        work = #work owner} end

  fun lift_lambda_admitted
      {parent,admission,body,record_ordinal,lift_ordinal,check_type} =
    protected (work_of parent) (fn () =>
    let val owner = owner_of parent
        val d = Q.describe_for (expected parent) admission
        (* Private lineage ordinal, not the public Source-index getter.
           -1 agrees with lower Goal DATA and confers no P.Source slot. *)
        val Focus {root_ordinal = held_ordinal,...} = parent
        val _ = if #node d = node parent andalso
            #category d = category_of parent andalso
            #occurrence d = held_ordinal then () else
          raise ERR "lambda_admitted" "different parent admission provenance"
        val _ = binder_of parent body
        val evidence = closed_fact body
          {ordinal = record_ordinal,check_type = check_type}
        val result = L.execute (L.prepare_admitted
          {graph = #graph owner,scope = scope parent,
           sources = #sources owner,work = #work owner,ordinal = lift_ordinal,
           admission = admission,body_fact = evidence,
           check_type = check_type})
        val {target,theorem,...} = L.endpoints result
    in checked (parent,at_node parent target,theorem) end)

  fun alpha_changed converted =
    let val initial = initial_focus converted
        val target = target_focus converted
        val work = work_of initial
    in W.with_step work (fn () =>
      not (A.same_inside work
        {caller = scope initial,traversal = scope initial,
         left = child initial,right = child target})) end

  (* Authentic lower focus determines the source role; its semantic
     evidence is not previous Work credit. The comparison itself debits
     SAME Work before Term.aconv. *)
  fun alpha_changed_admitted {conversion,admission} =
    let val initial = initial_focus conversion
        val target = target_focus conversion
        val work = work_of initial
        val Focus {root_ordinal,...} = initial
    in W.with_step work (fn () =>
      let val data = Q.describe_for (expected initial) admission
          val _ = if #node data = node initial andalso
              #occurrence data = root_ordinal then () else
            raise ERR "alpha_changed_admitted" "different initial receipt"
          val matching = case (provenance initial,#category data) of
              (OriginalOccurrence,Q.Original) => true
            | (OriginalDescendant,Q.Original) => true
            | (OriginalPositiveGoal,Q.Original) => true
            | (PositiveGoalDescendant,Q.Original) => true
            | (ClosedAuxiliaryRoot,Q.Auxiliary) => true
            | (ClosedAuxiliaryDescendant,Q.Auxiliary) => true
            | (GeneratedResult,Q.Generated) => true
            | (GeneratedDescendant,Q.Generated) => true
            | _ => false
          val _ = if matching then () else raise ERR "alpha_changed_admitted"
            "different original/generated source role"
      in not (A.same_admitted_inside work
           {caller = scope initial,traversal = scope initial,
            left = child initial,right = child target,admission = admission})
      end) end

  fun restore_original converted {ordinal,check_type} =
    let val initial = initial_focus converted
        val work = work_of initial
    in protected work (fn () => W.with_step work (fn () =>
      let val Focus {original,opened,provenance,...} = initial
          val _ = if provenance = OriginalOccurrence then ()
            else raise ERR "restore_original" "not an initial root occurrence"
          val graph = #graph (owner_of initial)
          val target = target_focus converted
          val (sizes,types) = inventory initial [node initial,node target]
          val (a,b) = case sizes of [a,b] => (a,b)
            | _ => raise ERR "restore_original" "internal size portfolio"
          (* S.import and the registered opened recipe use ALPHA/REFL/
             MK_COMB only: the full raw/inclusive/type profile is preserved.
             Do NOT decode a possibly opaque raw original to obtain a quote.
             The TWO new TRANS results each have the old+target profile. *)
          val _ = reserve initial ordinal b [equation a b,equation a b]
          val _ = policies initial types
            [G.type_of graph (node initial)] ordinal 0 check_type
          val tail = Thm.TRANS (#bridge opened) (theorem_of converted)
      in Thm.TRANS (#bridge original) tail end)) end

  (* ROOT-only checked canonical Source transport for the existing GP/F
     binder row. Raw USER source restoration remains the separate API. *)
  fun source_conversion converted {ordinal,check_type} =
    let val initial = initial_focus converted val work = work_of initial
    in protected work (fn () => W.with_step work (fn () =>
      let
        val Focus {owner,original,opened,provenance,...} = initial
        val graph = #graph owner val root = #root owner
        val limits = #limits owner
        val _ = if provenance = OriginalOccurrence then ()
          else raise ERR "source_conversion" "not an initial root occurrence"
        val target = target_focus converted
        val (sizes,types) = inventory initial [node initial,node target]
        val (a,b) = case sizes of [a,b] => (a,b)
          | _ => raise ERR "source_conversion" "internal size portfolio"
        (* Existing held operands: opened alpha bridge aa and owned ab.
           New operations: target REFL bb and one canonical Source TRANS ab.
           No raw original.bridge participates in this canonical result. *)
        val _ = reserve initial ordinal b
          [equation a a,equation a b,equation b b,equation a b]
        val identity =
          G.plan_identity_closure_view graph root (#template_limit limits)
            {target = child target,retain = [child initial]}
        (* Quote the EXACT existing P.record_conversion forest before any
           supplied policy. Its unique G.reachable includes binder VARIABLE
           nodes. Borrow argument spines; no unadmitted Args @ rest here.
           G.reachable/private Type implementation work remains unclosed. *)
        val reachable = G.reachable graph [node initial,node target]
        val remaining = ref (#template_limit limits)
        fun type_walk pending =
          (spend initial 1;case pending of [] => () | spine::more =>
            (spend initial 1;case spine of [] => type_walk more
             | ty::rest =>
               let val _ = if !remaining > 0 then
                     remaining := !remaining-1 else
                     raise ERR "source_conversion" "P type forest exceeds cap"
                   val _ = spend initial 1
               in if Type.is_vartype ty then
                    (spend initial 1;type_walk (rest::more))
                  else let val args = #2 (Type.dest_type ty)
                           val _ = spend initial 2
                       in type_walk (args::rest::more) end end))
        fun forecast [] count = count
          | forecast (current::rest) count =
              (spend initial 1;type_walk [[G.type_of graph current]];
               forecast rest (count+1))
        val future_count = forecast reachable 0
        val policy = policies initial types
          [G.type_of graph (node initial)] ordinal future_count check_type
        val target_view = G.execute_identity_closure_view identity
        val theorem = Thm.TRANS (#bridge opened) (theorem_of converted)
      in P.record_conversion graph root
           {source = #node original,source_view = opened,
            target = node target,target_view = target_view,theorem = theorem,
            template_limit = #template_limit limits,check_type = policy}
      end)) end

  (* A fixed negation closure, AFTER owned positive-Goal traversal. It does
     not create a traversal focus with a larger input/output syntax limit. *)
  fun denial_conversion converted {denial_view,ordinal,check_type} =
    let val initial = initial_focus converted val work = work_of initial
    in protected work (fn () => W.with_step work (fn () =>
      let
        val Focus {owner,original,opened,provenance,...} = initial
        val graph = #graph owner val root = #root owner
        val sources = #sources owner val limits = #limits owner
        val _ = if provenance = OriginalPositiveGoal then ()
          else raise ERR "denial_conversion"
            "requires owned opened positive Goal root"
        val _ = spend initial 1
        val denied = case S.reconciliation_sources sources of first::_ => first
          | [] => raise ERR "denial_conversion" "original denial absent"
        val old_child = G.closure_root graph root (#node denial_view)
        val target = target_focus converted
        val (sizes,types) = inventory initial
          [node initial,node target,#node denial_view]
        val (a,b) = case sizes of [a,b,_] => (a,b)
          | _ => raise ERR "denial_conversion" "internal portfolio"
        fun negated (value : footprint) : footprint =
          {raw = #raw value+2,inc = #inc value+2,
           ann = #ann value+4,ty = 1}
        val na = negated a val nb = negated b
        val head = case G.view graph (#node denied) of G.Application (f,_) => f
          | _ => raise ERR "denial_conversion" "retained denial not wrapper"
        (* Two held Goal bridges, owned equation, two Goal TRANS results,
           held denial bridge and SYM, AP_TERM, input ALPHA, two prefix
           TRANS, output ALPHA, final TRANS, identity REFL, old view bridge.
           Each is quoted with repeated endpoints; nothing is refunded. *)
        val _ = spend initial 15 (* copied footprint portfolio incidence *)
        val proofs = [equation a a,equation a a,equation a b,
          equation a a,equation a b,equation na na,equation na na,
          equation na nb,equation na na,equation na nb,equation na nb,
          equation nb nb,equation na nb,equation nb nb,equation na na]
        val ceiling = IntInf.fromInt (W.work_limit work)
        fun plus x y = IntInf.min (ceiling+1,x+y)
        fun shape (value : footprint) =
          if #raw value <= IntInf.fromInt (#template_limit limits) andalso
              #inc value <= IntInf.fromInt (#template_limit limits) then ()
          else raise ERR "denial_conversion" "wrapper proof exceeds template"
        val _ = shape nb val _ = List.app shape proofs
        fun extent (value : footprint) =
          plus (#raw value) (plus (#inc value) (#ann value))
        val amount = List.foldl (fn (value,total) => plus (extent value) total)
          (extent nb) proofs
        val _ = if ordinal >= 0 andalso amount > 0 andalso amount <= ceiling
          then () else raise ERR "denial_conversion" "wrapper Work exhausted"
        val token = W.reserve work {role = W.GoalDenial,ordinal = ordinal,
          amount = IntInf.toInt amount}
        val _ = W.consume work token (IntInf.toInt amount)
        val _ = spend initial 1
        (* Existing P forest plus ONE prospective wrapper-node Bool. The
           extra node is a conservative reservation if G.application hits;
           this is not a whole private-map/allocation or parity claim. *)
        val reachable =
          G.reachable graph [#node denial_view,node target,head]
        val _ = spend initial 1
        val remaining = ref (#template_limit limits)
        fun walk pending =
          (spend initial 1;case pending of [] => () | spine::more =>
            (spend initial 1;case spine of [] => walk more | ty::rest =>
              let val _ = if !remaining > 0 then remaining := !remaining-1
                    else raise ERR "denial_conversion" "P type forest cap"
              in if Type.is_vartype ty then walk (rest::more)
                 else walk ((#2 (Type.dest_type ty))::rest::more) end))
        fun forecast [] count = count
          | forecast (n::rest) count =
              (walk [[G.type_of graph n]];forecast rest (count+1))
        val future = forecast reachable 0
        val _ = walk [[Type.bool]]
        val _ = spend initial (length proofs)
        val headers = List.map (fn _ => Type.bool) proofs
        val policy = policies initial types headers ordinal (future+1)
          check_type
        val negative = G.application graph root (head,node target)
        val new_child = G.closure_root graph root negative
        val identity =
          G.plan_identity_closure_view graph root (#template_limit limits)
            {target = new_child,retain = [child initial,old_child]}
        val first = Thm.TRANS (#bridge original) (#bridge opened)
        val goal = Thm.TRANS first (theorem_of converted)
        val lifted = Thm.AP_TERM boolSyntax.negation goal
        val (left,right) = boolSyntax.dest_eq (Thm.concl lifted)
        (* Both outer constructors have the SAME admitted immediate child. *)
        val input_alignment = Thm.ALPHA (#original denied) left
        val output_alignment =
          Thm.ALPHA right (G.representative graph negative)
        val prefix = Thm.SYM (#bridge denied)
        val middle = Thm.TRANS input_alignment lifted
        val raw = Thm.TRANS prefix middle
        val theorem = Thm.TRANS raw output_alignment
        val target_view = G.execute_identity_closure_view identity
      in P.record_conversion graph root
           {source = #node denied,source_view = denial_view,target = negative,
            target_view = target_view,theorem = theorem,
            template_limit = #template_limit limits,check_type = policy}
      end)) end
  (* Policy transport is distinct from the old finite focus/conversion.
     Native ceilings come only from the actual retained caller contract. *)
  structure NativePolicyTransport =
  struct
    structure RP = SmtReplayResourcePolicy
    structure NC = SmtReplayNativeContract
    type owner =
      {graph:G.graph,root:G.scope,sources:S.sources,work:W.portfolio,
       limits:W.limits,policy_limits:RP.semantic_policy,
       native_contract:NC.contract,native_data:NC.limits,
       profiles:G.policy_opaque_profile list}
    datatype focus = Focus of
      {owner:owner,traversal:G.scope,child:G.closure_child,node:G.node,
       original:G.source,opened:G.source,root_ordinal:IntInf.int,
       provenance:provenance,goal_unopened:bool}
    datatype conversion = Conversion of
      {initial:focus,target:focus,theorem:Thm.thm}
    datatype application_plan = ApplicationPlan of
      {parent:focus,old_left:focus,old_right:focus,
       new_left:focus,new_right:focus,left:conversion option,
       right:conversion option,policy:Type.hol_type -> unit,
       types:Type.hol_type list,result_types:Type.hol_type list,
       ordinal:int}
  fun owner_of (Focus {owner,...}) = owner
  fun work_of f = #work (owner_of f)
  fun protected work operation =
    operation () handle primary => (W.close work;raise primary)
  fun spend focus amount =
    W.spend_policy (work_of focus) (IntInf.fromInt amount)
  fun description_for (Focus {traversal,node,provenance,root_ordinal,...}) =
    {node = node,scope = traversal,provenance = provenance,
     occurrence = if root_ordinal >= 0 then SOME root_ordinal else NONE}
  fun node (Focus {node,...}) = node
  fun scope (Focus {traversal,...}) = traversal
  fun child (Focus {child,...}) = child
  fun provenance (Focus {provenance,...}) = provenance

  (* Every derived focus normalizes its own handle to the actual traversal
     frame. It does not infer body frames from node_scope of constants or
     adopt a first source_anchor. *)
  fun at (Focus {owner,original,opened,root_ordinal,goal_unopened,...})
      traversal current provenance =
    Focus {owner = owner,traversal = traversal,
           child = G.closure_root (#graph owner) traversal current,
           node = current,original = original,opened = opened,
           root_ordinal = root_ordinal,provenance = provenance,
           goal_unopened = goal_unopened}
  fun descend parent traversal incoming_caller incoming provenance =
    at parent traversal (G.closure_child_node (#graph (owner_of parent))
      incoming_caller incoming) provenance
  fun at_node parent current = at parent (scope parent) current GeneratedResult
  fun descendant parent = case provenance parent of
      OriginalOccurrence => OriginalDescendant
    | OriginalDescendant => OriginalDescendant
    | OriginalPositiveGoal => PositiveGoalDescendant
    | PositiveGoalDescendant => PositiveGoalDescendant
    | UnopenedPositiveGoal => UnopenedGoalDescendant
    | UnopenedGoalDescendant => UnopenedGoalDescendant
    | UnopenedOriginalOccurrence => UnopenedOriginalDescendant
    | UnopenedOriginalDescendant => UnopenedOriginalDescendant
    | ClosedAuxiliaryRoot => ClosedAuxiliaryDescendant
    | ClosedAuxiliaryDescendant => ClosedAuxiliaryDescendant
    | _ => GeneratedDescendant

  (* The same Source-root start for the native policy limits. *)
  fun start_source work view native_contract profiles select ordinal
      provenances =
    start_worker
      {limits = fn () =>
         let val native = NC.for_work native_contract
         in (#semantic_limits native,W.semantic_policy work,native) end,
       spend = fn () => W.spend_policy work 1,
       make = fn (limits,policy_limits,native) =>
         fn {graph,root,sources,original,opened,current,child,
             provenance,goal_unopened} =>
         Focus
          {owner = {graph = graph,root = root,sources = sources,work = work,
                    limits = limits,policy_limits = policy_limits,
                    native_contract = native_contract,native_data = native,
                    profiles = profiles},
           traversal = root,child = child,node = current,
           original = original,opened = opened,root_ordinal = ordinal,
           provenance = provenance,goal_unopened = goal_unopened}}
      work view select provenances
  fun start_goal work {view,native_contract,profiles} =
    start_source work view native_contract profiles goal_original ~1
      (UnopenedPositiveGoal,OriginalPositiveGoal)
  (* The supplied ordinal must name a retained assumption (>=1).
     The option selects genuine opened syntax or explicitly unopened DATA,
     never a caller category/cap override. SAME Work owns the action. *)
  fun start_assumption work {occurrence,view,native_contract,profiles} =
    start_source work view native_contract profiles
      (assumption_original (fn () => W.spend_policy work 1) occurrence)
      occurrence (UnopenedOriginalOccurrence,OriginalOccurrence)

  fun application_children (parent as Focus {traversal,child,...}) =
    protected (work_of parent) (fn () =>
    let val (f,x) = G.closure_application_children
          (#graph (owner_of parent)) traversal child
    in (descend parent traversal traversal f (descendant parent),
        descend parent traversal traversal x (descendant parent)) end)
  fun binder_body (parent as Focus {traversal,child,...}) =
    protected (work_of parent) (fn () =>
    let val graph = #graph (owner_of parent)
        val closure = G.closure_child_binder graph traversal child
        val data = G.binder_closure_data graph traversal closure
        val body = G.binder_closure_body graph traversal closure
    in descend parent (#body_frame data) traversal body (descendant parent)
    end)

  fun checked (initial,target,theorem) =
    Conversion {initial = initial,target = target,theorem = theorem}
  fun endpoints (Conversion {initial,target,theorem}) =
    {source = node initial,target = node target,theorem = theorem}
  fun theorem_of (Conversion {theorem,...}) = theorem
  fun conversion_description_for (Conversion {initial,target,...}) =
    {source = node initial,target = node target,scope = scope initial}

  fun target_focus (Conversion {target,...}) = target
  fun initial_focus (Conversion {initial,...}) = initial

  fun adopt_beta focus receipt = W.with_step (work_of focus) (fn () =>
    let val {source,target,theorem} = B.endpoints_with_policy receipt
        val _ = if source = node focus then () else
          raise ERR "adopt_beta" "different owned source focus"
    in checked (focus,at_node focus target,theorem) end)
  fun profile_for focus frame current =
    let val owner = owner_of focus
        fun seek [] = NONE
          | seek (held::rest) =
              let val _ = spend focus 1
                  val data = G.opaque_profile_data_with_policy (#graph owner)
                    frame held
              in if #node data = current then SOME held else seek rest end
    in seek (#profiles owner) end

  fun inventory focus roots =
    let val graph = #graph (owner_of focus)
        val maximum = max_limit (#limits (owner_of focus))
        val ceiling = IntInf.fromInt (#type_work_limit (#native_data (owner_of
          focus)))
        fun begin_root current =
          let
            val capture = G.prepare_profiled_metric graph (scope focus)
              {node = current,profiles = #profiles (owner_of focus)}
            val data = G.profiled_metric_data graph (scope focus) capture
            val _ = spend focus 2
          in if #raw data <= IntInf.fromInt maximum andalso
                #inc data <= IntInf.fromInt maximum then () else
              raise ERR "inventory" "cached syntax exceeds caps"
          end
        fun profile_data requester held =
          let val data = G.opaque_profile_data_with_policy graph requester held
          in {raw = #raw data,inc = #inc data,ann = #ann data,ty = #ty data,
              types = #types data} end
    in inventory_worker
         {graph = graph,ceiling = ceiling,spend = spend focus,
          scope = scope focus,begin_root = begin_root,
          profile_for = fn requester => fn current =>
            profile_for focus requester current,
          profile_data = profile_data,
          body_requester = fn _ => fn frame => frame,
          requester0 = fn frame => frame} roots
    end

  (* Only the internal quoted role changes the node bound. Both paths
     retain the original Work debit; semantic result and checked evidence
     are separate portfolios, never a caller scalar-cap override. *)
  datatype quoted_role = SemanticResult | ClosedEquation of footprint
  fun reserve_role role focus ordinal target proofs =
    let val owner = owner_of focus val limits = #limits owner
        val ceiling = IntInf.fromInt (#type_work_limit (#native_data owner))
        fun plus a b = IntInf.min (ceiling+1,a+b)
        val policy_limits = #policy_limits owner
        fun bound label maximum policy (value : footprint) =
          if #raw value <= IntInf.fromInt maximum andalso
              #inc value <= IntInf.fromInt maximum andalso
              RP.allows policy (#raw value) andalso
              RP.allows policy (#inc value) then () else
            raise ERR "reserve" (label ^ " exceeds original semantic cap")
        val _ = case role of SemanticResult =>
            bound "target" (#output_limit limits)
              (#output_limit policy_limits) target
          | ClosedEquation result =>
            (bound "target" (#output_limit limits)
               (#output_limit policy_limits) result;
             bound "closed equality" (#template_limit limits)
               (#template_limit policy_limits) target)
        val _ = List.app (bound "proof" (#template_limit limits)
          (#template_limit policy_limits)) proofs
        val amount = List.foldl (fn (value : footprint,total) =>
          plus total (plus (#raw value) (plus (#inc value) (#ann value))))
          (plus (#raw target) (plus (#inc target) (#ann target))) proofs
        val _ = if ordinal >= 0 andalso amount > 0 andalso amount <= ceiling
          then () else raise ERR "reserve" "malformed/exhausted footprint"
        val token = W.reserve_policy (#work owner)
          {role = W.LocalCarrier,ordinal = ordinal,
           amount = amount}
    in W.consume_policy (#work owner) token amount end
  fun reserve focus ordinal target proofs =
    reserve_role SemanticResult focus ordinal target proofs
  fun equation (a : footprint) (b : footprint) : footprint =
    {raw = 3 + #raw a + #raw b,inc = 3 + #inc a + #inc b,
     ann = 6 + 3 * #ty a + #ann a + #ann b,ty = 1}
  fun policies focus types result_types ordinal future_count policy =
    let
        fun count [] n = n
          | count (_::rest) n = (spend focus 1;count rest (n+1))
        val count_types = count types 0
        val count_results = count result_types 0
        val amount = IntInf.fromInt count_types +
          11 * IntInf.fromInt count_results + IntInf.fromInt future_count
        val _ = if amount > 0 andalso
            amount <= IntInf.fromInt (#type_work_limit (#native_data (owner_of
              focus))) then ()
          else raise ERR "policies" "policy/render portfolio exceeds Work"
        val work = work_of focus
        val token = W.reserve_policy work
          {role = W.FactAssembly,ordinal = ordinal,
           amount = amount}
        fun consume amount =
          W.consume_policy work token (IntInf.fromInt amount)
        fun call ty = (consume 1;policy ty)
        (* Render only the fixed prospective equality shell AFTER reserving
           its full annotation portfolio. Type internals remain unclosed. *)
        fun render result_type =
          let val _ = consume 4
              val inner = Type.mk_type ("fun",[result_type,Type.bool])
              val _ = consume 4
              val outer = Type.mk_type ("fun",[result_type,inner])
          in [Type.bool,inner,outer] end
        val generated = List.map render result_types
        val _ = List.app call types
        val _ = List.app (List.app call) generated
    in call end

  (* Quote the actual P callback forest: unique graph annotations followed
     by genuine opaque-profile Type roots. Separate root captures may repeat
     a shared profile; that is conservative, never a missing occurrence.
     [prepare] is the profiled metric capture of the caller's publication. *)
  fun type_forest prepare focus roots prospective =
    let val owner = owner_of focus val graph = #graph owner
        val frame = scope focus
        val captures = List.map (fn node =>
          prepare graph frame {node = node,profiles = #profiles owner}) roots
        val nodes = G.reachable graph roots
        val extra = List.concat (List.map (fn capture =>
          #types (G.profiled_metric_data graph frame capture)) captures)
        val remaining = ref (#template_limit (#limits owner))
        fun walk [] = ()
          | walk (pending::more) =
              (spend focus 1;case pending of [] => walk more | ty::rest =>
                let val _ = if !remaining > 0 then remaining := !remaining-1
                      else raise ERR "future_type_forest"
                        "P type forest exceeds native template"
                in if Type.is_vartype ty then walk (rest::more)
                   else walk ((#2 (Type.dest_type ty))::rest::more) end)
        fun count_types [] n = n
          | count_types (ty::rest) n =
              (spend focus 1;walk [[ty]];count_types rest (n+1))
        fun count_nodes [] n = n
          | count_nodes (node::rest) n =
              (spend focus 1;walk [[G.type_of graph node]];
               count_nodes rest (n+1))
        (* These are the admitted fixed equality shell's three new graph
           annotation roots, not a count of arbitrary expanded syntax. *)
    in count_types extra (count_nodes nodes prospective) end
  val future_type_forest = type_forest G.prepare_profiled_metric

  val compose = compose_worker
    {initial_focus = initial_focus,work_of = work_of,
     target_focus = target_focus,node = node,scope = scope,
     inventory = inventory,reserve = reserve,equation = equation,
     policies = policies,
     graph_of = fn focus => #graph (owner_of focus),
     theorem_of = theorem_of,checked = checked}

  fun prepare_application {parent,left,right,ordinal,check_type} =
    W.with_step (work_of parent) (fn () =>
    let val (old_left,old_right) = application_children parent
        fun chosen old NONE = old
          | chosen old (SOME converted) =
              let val initial = initial_focus converted
                  val _ = if node old = node initial andalso
                      scope old = scope initial then () else
                    raise ERR "application" "different immediate child"
              in target_focus converted end
        val new_left = chosen old_left left
        val new_right = chosen old_right right
        val graph = #graph (owner_of parent)
        val (sizes,types) = inventory parent
          [node parent,node new_left,node new_right]
        val (old,f,x) = case sizes of [a,b,c] => (a,b,c)
          | _ => raise ERR "application" "internal size portfolio"
        val target : footprint =
          {raw = 1 + #raw f + #raw x,inc = 1 + #inc f + #inc x,
           ann = #ty old + #ann f + #ann x,ty = #ty old}
        (* MK_COMB, source ALPHA, target ALPHA and BOTH TRANS results. *)
        val reflexivities =
          (case left of NONE => [equation f f] | SOME _ => []) @
          (case right of NONE => [equation x x] | SOME _ => [])
        val _ = reserve parent ordinal target
          ([equation old target,equation old old,equation target target,
            equation old target,equation old target] @ reflexivities)
    in ApplicationPlan {parent = parent,old_left = old_left,
      old_right = old_right,new_left = new_left,new_right = new_right,
      left = left,right = right,policy = check_type,types = types,
      result_types = G.type_of graph (node parent) ::
        ((case left of NONE => [G.type_of graph (node new_left)]
          | SOME _ => []) @
         (case right of NONE => [G.type_of graph (node new_right)]
          | SOME _ => [])),ordinal = ordinal} end)

  fun execute_application (ApplicationPlan
      {parent,old_left,old_right,new_left,new_right,left,right,
       policy,types,result_types,ordinal}) =
    let val work = work_of parent val graph = #graph (owner_of parent)
        fun proof old NONE = Thm.REFL (G.representative graph (node old))
          | proof _ (SOME converted) = theorem_of converted
    in protected work (fn () => W.with_step work (fn () =>
      let val _ = policies parent types result_types ordinal 0 policy
          val target_node = G.application graph
            (scope parent) (node new_left,node new_right)
          val target = at_node parent target_node
          (* Kernel MK_COMB rebuilds OUTER applications; align both ends
             with the canonical representatives. *)
          val theorem =
            Thm.MK_COMB (proof old_left left,proof old_right right)
          val (a,b) = boolSyntax.dest_eq (Thm.concl theorem)
          val align_left = Thm.ALPHA (G.representative graph (node parent)) a
          val align_right = Thm.ALPHA b (G.representative graph target_node)
          val complete =
            Thm.TRANS align_left (Thm.TRANS theorem align_right)
      in checked (parent,target,complete) end)) end

  fun closed_fact converted {ordinal,check_type} =
    let val initial = initial_focus converted
        val target = target_focus converted
        val work = work_of initial val graph = #graph (owner_of initial)
    in W.with_step work (fn () =>
      let val (sizes,types) = inventory initial [node initial,node target]
          val (a,b) = case sizes of [a,b] => (a,b)
            | _ => raise ERR "closed_fact" "internal size portfolio"
          val equality = equation a b
          val _ = reserve_role (ClosedEquation b) initial ordinal equality
            [equality]
          (* The future P type-policy portfolio has at most every held
             unique annotation node plus the THREE new equality nodes.
             Inventory includes binder VARIABLE annotations too. Reserve
             this incidence ceiling before the FIRST supplied policy. *)
          val future_count = future_type_forest initial
            [node initial,node target] 3
          val policy = policies initial types
            [G.type_of graph (node initial)] ordinal future_count check_type
          val theorem = theorem_of converted
          val operator = Term.rator (Term.rator (Thm.concl theorem))
          val head = G.constant graph (scope initial) operator
          val partial =
            G.application graph (scope initial) (head,node initial)
          val equality_node =
            G.application graph (scope initial) (partial,node target)
      in P.record_closed_with_policy_profiles graph (scope initial)
           {node = equality_node,theorem = theorem,
            template_limit = #template_limit (#policy_limits (owner_of
              initial)),
            check_type = policy,profiles = #profiles (owner_of initial)}
      end) end

  fun source_conversion converted {ordinal,check_type} =
    let val initial = initial_focus converted val work = work_of initial
    in protected work (fn () => W.with_step work (fn () =>
      let
        val Focus {owner,original,opened,provenance,...} = initial
        val graph = #graph owner val root = #root owner
        val limits = #limits owner
        val _ = if provenance = OriginalOccurrence then ()
          else raise ERR "source_conversion" "not an initial root occurrence"
        val target = target_focus converted
        val (sizes,types) = inventory initial [node initial,node target]
        val (a,b) = case sizes of [a,b] => (a,b)
          | _ => raise ERR "source_conversion" "internal size portfolio"
        (* Existing held operands: opened alpha bridge aa and owned ab.
           New operations: target REFL bb and one canonical Source TRANS ab.
           No raw original.bridge participates in this canonical result. *)
        val _ = reserve initial ordinal b
          [equation a a,equation a b,equation b b,equation a b]
        val identity = G.plan_identity_closure_view_with_policy graph root
          (RP.from_int (#template_limit limits))
          {target = child target,retain = [child initial],
           profiles = #profiles owner}
        (* Quote the EXACT existing P.record_conversion forest before any
           supplied policy. Its unique G.reachable includes binder VARIABLE
           nodes. Borrow argument spines; no unadmitted Args @ rest here.
           G.reachable/private Type implementation work remains unclosed. *)
        val reachable = G.reachable graph [node initial,node target]
        (* P captures the source and target profiles in this exact order.
           Their retained Type roots supplement graph reachability; neither
           vector is replaced with a caller count or old int registry. *)
        val profile_types = List.concat (List.map (fn current =>
          #types (G.profiled_metric_data graph root
            (G.prepare_profiled_metric graph root
              {node = current,profiles = #profiles owner})))
          [node initial,node target])
        val remaining = ref (#template_limit limits)
        fun type_walk pending =
          (spend initial 1;case pending of [] => () | spine::more =>
            (spend initial 1;case spine of [] => type_walk more
             | ty::rest =>
               let val _ = if !remaining > 0 then
                     remaining := !remaining-1 else
                     raise ERR "source_conversion" "P type forest exceeds cap"
                   val _ = spend initial 1
               in if Type.is_vartype ty then
                    (spend initial 1;type_walk (rest::more))
                  else let val args = #2 (Type.dest_type ty)
                           val _ = spend initial 2
                       in type_walk (args::rest::more) end end))
        fun forecast [] count = count
          | forecast (current::rest) count =
              (spend initial 1;type_walk [[G.type_of graph current]];
               forecast rest (count+1))
        fun forecast_extra [] count = count
          | forecast_extra (ty::rest) count =
              (spend initial 1;type_walk [[ty]];
               forecast_extra rest (count+1))
        val future_count = forecast_extra profile_types (forecast reachable 0)
        val policy = policies initial types
          [G.type_of graph (node initial)] ordinal future_count check_type
        val target_view = G.execute_identity_closure_view identity
        val theorem = Thm.TRANS (#bridge opened) (theorem_of converted)
      in P.record_conversion_with_policy_profiles graph root
           {source = #node original,source_view = opened,
            target = node target,target_view = target_view,theorem = theorem,
            template_limit = #template_limit (#policy_limits owner),
            check_type = policy,profiles = #profiles owner}
      end)) end

  (* A fixed negation closure, AFTER owned positive-Goal traversal. It does
     not create a traversal focus with a larger input/output syntax limit. *)
  fun denial_conversion converted {denial_view,ordinal,check_type} =
    let val initial = initial_focus converted val work = work_of initial
    in protected work (fn () => W.with_step work (fn () =>
      let
        val Focus {owner,original,opened,provenance,...} = initial
        val graph = #graph owner val root = #root owner
        val sources = #sources owner val limits = #limits owner
        val _ = if provenance = OriginalPositiveGoal then ()
          else raise ERR "denial_conversion"
            "requires owned opened positive Goal root"
        val _ = spend initial 1
        val denied = case S.reconciliation_sources sources of first::_ => first
          | [] => raise ERR "denial_conversion" "original denial absent"
        val old_child = G.closure_root graph root (#node denial_view)
        val target = target_focus converted
        val (sizes,types) = inventory initial
          [node initial,node target,#node denial_view]
        val (a,b) = case sizes of [a,b,_] => (a,b)
          | _ => raise ERR "denial_conversion" "internal portfolio"
        fun negated (value : footprint) : footprint =
          {raw = #raw value+2,inc = #inc value+2,
           ann = #ann value+4,ty = 1}
        val na = negated a val nb = negated b
        val head = case G.view graph (#node denied) of G.Application (f,_) => f
          | _ => raise ERR "denial_conversion" "retained denial not wrapper"
        (* Two held Goal bridges, owned equation, two Goal TRANS results,
           held denial bridge and SYM, AP_TERM, input ALPHA, two prefix
           TRANS, output ALPHA, final TRANS, identity REFL, old view bridge.
           Each is quoted with repeated endpoints; nothing is refunded. *)
        val _ = spend initial 15 (* copied footprint portfolio incidence *)
        val proofs = [equation a a,equation a a,equation a b,
          equation a a,equation a b,equation na na,equation na na,
          equation na nb,equation na na,equation na nb,equation na nb,
          equation nb nb,equation na nb,equation nb nb,equation na na]
        val ceiling = IntInf.fromInt (#type_work_limit (#native_data owner))
        fun plus x y = IntInf.min (ceiling+1,x+y)
        fun shape (value : footprint) =
          if #raw value <= IntInf.fromInt (#template_limit limits) andalso
              #inc value <= IntInf.fromInt (#template_limit limits) then ()
          else raise ERR "denial_conversion" "wrapper proof exceeds template"
        val _ = shape nb val _ = List.app shape proofs
        val _ = List.app (fn (value : footprint) =>
          if RP.allows (#template_limit (#policy_limits owner)) (#raw value)
              andalso RP.allows (#template_limit (#policy_limits owner))
                (#inc value) then () else raise ERR "denial_conversion"
                  "wrapper exceeds metadata template") (nb::proofs)
        fun extent (value : footprint) =
          plus (#raw value) (plus (#inc value) (#ann value))
        val amount = List.foldl (fn (value,total) => plus (extent value) total)
          (extent nb) proofs
        val _ = if ordinal >= 0 andalso amount > 0 andalso amount <= ceiling
          then () else raise ERR "denial_conversion" "wrapper Work exhausted"
        val token = W.reserve_policy work
          {role = W.GoalDenial,ordinal = ordinal,amount = amount}
        val _ = W.consume_policy work token amount
        val _ = spend initial 1
        (* Quote the actual P forest plus the prospective Boolean wrapper
           annotation before callbacks. Authentic profile roots supplement
           graph reachability. *)
        val future = future_type_forest initial
          [#node denial_view,node target,head] 1
        val _ = spend initial (length proofs)
        val headers = List.map (fn _ => Type.bool) proofs
        val policy = policies initial types headers ordinal future
          check_type
        val negative = G.application graph root (head,node target)
        val new_child = G.closure_root graph root negative
        val identity = G.plan_identity_closure_view_with_policy graph root
          (RP.from_int (#template_limit limits))
          {target = new_child,retain = [child initial,old_child],
           profiles = #profiles owner}
        val first = Thm.TRANS (#bridge original) (#bridge opened)
        val goal = Thm.TRANS first (theorem_of converted)
        val lifted = Thm.AP_TERM boolSyntax.negation goal
        val (left,right) = boolSyntax.dest_eq (Thm.concl lifted)
        (* Both outer constructors have the SAME admitted immediate child. *)
        val input_alignment = Thm.ALPHA (#original denied) left
        val output_alignment =
          Thm.ALPHA right (G.representative graph negative)
        val prefix = Thm.SYM (#bridge denied)
        val middle = Thm.TRANS input_alignment lifted
        val raw = Thm.TRANS prefix middle
        val theorem = Thm.TRANS raw output_alignment
        val target_view = G.execute_identity_closure_view identity
      in P.record_conversion_with_policy_profiles graph root
           {source = #node denied,source_view = denial_view,target = negative,
            target_view = target_view,theorem = theorem,
            template_limit = #template_limit (#policy_limits owner),
            check_type = policy,profiles = #profiles owner}
      end)) end
  end
  type policy_focus = NativePolicyTransport.focus
  type policy_conversion = NativePolicyTransport.conversion
  val start_goal_with_policy = NativePolicyTransport.start_goal
  val start_assumption_with_policy = NativePolicyTransport.start_assumption
  val description_with_policy_for = NativePolicyTransport.description_for
  val child_with_policy = NativePolicyTransport.child
  val application_children_with_policy =
    NativePolicyTransport.application_children
  val binder_body_with_policy = NativePolicyTransport.binder_body
  val adopt_beta_with_policy = NativePolicyTransport.adopt_beta
  val target_focus_with_policy = NativePolicyTransport.target_focus
  val endpoints_with_policy = NativePolicyTransport.endpoints
  val conversion_description_with_policy_for =
    NativePolicyTransport.conversion_description_for
  val source_conversion_with_policy = NativePolicyTransport.source_conversion
  type policy_application_plan = NativePolicyTransport.application_plan
  val compose_with_policy = NativePolicyTransport.compose
  val prepare_application_with_policy =
    NativePolicyTransport.prepare_application
  val execute_application_with_policy =
    NativePolicyTransport.execute_application
  val closed_fact_with_policy_for = NativePolicyTransport.closed_fact
  val denial_conversion_with_policy =
    NativePolicyTransport.denial_conversion
  (* Same native portfolios as ordinary publication; metric acquisition
     follows actual checked binder frames and authentic retained profiles. *)
  structure ScopedPolicyPublication =
  struct
    open NativePolicyTransport
  fun inventory focus roots =
    let val graph = #graph (owner_of focus)
        val maximum = max_limit (#limits (owner_of focus))
        val ceiling = IntInf.fromInt (#type_work_limit (#native_data (owner_of
          focus)))
        fun begin_root current =
          let
            val capture = G.prepare_scoped_profiled_metric graph (scope focus)
              {node = current,profiles = #profiles (owner_of focus)}
            val data = G.profiled_metric_data graph (scope focus) capture
            val _ = spend focus 2
          in if #raw data <= IntInf.fromInt maximum andalso
                #inc data <= IntInf.fromInt maximum then () else
              raise ERR "inventory" "cached syntax exceeds caps"
          end
        fun profile_data requester held =
          let val data = G.opaque_profile_data_with_policy graph requester held
          in {raw = #raw data,inc = #inc data,ann = #ann data,ty = #ty data,
              types = #types data} end
    in inventory_worker
         {graph = graph,ceiling = ceiling,spend = spend focus,
          scope = scope focus,begin_root = begin_root,
          profile_for = fn requester => fn current =>
            profile_for focus requester current,
          profile_data = profile_data,
          body_requester = fn _ => fn frame => frame,
          requester0 = fn frame => frame} roots
    end

  val future_type_forest = type_forest G.prepare_scoped_profiled_metric

  fun generated_equality converted {ordinal,check_type} =
    let val initial = initial_focus converted
        val target = target_focus converted
        val work = work_of initial val graph = #graph (owner_of initial)
    in W.with_step work (fn () =>
      let val (sizes,types) = inventory initial [node initial,node target]
          val (a,b) = case sizes of [a,b] => (a,b)
            | _ => raise ERR "closed_fact" "internal size portfolio"
          val equality = equation a b
          val _ = reserve_role (ClosedEquation b) initial ordinal equality
            [equality]
          (* The future P type-policy portfolio has at most every held
             unique annotation node plus the THREE new equality nodes.
             Inventory includes binder VARIABLE annotations too. Reserve
             this incidence ceiling before the FIRST supplied policy. *)
          val future_count = future_type_forest initial
            [node initial,node target] 3
          val policy = policies initial types
            [G.type_of graph (node initial)] ordinal future_count check_type
          val theorem = theorem_of converted
          val operator = Term.rator (Term.rator (Thm.concl theorem))
          val head = G.constant graph (scope initial) operator
          val partial =
            G.application graph (scope initial) (head,node initial)
          val equality_node =
            G.application graph (scope initial) (partial,node target)
      in P.record_generated_equality_with_policy_scoped_profiles graph
           (scope initial) {node = equality_node,theorem = theorem,
            template_limit = #template_limit (#policy_limits (owner_of
              initial)),
            check_type = policy,profiles = #profiles (owner_of initial)}
      end) end

  fun closed_fact converted request =
    let val saved = generated_equality converted request
        val initial = initial_focus converted
        val owner = owner_of initial
    in #fact (P.scoped_generated_equality_for (#graph owner) (scope initial)
      (#template_limit (#policy_limits owner)) saved) end
  end
  val closed_generated_equality_with_policy_for =
    ScopedPolicyPublication.generated_equality
  (* Actual canonical body equality; no import/reopening changes child IDs.
     All finite Lambda admission checks remain actual. *)
  structure CanonicalPolicyTransport =
  struct
    open NativePolicyTransport
  fun lift_lambda_canonical_admitted
      {parent,admission,body,record_ordinal,lift_ordinal,check_type} =
    protected (work_of parent) (fn () =>
    let val owner = owner_of parent
        val graph = #graph owner
        val request =
          {graph = graph,scope = scope parent,sources = #sources owner,
           work = #work owner}
        val d = Q.describe_with_policy_for request admission
        val expected_category = case provenance parent of
            OriginalOccurrence => Q.Original
          | OriginalDescendant => Q.Original
          | OriginalPositiveGoal => Q.Original
          | PositiveGoalDescendant => Q.Original
          | UnopenedPositiveGoal => Q.Original
          | UnopenedGoalDescendant => Q.Original
          | UnopenedOriginalOccurrence => Q.Original
          | UnopenedOriginalDescendant => Q.Original
          | ClosedAuxiliaryRoot => Q.Auxiliary
          | ClosedAuxiliaryDescendant => Q.Auxiliary
          | _ => Q.Generated
        (* Private lineage ordinal, not the public Source-index getter.
           -1 agrees with lower Goal DATA and confers no P.Source slot. *)
        val Focus {root_ordinal = held_ordinal,traversal,child,...} = parent
        val _ = if #node d = node parent andalso
            #category d = expected_category andalso
            #occurrence d = held_ordinal then () else
          raise ERR "lambda_admitted" "different parent admission provenance"
        val initial = initial_focus body
        val captured = G.binder_closure_data graph traversal
          (G.closure_child_binder graph traversal child)
        val _ = if node initial = #body captured andalso
            scope initial = #body_frame captured then () else
          raise ERR "lambda" "different owned body node/frame"
        val evidence = ScopedPolicyPublication.closed_fact body
          {ordinal = record_ordinal,check_type = check_type}
        val result = L.execute_canonical_with_policy
          (L.prepare_canonical_admitted_with_policy
            {graph = graph,scope = scope parent,
             sources = #sources owner,work = #work owner,
             ordinal = lift_ordinal,admission = admission,
             body_fact = evidence,native_contract = #native_contract owner,
             profiles = #profiles owner,check_type = check_type})
        val {target,theorem,...} = L.endpoints_canonical_with_policy_for
          {graph = graph,caller = scope parent,scope = scope parent,
           sources = #sources owner,work = #work owner} result
    in checked (parent,at_node parent target,theorem) end)

  end
  val lift_lambda_canonical_admitted_with_policy =
    CanonicalPolicyTransport.lift_lambda_canonical_admitted
  (* Adopt only the genuine profiled fixed-law programme result. The receipt
     supplies both endpoints and proof. *)
  fun adopt_profiled_carrier_with_policy focus receipt =
    W.with_step (NativePolicyTransport.work_of focus) (fn () =>
      let open NativePolicyTransport
          val {source,target,theorem} =
            C.endpoints_profiled_with_policy_for receipt
          val _ = if source = node focus then () else
            raise ERR "adopt_profiled_carrier_with_policy"
              "different actual carrier source"
      in checked (focus,at_node focus target,theorem) end)
  (* Preserve the actual signed private lineage, including selected auxiliary
     -2 through generated descendants. *)
  fun original_lineage_with_policy_for
      (NativePolicyTransport.Focus {root_ordinal,...}) = root_ordinal
  fun start_auxiliary_native_with_policy work
      {law,native_contract,profiles} =
    W.with_step work (fn () =>
      let val native = SmtReplayNativeContract.for_work native_contract
          val sources = W.original_sources work
          val graph = S.owning_graph sources val root = S.owning_scope sources
          val data = SmtLib_GraphSelectedAuxiliary.describe_with_policy_for law
          val opened = #opened data
          val current = #node opened
          val _ = W.spend_policy work 1
      in NativePolicyTransport.Focus
           {owner = {graph = graph,root = root,sources = sources,work = work,
              limits = #semantic_limits native,
              policy_limits = W.semantic_policy work,
              native_contract = native_contract,native_data = native,
              profiles = profiles},
            traversal = root,child = G.closure_root graph root current,
            node = current,original = #imported data,opened = opened,
            root_ordinal = ~2,provenance = ClosedAuxiliaryRoot,
            goal_unopened = false}
      end)

  (* This is an actual REFL on the genuine selected schema, not an
     identity assertion or a borrowed existing proof. Admit its complete
     realized input/equality/Type portfolio before policy or theorem mint. *)
  fun identity_auxiliary_with_policy_for focus {ordinal,check_type} =
    let open NativePolicyTransport
        val owner = owner_of focus val graph = #graph owner
    in W.with_step (#work owner) (fn () =>
       let val Focus {root_ordinal,...} = focus
           val _ = if provenance focus = ClosedAuxiliaryRoot andalso
               root_ordinal = ~2 then () else
             raise ERR "identity_auxiliary" "not a genuine auxiliary root"
           val limits = #limits owner
           val metadata = #template_limit (#policy_limits owner)
           val (values,types) =
             ScopedPolicyPublication.inventory focus [node focus]
           val input = case values of [value] => value | _ =>
             raise ERR "identity_auxiliary" "internal singleton portfolio"
           val equality = equation input input
           fun admit cap (value : footprint) =
             if #raw value <= IntInf.fromInt cap andalso
                 #inc value <= IntInf.fromInt cap then () else
               raise ERR "identity_auxiliary" "native schema exceeds cap"
           val _ = admit (#template_limit limits) input
           val _ = admit (#template_limit limits) equality
           val _ = admit (#output_limit limits) equality
           val _ = if RP.allows metadata (#raw equality) andalso
               RP.allows metadata (#inc equality) then () else
             raise ERR "identity_auxiliary" "metadata template exceeds cap"
           fun extent (value : footprint) =
             #raw value + #inc value + #ann value
           val amount = extent input + extent equality
           val _ = if ordinal >= 0 andalso amount > 0 andalso
               amount <= IntInf.fromInt
                 (#type_work_limit (#native_data owner))
               then () else raise ERR "identity_auxiliary"
                 "native Type portfolio exceeds caller cap"
           val token = W.reserve_policy (#work owner)
             {role = W.LocalCarrier,ordinal = ordinal,amount = amount}
           val _ = W.consume_policy (#work owner) token amount
           val _ = policies focus types
             [G.type_of graph (node focus)] ordinal 0 check_type
           val theorem = Thm.REFL (G.representative graph (node focus))
       in checked (focus,focus,theorem) end) end
  structure PolicyTransportCore = SmtReplayOwnedLargeProofCore
  (* The opaque result supplies its own proof/endpoints; no theorem/node
     pair is adopted. *)
  fun adopt_core_with_policy_for focus receipt =
    let val work = NativePolicyTransport.work_of focus
    in W.with_step work (fn () =>
       let val data =
             PolicyTransportCore.conversion_description_with_policy_for
               work receipt
           val _ = if #scope data = NativePolicyTransport.scope focus andalso
               #source data = NativePolicyTransport.node focus
             then () else raise ERR "adopt_core_with_policy_for"
               "different actual Core source/frame"
           val theorem = PolicyTransportCore.theorem_with_policy_for
             work receipt
       in NativePolicyTransport.checked (focus,
            NativePolicyTransport.at_node focus (#target data),theorem)
       end) end

  (* Actual token projection, used by genuine typed receivers. It grants
     no native operation, new ordinal, or Work credit. *)
  fun native_contract_conversion_with_policy_for
      (NativePolicyTransport.Conversion {initial,...}) =
    #native_contract (NativePolicyTransport.owner_of initial)
  (* Borrow the exact original/view ports of an ORIGINAL root focus. This
     does not assert an opened view for NONE, nor admit a native operation. *)
  fun root_sources_with_policy_for focus =
    let val NativePolicyTransport.Focus
          {owner,original,opened,provenance,goal_unopened,...} = focus
    in NativePolicyTransport.protected (#work owner) (fn () =>
         case provenance of
           OriginalOccurrence => ()
         | OriginalPositiveGoal => ()
         | UnopenedPositiveGoal => ()
         | UnopenedOriginalOccurrence => ()
         | _ => raise ERR "root_sources_with_policy_for"
             "expected actual original root focus");
       {original = original,view = if goal_unopened then NONE else SOME opened}
    end

end
