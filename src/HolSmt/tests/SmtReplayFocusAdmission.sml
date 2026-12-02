structure SmtReplayFocusAdmission :> SmtReplayFocusAdmission =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure P = SmtReplayProof
  structure V = SmtLib_GraphSourcePortfolio
  val _ = SmtReplayProof.closed_node
  val _ = SmtReplayInvocationWork.original_sources
  val _ = SmtReplaySource.goal_source
  val _ = SmtLib_GraphNumericRuleMatch.instance_condition_for
  val ERR = Feedback.mk_HOL_ERR "SmtReplayFocusAdmission"
  datatype category = Original | Generated | Auxiliary
  type expected =
    {graph : G.graph,scope : G.scope,sources : S.sources,work : W.portfolio}
  type owner = {graph : G.graph,work : W.portfolio,limits : W.limits}
  datatype focus = Focus of
    {owner : owner,traversal : G.scope,caller : G.scope,
     child : G.closure_child,node : G.node,category : category,
     (* Private provenance-only Original flag; not caller supplied. *)
     occurrence : int,goal : bool,compact : bool}
  fun protect work operation =
    operation () handle primary => (W.close work;raise primary)
  fun owner_of (Focus {owner,...}) = owner
  fun work_of focus = #work (owner_of focus)
  fun cap ({limits,...} : owner) Original = #input_limit limits
    | cap {limits,...} Generated = #output_limit limits
    | cap {limits,...} Auxiliary = #template_limit limits
  (* The category cap is checked once, when the focus is made. *)
  fun admit (focus as Focus
      {owner = owner as {graph,work,...},node,category,goal,compact,...}) =
    protect work (fn () =>
      (if compact orelse (goal andalso category = Original) then () else
       List.app (fn metric =>
         case G.unfolded_nodes graph metric (cap owner category) node of
             SOME n => if n <= cap owner category then () else
               raise ERR "admit" "focus exceeds original category cap"
           | NONE => raise ERR "admit" "focus lacks complete cached metric")
         [G.RawNodes,G.BinderInclusiveNodes];
       focus))
  fun describe_for _ (Focus {owner,node,child,category,occurrence,...}) =
    {node = node,child = child,category = category,
     source_limit = cap owner category,occurrence = occurrence}
  fun spend focus amount = W.spend (work_of focus) amount
  fun new_owner work =
    let val sources = W.original_sources work
        val graph = S.owning_graph sources
    in ({graph = graph,work = work,limits = W.semantic_limits work} : owner,
        graph,S.owning_scope sources,sources) end

  fun initial work {occurrence,view} = W.with_step work (fn () =>
    let val (owner,graph,root,sources) = new_owner work
        val _ = if occurrence >= 0 then () else
          raise ERR "initial" "negative original occurrence"
        fun select [] _ = raise ERR "initial" "absent original occurrence"
          | select (_::rest) i =
              (W.spend work 1;if i = 0 then () else select rest (i-1))
        val _ = select (S.reconciliation_sources sources) occurrence
        val node = #node view
        val child = G.closure_root graph root node
        val _ = W.spend work 1
    in admit (Focus
         {owner = owner,traversal = root,caller = root,child = child,
          node = node,category = Original,occurrence = occurrence,
          goal = false,compact = false})
    end)

  (* This path does NOT claim an opened recipe when NONE is supplied.
     Original positive DAGs/residues are provenance DATA; only applicable
     operation producers admit their local realized syntax. *)
  fun initial_goal work {view} = W.with_step work (fn () =>
    let val (owner,graph,root,sources) = new_owner work
        val node = case view of NONE => #node (S.goal_source sources)
          | SOME opened => #node opened
        val child = G.closure_root graph root node
        val _ = W.spend work 1
    in admit (Focus
         {owner = owner,traversal = root,caller = root,child = child,
          node = node,category = Original,occurrence = ~1,goal = true,
          compact = false})
    end)

  (* A genuine ordered assumption, not the denial or a caller category.
     NONE retains original import DATA only; SOME is its registered view.
     Applicable local producers admit syntax. No whole-assumption bound. *)
  fun initial_assumption work {occurrence,view} =
    W.with_step work (fn () =>
    let val (owner,graph,root,sources) = new_owner work
        val _ = if occurrence >= 1 then () else
          raise ERR "initial_assumption" "not an original assumption index"
        fun select [] _ = raise ERR "initial_assumption"
              "absent original assumption"
          | select (source::rest) i =
              (W.spend work 1;if i = 0 then source else select rest (i-1))
        val original = select (S.reconciliation_sources sources) occurrence
        val current = case view of NONE => #node original
          | SOME opened => #node opened
        val child = G.closure_root graph root current
        val _ = W.spend work 1
    in admit (Focus
         {owner = owner,traversal = root,caller = root,child = child,
          node = current,category = Original,occurrence = occurrence,
          goal = true,compact = false})
    end)

  (* Private genuine fixed-selector provenance, never a caller cap or
     ordinary Source ordinal. Actual recording template is retained. *)
  fun initial_condition work {instance,index} = W.with_step work (fn () =>
    let val (owner,_,_,_) = new_owner work
        val data = SmtLib_GraphNumericRuleMatch.instance_condition_for
          work instance index
        val traversal = #traversal data
        val _ = W.spend work 1
    in admit (Focus
         {owner = owner,traversal = traversal,caller = traversal,
          child = #child data,node = #node data,category = Generated,
          occurrence = ~3,goal = false,compact = false})
    end)

  fun initial_auxiliary work {law} = W.with_step work (fn () =>
    let val (owner,graph,root,_) = new_owner work
        val data = SmtLib_GraphSelectedAuxiliary.describe_for law
        val current = #node (#opened data)
        val child = G.closure_root graph root current
        val _ = W.spend work 1
    in admit (Focus
         {owner = owner,traversal = root,caller = root,child = child,
          node = current,category = Auxiliary,occurrence = ~2,goal = false,
          compact = false})
    end)

  (* Normalize to the actual traversal frame but retain BOTH the incoming
     canonical handle path and its original caller; no raw child guess. *)
  fun descend (parent as Focus {owner,category,occurrence,goal,compact,...})
      traversal incoming_caller incoming result_category =
    let val graph = #graph owner
        val _ = spend parent 1
        val node = G.closure_child_node graph incoming_caller incoming
        val child = G.closure_root graph traversal node
        val _ = spend parent 1
    in admit (Focus
         {owner = owner,traversal = traversal,caller = traversal,
          child = child,node = node,category = result_category,
          occurrence = occurrence,goal = goal,compact = compact})
    end
  fun application_children ({work,...} : expected)
      (parent as Focus {owner,caller,child,traversal,category,...}) =
    protect work (fn () => W.with_step work (fn () =>
      let val graph = #graph owner val _ = spend parent 1
          val (left,right) = G.closure_application_children graph caller child
      in (descend parent traversal caller left category,
          descend parent traversal caller right category)
      end))
  fun binder_body ({work,...} : expected)
      (parent as Focus {owner,caller,child,category,...}) =
    protect work (fn () => W.with_step work (fn () =>
      let val graph = #graph owner val _ = spend parent 1
          val closure = G.closure_child_binder graph caller child
          val data = G.binder_closure_data graph caller closure
          val body = G.binder_closure_body graph caller closure
      in descend parent (#body_frame data) caller body category end))

  val eq_id = #Name (Term.dest_thy_constid boolSyntax.equality)
  fun equality_sides focus node =
    let val graph = #graph (owner_of focus)
        fun view n = (spend focus 1;G.view graph n)
        val (partial,right) = case view node of G.Application pair => pair
          | _ => raise ERR "generated" "evidence is not an equality"
        val (head,left) = case view partial of G.Application pair => pair
          | _ => raise ERR "generated" "evidence is not an equality spine"
        val id = case view head of G.Constant id => id
          | _ => raise ERR "generated" "evidence has no equality constructor"
        fun text {Thy,Name} =
          IntInf.fromInt (String.size Thy) + IntInf.fromInt (String.size Name)
        val _ = spend focus 1
        val amount = 1 + text (KernelSig.name_of_id id) +
          text (KernelSig.name_of_id eq_id)
        val _ = if amount <= IntInf.fromInt (W.work_limit (work_of focus))
            then spend focus (IntInf.toInt amount) else
          raise ERR "generated" "equality identity work exceeds original cap"
        val _ = if KernelSig.id_compare (id,eq_id) = EQUAL then () else
          raise ERR "generated" "not the actual equality constructor"
    in (left,right) end
  fun generated ({work,...} : expected)
      (parent as Focus {owner,node,traversal,...}) fact =
    protect work (fn () => W.with_step work (fn () =>
      let val graph = #graph owner
          val _ = spend parent 1
          val (left,right) = equality_sides parent (P.closed_node fact)
          val _ = if left = node then () else
            raise ERR "generated" "evidence source is not this exact focus"
          val incoming = G.closure_root graph traversal right
      in descend parent traversal traversal incoming Generated end))
  fun generated_compact ({work,...} : expected)
      (parent as Focus {owner,node,traversal,occurrence,goal,...}) receipt =
    protect work (fn () => W.with_step work (fn () =>
      let
        val data =
          SmtReplayOwnedLargeProofCore.conversion_description_for receipt
        val _ = if #source data = node then () else
          raise ERR "generated_compact" "compact source is not this focus"
        val _ = spend parent 1
        val incoming = G.closure_root (#graph owner) traversal (#target data)
      in admit (Focus {owner = owner,traversal = traversal,
          caller = traversal,child = incoming,node = #target data,
          category = Generated,occurrence = occurrence,goal = goal,
          compact = true})
      end))

  structure RP = SmtReplayResourcePolicy
  type pf_owner =
    {graph : G.graph,work : W.portfolio,limits : RP.semantic_policy}
  datatype current_query_position = CurrentGoal
    | CurrentAssumption of IntInf.int
  datatype pf_metric = PlainMetric | ScopedMetric of
    {capture:G.profiled_metric,profiles:G.policy_opaque_profile list}
    | CurrentQueryMetric
  datatype policy_focus = PolicyFocus of
    {pf_owner : pf_owner,traversal : G.scope,caller : G.scope,
     child : G.closure_child,node : G.node,category : category,
     (* Private provenance-only Original flag; not caller supplied. *)
     occurrence : IntInf.int,goal : bool,compact : bool,metric : pf_metric}
  fun pf_owner_of (PolicyFocus {pf_owner,...}) = pf_owner
  fun pf_work item = #work (pf_owner_of item)
  fun pf_cap ({limits,...} : pf_owner) Original = #input_limit limits
    | pf_cap {limits,...} Generated = #output_limit limits
    | pf_cap {limits,...} Auxiliary = #template_limit limits
  (* The category cap is checked once, when the focus is made. *)
  fun pf_admit (item as PolicyFocus
      {pf_owner = pf_owner as {graph,work,...},traversal,node,category,goal,
       compact,metric,...}) =
    protect work (fn () =>
      ((if compact orelse (goal andalso category = Original) then () else
        case metric of ScopedMetric {capture,...} =>
          let val data=G.profiled_metric_data graph traversal capture
              val maximum=pf_cap pf_owner category
          in if RP.allows maximum (#raw data)
              andalso RP.allows maximum (#inc data) then () else
            raise ERR "pf_admit" "excessive scoped metric"
          end
        | CurrentQueryMetric => ()
        | PlainMetric => List.app (fn metric =>
          case G.unfolded_nodes_with_policy graph metric (pf_cap pf_owner
            category) node of
              SOME n => if RP.allows (pf_cap pf_owner category) n then ()
                else raise ERR "pf_admit" "focus exceeds original category cap"
            | NONE => raise ERR "pf_admit"
              "focus lacks complete cached metric")
          [G.RawNodes,G.BinderInclusiveNodes]);
       item))
  fun describe_with_policy_for _ (PolicyFocus
      {pf_owner,node,child,category,occurrence,...}) =
    {node = node,child = child,category = category,
     source_limit = pf_cap pf_owner category,occurrence = occurrence}
  fun pf_spend item amount = W.spend_policy (pf_work item) amount
  fun new_pf_owner work =
    let val sources = W.original_sources work
        val graph = S.owning_graph sources
    in ({graph = graph,work = work,limits = W.semantic_policy work}
          : pf_owner,graph,S.owning_scope sources,sources) end

  fun initial_with_policy work {occurrence,view} = W.with_step work (fn () =>
    let val (pf_owner,graph,root,sources) = new_pf_owner work
        val _ = if occurrence >= 0 then () else
          raise ERR "initial_with_policy" "negative original occurrence"
        fun select [] _ = raise ERR "initial_with_policy"
          "absent original occurrence"
          | select (_::rest) i =
              (W.spend_policy work 1;if i = 0 then () else select rest
                (i-1))
        val _ = select (S.reconciliation_sources sources) occurrence
        val node = #node view
        val child = G.closure_root graph root node
        val _ = W.spend_policy work 1
    in pf_admit (PolicyFocus
         {pf_owner = pf_owner,traversal = root,caller = root,child = child,
          node = node,category = Original,occurrence = occurrence,
          goal = false,compact = false,metric = PlainMetric})
    end)

  (* This path does NOT claim an opened recipe when NONE is supplied.
     Original positive DAGs/residues are provenance DATA; only applicable
     operation producers admit their local realized syntax. *)
  fun initial_goal_with_policy work {view} = W.with_step work (fn () =>
    let val (pf_owner,graph,root,sources) = new_pf_owner work
        val node = case view of NONE => #node (S.goal_source sources)
          | SOME opened => #node opened
        val child = G.closure_root graph root node
        val _ = W.spend_policy work 1
    in pf_admit (PolicyFocus
         {pf_owner = pf_owner,traversal = root,caller = root,child = child,
          node = node,category = Original,occurrence = ~1,goal = true,
          compact = false,metric = PlainMetric})
    end)

  (* A genuine ordered assumption, not the denial or a caller category.
     NONE retains original import DATA only; SOME is its registered view.
     Applicable local producers admit syntax. No whole-assumption bound. *)
  fun initial_assumption_with_policy work {occurrence,view} =
    W.with_step work (fn () =>
    let val (pf_owner,graph,root,sources) = new_pf_owner work
        val _ = if occurrence >= 1 then () else
          raise ERR "initial_assumption_with_policy"
            "not an original assumption index"
        fun select [] _ = raise ERR "initial_assumption_with_policy"
              "absent original assumption"
          | select (source::rest) i =
              (W.spend_policy work 1;if i = 0 then source else select rest
                (i-1))
        val original = select (S.reconciliation_sources sources) occurrence
        val current = case view of NONE => #node original
          | SOME opened => #node opened
        val child = G.closure_root graph root current
        val _ = W.spend_policy work 1
    in pf_admit (PolicyFocus
         {pf_owner = pf_owner,traversal = root,caller = root,child = child,
          node = current,category = Original,occurrence = occurrence,
          goal = true,compact = false,metric = PlainMetric})
    end)

  (* Normalize to the actual traversal frame but retain BOTH the incoming
     canonical handle path and its original caller; no raw child guess. *)
  fun pf_descend_metric (parent as PolicyFocus
    {pf_owner,category,occurrence,goal,compact,...})
      traversal incoming_caller incoming result_category metric =
    let val graph = #graph pf_owner
        val _ = pf_spend parent 1
        val node = G.closure_child_node graph incoming_caller incoming
        val child = G.closure_root graph traversal node
        val _ = pf_spend parent 1
    in pf_admit (PolicyFocus
         {pf_owner = pf_owner,traversal = traversal,caller = traversal,
          child = child,node = node,category = result_category,
          occurrence = occurrence,goal = goal,compact = compact,
          metric = metric})
    end
  (* Child captures use the actual checked closure frame. A root metric
     never supplies authority for another node or body frame. *)
  fun pf_descend (parent as PolicyFocus {metric,...})
      traversal incoming_caller incoming result_category =
    let val graph= #graph (pf_owner_of parent)
        val child_metric=case metric of PlainMetric=>PlainMetric
          | CurrentQueryMetric=>CurrentQueryMetric
          | ScopedMetric {profiles,...}=>
              let val node=G.closure_child_node graph incoming_caller incoming
                  val _=pf_spend parent 1
                  val capture=G.prepare_scoped_profiled_metric graph traversal
                    {node=node,profiles=profiles}
              in ScopedMetric {capture=capture,profiles=profiles} end
    in pf_descend_metric parent traversal incoming_caller incoming
      result_category child_metric end
  fun application_children_with_policy ({work,...} : expected)
      (parent as PolicyFocus {pf_owner,caller,child,traversal,category,...}) =
    protect work (fn () => W.with_step work (fn () =>
      let val graph = #graph pf_owner val _ = pf_spend parent 1
          val (left,right) = G.closure_application_children graph caller child
      in (pf_descend parent traversal caller left category,
          pf_descend parent traversal caller right category)
      end))
  fun binder_body_with_policy ({work,...} : expected)
      (parent as PolicyFocus {pf_owner,caller,child,category,...}) =
    protect work (fn () => W.with_step work (fn () =>
      let val graph = #graph pf_owner val _ = pf_spend parent 1
          val closure = G.closure_child_binder graph caller child
          val data = G.binder_closure_data graph caller closure
          val body = G.binder_closure_body graph caller closure
      in pf_descend parent (#body_frame data) caller body category end))

  val pf_eq_id = #Name (Term.dest_thy_constid boolSyntax.equality)
  fun pf_equality_sides item node =
    let val graph = #graph (pf_owner_of item)
        fun view n = (pf_spend item 1;G.view graph n)
        val (partial,right) = case view node of G.Application pair => pair
          | _ => raise ERR "generated_with_policy"
            "evidence is not an equality"
        val (head,left) = case view partial of G.Application pair => pair
          | _ => raise ERR "generated_with_policy"
            "evidence is not an equality spine"
        val id = case view head of G.Constant id => id
          | _ => raise ERR "generated_with_policy"
            "evidence has no equality constructor"
        fun text {Thy,Name} =
          IntInf.fromInt (String.size Thy) + IntInf.fromInt (String.size Name)
        val _ = pf_spend item 1
        val amount = 1 + text (KernelSig.name_of_id id) +
          text (KernelSig.name_of_id pf_eq_id)
        val _ = if RP.allows (W.remaining_policy (pf_work item)) amount
            then pf_spend item amount else
          raise ERR "generated_with_policy"
            "equality identity work exceeds original cap"
        val _ = if KernelSig.id_compare (id,pf_eq_id) = EQUAL then () else
          raise ERR "generated_with_policy"
            "not the actual equality constructor"
    in (left,right) end
  fun generated_with_policy ({work,...} : expected)
      (parent as PolicyFocus {pf_owner,node,traversal,...}) fact =
    protect work (fn () => W.with_step work (fn () =>
      let val graph = #graph pf_owner
          val _ = pf_spend parent 1
          val (left,right) = pf_equality_sides parent (P.closed_node fact)
          val _ = if left = node then () else
            raise ERR "generated_with_policy"
              "evidence source is not this exact focus"
          val incoming = G.closure_root graph traversal right
      in pf_descend parent traversal traversal incoming Generated end))
  (* A genuine lazy fixed-law owner is the producer, not caller theorem or
     arbitrary node DATA. Fill its cache outside our own Work action. *)
  fun initial_law_with_policy work {owner,natural,universal} =
    protect work (fn () =>
    let
      val fact = SmtLib_CarrierLaws.get_with_policy owner
        {natural=natural,universal=universal}
    in W.with_step work (fn () =>
      let val (pf_owner,graph,root,_) = new_pf_owner work
          val current = P.closed_node fact
          val child = G.closure_root graph root current
          val _ = W.spend_policy work 1
      in pf_admit (PolicyFocus
           {pf_owner=pf_owner,traversal=root,caller=root,child=child,
            node=current,category=Auxiliary,occurrence= ~2,goal=false,
            compact=false,metric=PlainMetric})
      end)
    end)

  (* Only a receipt from the selected law's actual policy producer; no old
     finite receipt cast and no theorem/node tuple supplied by the caller. *)
  fun initial_auxiliary_with_policy work {law} = W.with_step work (fn () =>
    let val (pf_owner,graph,root,_) = new_pf_owner work
        val data=SmtLib_GraphSelectedAuxiliary.describe_with_policy_for law
        val current= #node (#opened data)
        val child=G.closure_root graph root current
        val _=W.spend_policy work 1
    in pf_admit (PolicyFocus
         {pf_owner=pf_owner,traversal=root,caller=root,child=child,
          node=current,category=Auxiliary,occurrence= ~2,goal=false,
          compact=false,metric=PlainMetric})
    end)

  (* Only the actual policy matcher instance can supply a generated
     antecedent. Neither a raw theorem nor an old finite instance is cast. *)
  fun initial_condition_with_policy work {instance,index} =
    W.with_step work (fn () =>
    let val (pf_owner,_,_,_) = new_pf_owner work
        val data=
          SmtLib_GraphNumericRuleMatch.instance_condition_with_policy_for
            work instance index
        val traversal= #traversal data
        val _=W.spend_policy work 1
    in pf_admit (PolicyFocus
         {pf_owner=pf_owner,traversal=traversal,caller=traversal,
          child= #child data,node= #node data,category=Generated,
          occurrence= ~3,goal=false,compact=false,metric=PlainMetric})
    end)

  (* Only P's genuine same-production fact/RHS join supplies this
     evidence. *)
  fun generated_scoped_with_policy ({work,...} : expected)
      (parent as PolicyFocus {pf_owner,node,traversal,...}) saved =
    protect work (fn()=> W.with_step work (fn()=>
      let val graph= #graph pf_owner
          val maximum= #template_limit (#limits pf_owner)
          val _=pf_spend parent 1
          val data=P.scoped_generated_equality_for graph traversal maximum
            saved
          val(left,right)=pf_equality_sides parent (P.closed_node (#fact data))
          val _=if left=node andalso left= #source data andalso
              right= #target data then () else
            raise ERR "generated_scoped_with_policy"
              "different actual equality source or target"
          val incoming=G.closure_root graph traversal right
      in pf_descend_metric parent traversal traversal incoming
        Generated (ScopedMetric
          {capture= #metric data,profiles= #profiles data}) end))

  (* This exact projection defers size admission; it does not claim
     compact-constructor provenance or a whole-query native bound.
     Every native consumer must quote its actual operands using the existing
     Generated/output contract, including bodies and surviving hypotheses. *)
  fun current_query_with_policy work validation position =
    protect work (fn()=>
    let
      val current=V.current_facts_with_policy_for work validation
      val (pf_owner,graph,root,_)=new_pf_owner work
      val (node,occurrence,goal)=case position of
          CurrentGoal=>(#goal current,~1,true)
        | CurrentAssumption index=>
          let
            val _=if index>=0 then () else
              raise ERR "current_query_with_policy"
                "negative current assumption occurrence"
            fun seek [] _=raise ERR "current_query_with_policy"
                  "current assumption occurrence absent"
              | seek (fact::rest) remaining=
                (W.spend_policy work 1;
                 if remaining=0 then fact else seek rest (remaining-1))
            val fact=seek (#assumptions current) index
          in (V.endpoint fact,index,false) end
      val child=G.closure_root graph root node
      val _=W.spend_policy work 1
    in pf_admit (PolicyFocus
        {pf_owner=pf_owner,traversal=root,caller=root,child=child,node=node,
         category=Generated,occurrence=occurrence,goal=goal,compact=false,
         metric=CurrentQueryMetric})
    end)
end
