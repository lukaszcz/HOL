(* Source proposal: explicitly chosen original int-bag occurrences only. *)
structure SmtLib_GraphIntBagPortfolio :> SmtLib_GraphIntBagPortfolio =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure P = SmtReplayProof
  structure F = SmtLib_GraphSourcePortfolio
  structure GP = SmtLib_GraphPreprocess
  structure B = SmtLib_GraphIntBagCarrier
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphIntBagPortfolio"
  type choice = {view : G.source,law : P.closed_fact}
  fun prepare graph scope sources
      {admission : SmtReplayBinder.admission,template_limit,assumptions,
       goal,scope_opened} =
    let
      val originals = S.assumption_nodes sources
      val length = List.length originals
      val _ = if template_limit > 0 andalso
          length < template_limit then () else
        raise ERR "prepare" "original occurrence portfolio exceeds cap"
      (* All supplied indices and choices are checked before conversion,
         including duplicate and unused caller rows. No ID-only lookup. *)
      val chosen = ref (Redblackmap.mkDict Int.compare)
      val selections = ref (Redblackmap.mkDict Int.compare :
        (int,G.node * choice) Redblackmap.dict)
      fun same_choice ({view = left,law = a} : choice)
          ({view = right,law = b} : choice) =
        #node left = #node right andalso
        Portable.pointer_eq (#original left,#original right) andalso
        Portable.pointer_eq (#bridge left,#bridge right) andalso
        Portable.pointer_eq (a,b)
      fun register node choice =
        case Redblackmap.peek (!selections,G.node_id node) of
           NONE => selections := Redblackmap.insert
             (!selections,G.node_id node,(node,choice))
         | SOME (held,old) =>
             if held = node andalso same_choice old choice then () else
               raise ERR "prepare" "conflicting same-source conversion choice"
      val remaining = ref (template_limit-length-1)
      val _ = List.app (fn (index,{view,law} : choice) =>
        (if !remaining > 0 then remaining := !remaining-1 else
           raise ERR "prepare" "choice incidences exceed original cap";
         if index >= 0 andalso index < length andalso
             not (Redblackmap.inDomain (!chosen,index)) then () else
           raise ERR "prepare" "duplicate or foreign occurrence index";
         register (List.nth (originals,index)) {view = view,law = law};
         chosen := Redblackmap.insert (!chosen,index,{view = view,law = law})))
        assumptions
      val denied = S.denied_goal_node sources
      val goal_node = case G.view graph denied of
          G.Application (_,node) => node
        | _ => raise ERR "prepare" "original denial is not negation"
      val _ = case goal of NONE => () | SOME choice => register goal_node choice
      type result = {source : G.node,target : G.node,theorem : Thm.thm}
      val converted =
        ref (Redblackmap.mkDict Int.compare : (int,result) Redblackmap.dict)
      fun convert node ({view,law} : choice) =
        case Redblackmap.peek (!converted,G.node_id node) of
          SOME result => result
        | NONE =>
            let val result = SmtLib_GraphIntBagCarrier.convert
                  {graph = graph,scope = scope,original = node,view = view,
                   law = law,admission = admission,
                   template_limit = template_limit,
                   scope_opened = scope_opened}
                val _ = converted :=
                  Redblackmap.insert (!converted,G.node_id node,result)
            in result end
      fun record node view target theorem =
        let val target_view = G.record_opened_view graph scope
              template_limit target
        in P.record_conversion graph scope
          {source = node,source_view = view,target = target,
           target_view = target_view,theorem = theorem,
           template_limit = template_limit,
           check_type = #check_type admission}
        end
      fun assertion (index,node) =
        let val fact = F.original sources index
        in case Redblackmap.peek (!chosen,index) of NONE => fact
          | SOME (choice as {view,...}) =>
              let val result = convert node choice
                  val plan = record node view (#target result) (#theorem result)
              in F.binder_transport plan fact end end
      val facts = List.map assertion (ListPair.zip
        (List.tabulate (length,Lib.I),originals))
      val denied_fact = F.original sources length
      val (processed_goal,denied_fact) = case goal of
          NONE => (goal_node,denied_fact)
        | SOME choice =>
            let val result = convert goal_node choice
                val negative = G.constant graph scope boolSyntax.negation
                val target = G.application graph scope
                  (negative,#target result)
                (* The sole AP_TERM sees the already bounded whole local
                   conversion; source syntax discovery remains prerequisite. *)
                val denied_view = G.record_opened_view graph scope
                  template_limit denied
                val target_view = G.record_opened_view graph scope
                  template_limit target
                (* Admit BOTH actual endpoint syntax envelopes before AP_TERM
                   or aconv/ALPHA, even though original cached metrics may
                   remain opaque/unknown. No caller semantic view is used. *)
                val _ = List.app (fn metric =>
                  let val available = ref (template_limit-3)
                  in List.app (fn node =>
                    case G.unfolded_nodes graph metric template_limit node of
                      SOME count => if count <= !available then
                          available := !available-count else
                        raise ERR "prepare" "denial conversion exceeds cap"
                    | NONE => raise ERR "prepare" "unknown denial syntax")
                    [#node denied_view,#node target_view] end)
                  [G.RawNodes,G.BinderInclusiveNodes]
                val eq = Thm.AP_TERM boolSyntax.negation (#theorem result)
                val (left,right) = boolSyntax.dest_eq (Thm.concl eq)
                val eq = Thm.TRANS
                  (Thm.ALPHA (G.representative graph denied) left)
                  (Thm.TRANS eq
                    (Thm.ALPHA right (G.representative graph target)))
                val plan = record denied denied_view target eq
            in (#target result,F.binder_transport plan denied_fact)
            end
      val portfolio = F.validate graph sources
        {assumptions = facts,goal = processed_goal,denied = denied_fact,
         template_limit = template_limit}
    in GP.from_portfolio portfolio end
end
