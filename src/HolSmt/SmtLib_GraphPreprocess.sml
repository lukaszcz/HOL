(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtLib_GraphPreprocess :> SmtLib_GraphPreprocess =
struct
  open SmtReplayGraph SmtReplayProof SmtReplaySource SmtReplayCanonGraph
  structure G = SmtReplayGraph
  structure P = SmtReplayProof
  structure S = SmtReplaySource
  structure C = SmtReplayCanonGraph
  structure V = SmtLib_GraphSourcePortfolio
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphPreprocess"
  datatype validation = Validation of
    {graph : G.graph, sources : S.sources,
     assumptions : C.graph_conversion list,
     goal : C.graph_conversion, denied : G.node, roots : G.node list}
    | Portfolio of V.validation
  val from_portfolio = Portfolio
  fun original_sources (Portfolio value) = V.original_sources value
    | original_sources (Validation {sources,...}) = sources
  fun processed_assumptions (Portfolio value) =
      V.processed_assumptions value
    | processed_assumptions (Validation {assumptions,...}) =
      List.map C.graph_result assumptions
  fun processed_denied_goal (Portfolio value) = V.processed_denied_goal value
    | processed_denied_goal (Validation {denied,...}) = denied
  fun processed_goal (Portfolio value) = V.processed_goal value
    | processed_goal (Validation {graph,assumptions,goal,...}) =
    (List.map (G.representative graph o C.graph_result) assumptions,
     G.representative graph (C.graph_result goal))
  fun source_nodes validation =
    let val sources = original_sources validation in
      S.assumption_nodes sources @ [S.denied_goal_node sources] end

  fun roots (Portfolio value) = V.roots value
    | roots (Validation {roots,...}) = roots

  fun template_limit (Portfolio value) = SOME (V.template_limit value)
    | template_limit (Validation _) = NONE
  fun conversions (Portfolio value) = V.conversions value
    | conversions (Validation _) = []
  fun closed_facts (Portfolio value) = V.closed_facts value
    | closed_facts (Validation _) = []

  fun discover_from_sources graph scope sources
      {import_limit,revisit,check_type,conversion} =
    let
      val original_goal = #node (G.import graph scope import_limit
        (S.canonical_goal sources))
      val original_assumptions = S.assumption_nodes sources
      val original_denied = S.denied_goal_node sources
      val admitted = ref (Redblackset.empty Int.compare)
      fun admit node =
        let val id = G.type_id graph node in
          if Redblackset.member (!admitted,id) then () else
            (check_type (G.type_of graph node);
             admitted := Redblackset.add (!admitted,id)) end
      val _ = List.app admit (G.block_reachable graph
        (original_goal :: original_denied :: original_assumptions))
      fun propose node = (admit node;conversion node)
      val assumptions = List.map
        (C.graph_conversion graph scope revisit propose) original_assumptions
      val goal = C.graph_conversion graph scope revisit propose original_goal
      val operator = G.constant graph scope
        (Term.rator (boolSyntax.mk_neg boolSyntax.T))
      val denied = G.application graph scope (operator,C.graph_result goal)
      val roots = original_denied :: denied ::
        List.concat (List.map C.graph_roots (goal :: assumptions))
      val _ = List.app admit (G.block_reachable graph roots)
    in Validation {graph = graph,sources = sources,
      assumptions = assumptions,goal = goal,denied = denied,roots = roots} end

  fun assembler (Portfolio value) block = V.assembler value block
    | assembler
      (validation as Validation {graph,sources,assumptions,goal,denied,...})
      block =
    let
      (* The original occurrences are the block's Source prefix. *)
      val originals = source_nodes validation
      fun remember_first (table,node,value) =
        let val id = G.node_id node
        in case Redblackmap.peek (table,id) of
            SOME _ => table
          | NONE => Redblackmap.insert (table,id,value)
        end
      val indices = Susp.delay (fn () => #2 (List.foldl
        (fn (node,(index,table)) =>
          (index+1,remember_first (table,node,index)))
        (0,Redblackmap.mkDict Int.compare) originals))
      fun index node = case Redblackmap.peek
          (Susp.force indices,G.node_id node) of
          SOME index => index
        | NONE => raise ERR "assembler" "original source is absent from block"
      fun source node = P.source block (index node)
      fun equality conversion =
        P.compose block
          (fn [equality,bridge] => Thm.EQ_MP bridge equality
            | _ => raise Fail "preprocessing equality constructor")
          [C.graph_assemble graph block conversion,
           P.constructor block (C.graph_equality conversion)]
      fun assumption conversion =
        if C.graph_source conversion = C.graph_result conversion then
          source (C.graph_source conversion)
        else P.compose block
          (fn [equality,fact] => Thm.EQ_MP equality fact
            | _ => raise Fail "preprocessing source transport")
          [equality conversion,source (C.graph_source conversion)]
      fun denied_goal () =
        let val original = S.denied_goal_node sources in
          if original = denied then source original
          else P.compose block
            (fn [equality,fact,old_bridge,new_bridge] =>
              let
                val operator = Term.rator
                  (boolSyntax.mk_neg (P.name block (C.graph_source goal)))
                val negative = Thm.AP_TERM operator equality
                val fact = Thm.EQ_MP old_bridge fact
              in Thm.EQ_MP (Thm.SYM new_bridge)
                (Thm.EQ_MP negative fact) end
              | _ => raise Fail "preprocessing denied-goal transport")
            [equality goal,source original,P.constructor block original,
             P.constructor block denied]
        end
      (* Preserve the first conversion for a shared result. *)
      val conversions = Susp.delay (fn () => List.foldl
        (fn (conversion,table) =>
          remember_first (table,C.graph_result conversion,conversion))
        (Redblackmap.mkDict Int.compare) assumptions)
      val memo = ref (Redblackmap.mkDict Int.compare)
      fun assemble node =
        case Redblackmap.peek (!memo,G.node_id node) of
            SOME edge => SOME edge
          | NONE =>
              let val edge =
                case Redblackmap.peek (Susp.force conversions,G.node_id node) of
                  SOME conversion => SOME (assumption conversion)
                | NONE => if node = denied then SOME (denied_goal ()) else NONE
                  val _ = Option.app (fn edge => memo := Redblackmap.insert
                    (!memo,G.node_id node,edge)) edge
              in edge end
    in assemble end

  (* Graph preprocessing uses the same original Work and native block as
     portfolio preprocessing. Each proof step is a fixed policy primitive. *)
  structure OrdinaryPolicyAssembly=SmtReplayPreprocessAssemblyFn
    (struct
       type block=P.block
       type edge=P.edge
       datatype validation = datatype validation
       val source_nodes=source_nodes
       val error=ERR
       fun sources _ block=P.sources block
       fun source _ block index=P.source block index
       fun name _ block node=P.name block node
       fun derive work block opcode inputs=
         P.execute_primitive_with_policy work
           (P.prepare_primitive_with_policy work block opcode inputs)
       val constructor=P.constructor_with_policy
       fun definition _ block node=P.definition block node
       val graph_assemble=C.graph_assemble_with_policy
       val portfolio_assemble=V.assembler_with_policy
     end)
  val assembler_with_policy=OrdinaryPolicyAssembly.assembler_with_policy

end
