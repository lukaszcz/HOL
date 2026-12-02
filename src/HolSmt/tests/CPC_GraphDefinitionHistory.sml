(* Actual retained equation hypotheses from staged ordinary producer origins.
   Closed post-transport laws do not exempt changed original Sources. *)
structure CPC_GraphDefinitionHistory :> CPC_GraphDefinitionHistory =
struct
  open SmtReplayGraph SmtReplaySource SmtLib_GraphProof SmtReplayRules
    CPC_GraphProofReplay
  structure G = SmtReplayGraph
  structure Q = SmtLib_GraphProof
  structure S = SmtReplaySource
  structure O = CPC_GraphProofReplay
  exception Adapter
  type preview =
    {command : CPC_ProofParser.graph_command,origin : O.producer_origin}
  type occurrence =
    {serial : int,source : G.node,variable : G.node,
     residue : G.node,original_hypothesis : int,original_premises :
       {index : int,node : G.node,command_occurrence : int option} list}
  datatype history = History of
    {graph : G.graph,allocated : G.node list,original : G.node list,
     entries : (int,preview) Redblackmap.dict ref}
  val ERR = Feedback.mk_HOL_ERR "CPC_GraphDefinitionHistory"
  fun new {packet,sources} =
    History {graph = Q.graph packet,
      allocated = List.map #node (Q.variables packet),
      original = S.assumption_nodes sources @ [S.denied_goal_node sources],
      entries = ref (Redblackmap.mkDict Int.compare)}
  fun allocated (History {allocated,...}) = allocated
  fun capture (History {entries,...}) (entry : preview) =
    let
      val serial = #serial (#origin entry)
      val _ = if Redblackmap.inDomain (!entries,serial) then
        raise ERR "capture" "repeated producer command occurrence" else ()
    in entries := Redblackmap.insert (!entries,serial,entry) end
  fun equations (History {graph,allocated,original,entries}) requested =
    let
      fun member node nodes = List.exists (fn other => node = other) nodes
      fun selected {serial,variable} =
        let
          val entry = case Redblackmap.peek (!entries,serial) of
              SOME entry => entry
            | NONE => raise ERR "equations" "missing actual producer origin"
          val origin = #origin entry
          val source = #target origin
          val _ = if member variable allocated then () else
            raise ERR "equations" "definition lacks allocated solver permission"
          val (left,right) = #equation origin
          val residue = if variable = left then right
            else if variable = right then left else
              raise ERR "equations" "selected name is not a stored endpoint"
          val deferred = case #deferred origin of SOME node => node
            | NONE => raise Adapter
          val index = case #actual_hypotheses origin of [index] => index
            | _ => raise Adapter
          val premise = List.nth (#premises origin,index)
          val _ = if deferred = source andalso #node premise = source andalso
              #command_occurrence premise = NONE andalso
              not (member source original) then () else
            raise ERR "equations" "definition is not exact original deferred Hyp"
          (* Every original Source stays rigid even when typed spellings
             overlap. Unknown Source FV metadata gives no freshness claim. *)
          val original_variables = List.concat (List.map (fn node =>
            case G.free_variable_nodes graph node of SOME nodes => nodes
              | NONE => raise Adapter)
            original)
          fun collision node = variable = node orelse
            (G.type_id graph variable = G.type_id graph node andalso
             #1 (Term.dest_var (G.representative graph variable)) =
             #1 (Term.dest_var (G.representative graph node)))
          val _ = if List.exists collision original_variables then
            raise ERR "equations" "solver definition changes original Source"
            else ()
        in {serial = serial,source = source,
          variable = variable,residue = residue,original_hypothesis = index,
          original_premises = #premises origin} : occurrence end
    in List.map selected requested end
end
