(* The checked schema is about graph names only. Its sole premise is the
   exact recorded target, which must later receive an independent witness. *)
structure CPC_GraphNativeReservation :> CPC_GraphNativeReservation =
struct
  open CPC_ProofParser SmtLib_GraphProof SmtReplaySupport SmtReplaySource
    SmtReplayRules
  structure G = SmtReplayGraph
  structure Q = SmtLib_GraphProof
  structure C = SmtReplaySupport
  structure Rules = SmtReplayRules
  datatype plan = Plan of
    {packet : CPC_ProofParser.graph_proof Q.packet,
     template_limit : int,check_type : Type.hol_type -> unit}
  datatype origin = Origin of
    {serial : int,target : G.node,equation : G.node * G.node,
     certificate : C.certificate}
  val ERR = Feedback.mk_HOL_ERR "CPC_GraphNativeReservation"
  fun new {packet,template_limit,check_type} =
    Plan {packet = packet,template_limit = template_limit,
      check_type = check_type}
  fun reserve (Plan {packet,template_limit,check_type}) {serial,step} =
    let
      val graph = Q.graph packet val scope = Q.scope packet
      fun candidate () =
        if #replay_handler (#rule step) <> CPC_Proof.HTrust orelse
            not (null (#premises step)) then NONE else
        case (#args step,#conclusion step) of
          ([CPC_ProofParser.GraphTerm argument],SOME declared) =>
            if #node argument <> #node declared then
              raise ERR "reserve" "recorded TRUST endpoint changed"
            else (case Rules.equality graph (#node argument) of
              NONE => NONE
            | SOME pair =>
                let
                  val target = #node argument
                  val allocated = List.map #node (Q.variables packet)
                  fun permitted
                      ({marker,kind,source,...} :
                         SmtLib_GraphFrontend.private_binding) =
                    (marker = #1 pair orelse marker = #2 pair) andalso
                    List.exists (fn node => node = marker) allocated andalso
                    Option.isSome source andalso
                    (kind = "@fp.ZERO" orelse kind = "@fp.INF" orelse
                     kind = "@fp.NAN")
                  val supported = List.exists permitted
                    (Q.private_bindings packet)
                in if supported then SOME (target,pair) else NONE end)
        | _ => NONE
    in case candidate () of NONE => NONE | SOME (target,pair) =>
      let
        val nodes = G.block_reachable graph [target]
        val costs = List.mapPartial (fn node => case G.view graph node of
            G.Constant _ => SOME (5 : IntInf.int)
          | G.Application _ => SOME 7 | _ => NONE) nodes
        val context = if null costs then 1 else
          List.foldl (op +) 0 costs +
          3 * IntInf.fromInt (length costs-1)
        (* P.freeze constructor context plus full named closed identity and
           its equality transport are admitted before caller type work. *)
        val required = 3 + 2 * (context + 8)
      in if required > IntInf.fromInt template_limit then NONE else
        let
          val certificate = C.discover graph scope
            {roots = [target],premises = [target],target = target,
             template_limit = template_limit,check_type = check_type,
             prove = fn {premise,...} => premise 0}
          val _ = if C.selected certificate = [0] then () else
            raise ERR "reserve" "temporary Hyp support changed"
        in SOME (Origin {serial = serial,target = target,equation = pair,
          certificate = certificate}) end
      end
    end
  fun serial (Origin {serial,...}) = serial
  fun target (Origin {target,...}) = target
  fun equation (Origin {equation,...}) = equation
  fun roots (Origin {certificate,...}) = C.roots certificate
  fun assemble block (Origin {certificate,target,...}) edge =
    C.assemble block certificate [{index = 0,node = target,edge = edge}]
end
