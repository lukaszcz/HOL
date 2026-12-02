structure SmtReplayOwnedCompactApplication :>
    SmtReplayOwnedCompactApplication =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure D = SmtReplayOwnedTransport
  structure P = SmtReplayProof
  structure C = SmtReplayCanonGraph
  val _ = SmtReplayOwnedTransport.closed_fact
  val _ = SmtReplayCanonGraph.graph_conversion_with_closed
  val ERR = Feedback.mk_HOL_ERR "SmtReplayOwnedCompactApplication"
  datatype plan = Plan of C.graph_conversion
  fun protected work action = action ()
    handle primary => (W.close work;raise primary)
  fun prepare work {source,leaves,check_type} = protected work (fn () =>
    let
      val sources = W.original_sources work
      val graph = S.owning_graph sources
      val scope = S.owning_scope sources
      val limit = #template_limit (W.semantic_limits work)
      val root = D.node source
      (* Each leaf owns a separate existing D action. No enclosing W action
         nests closed_fact's quote/record operation. Its source may be num
         or function typed: the checked equality itself is Boolean. *)
      fun record [] held = List.rev held
        | record ((ordinal,converted)::rest) held =
          let
            val fact = D.closed_fact converted
              {ordinal = ordinal,check_type = check_type}
            val eq = P.closed_node fact
            val (partial,_) = case G.view graph eq of G.Application pair => pair
              | _ => raise ERR "prepare" "owned fact is not equality"
            val (_,left) = case G.view graph partial of
                G.Application pair => pair
              | _ => raise ERR "prepare" "owned fact is not equality"
            fun conflict [] = false
              | conflict ((node,_)::more) =
                  (W.spend work 1;node = left orelse conflict more)
            val _ = W.with_step work (fn () =>
              if conflict held then
                raise ERR "prepare" "duplicate local rewrite source"
              else W.spend work 1)
          in record rest ((left,fact)::held) end
      val recorded = record leaves []
      val used = ref ([] : G.node list)
      val conversion = W.with_step work (fn () =>
        let
          fun observe () = W.spend work 1
          fun propose node =
            let fun seek [] = NONE
                  | seek ((left,fact)::rest) =
                    (observe ();if node = left then
                      (observe ();used := node :: !used;SOME fact)
                     else seek rest)
            in seek recorded end
          val converted = C.graph_conversion_with_closed graph scope
            {template_limit = limit,revisit = false,
             propose = propose,observe = observe} root
          (* Overlapping leaves whose parent no longer matches after its
             children changed are not silently discarded. This finite
             independent-leaf portfolio declines that ambiguous ordering. *)
          fun was_used node [] = false
            | was_used node (current::rest) =
                (observe ();node = current orelse was_used node rest)
          val _ = List.app (fn (node,_) =>
            if was_used node (!used) then () else
              raise ERR "prepare" "local rewrite was not reached") recorded
        in converted end)
    in Plan conversion end)
  fun graph_conversion_for (Plan conversion) = conversion
end
