(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtReplayWrapperSession :> SmtReplayWrapperSession =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure GP = SmtLib_GraphPreprocess
  structure Work = SmtReplayInvocationWork

  datatype session = Session of
    {graph : G.graph,scope : G.scope,sources : S.sources,
     preprocessing : GP.validation,close : unit -> unit}

  fun discover_with sources callback =
    let
      val {graph,scope} = S.owner_for_scope_guard sources
      val closed = ref false
      fun close () =
        if !closed then () else (closed := true; G.close_scope graph scope)
      fun prepare () =
        let val (preprocessing,artifact) = callback sources
        in (Session {graph=graph,scope=scope,sources=sources,
                     preprocessing=preprocessing,close=close},artifact)
        end
    in prepare () handle primary =>
      ((close () handle _ => ());raise primary)
    end

  fun discover sources callback =
    #1 (discover_with sources (fn actual => (callback actual,())))

  fun discover_with_work sources callback =
    discover_with sources (fn actual =>
      let val {work,preprocessing} = callback actual
      in (preprocessing,work) end)

  fun discover_with_policy work sources callback =
    discover sources callback
    handle primary => (Work.close work;raise primary)

  fun graph (Session {graph,...}) = graph
  fun scope (Session {scope,...}) = scope
  fun sources (Session {sources,...}) = sources
  fun preprocessing (Session {preprocessing,...}) = preprocessing
  fun processed_goal session = GP.processed_goal (preprocessing session)
  fun close (Session {close,...}) = close ()
end
