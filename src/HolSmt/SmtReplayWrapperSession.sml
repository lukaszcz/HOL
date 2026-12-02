(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtReplayWrapperSession :> SmtReplayWrapperSession =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure GP = SmtLib_GraphPreprocess
  val ERR = Feedback.mk_HOL_ERR "SmtReplayWrapperSession"
  datatype phase = Open | Accepted of Thm.thm | Retired of Thm.thm option
  datatype session = Session of
    {graph : G.graph,scope : G.scope,sources : S.sources,
     original : Abbrev.goal,validation : GP.validation option ref,
     phase : phase ref}
  fun exact ((lefts,left),(rights,right)) =
    Portable.pointer_eq (left,right) andalso
    List.length lefts = List.length rights andalso
    ListPair.allEq Portable.pointer_eq (lefts,rights)
  fun active (Session {phase,...}) =
    case !phase of Retired _ => raise ERR "active" "wrapper session closed"
    | _ => ()
  fun close (Session {graph,scope,phase,...}) =
    case !phase of Retired _ => ()
    | Accepted theorem =>
        (phase := Retired (SOME theorem);G.close_scope graph scope)
    | _ => (phase := Retired NONE;G.close_scope graph scope)
  fun poison (Session {graph,scope,phase,...}) =
    (phase := Retired NONE;G.close_scope graph scope)
  fun checked session action =
    (active session;action ()) handle primary =>
      ((poison session handle _ => ());raise primary)
  (* The exact original goal links the Source check in accept/audit to
     the caller's goal. *)
  fun start sources original =
    let
      val graph = S.owning_graph sources
      val scope = S.owning_scope sources
      val _ = if exact (S.original_goal sources,original) then () else
        raise ERR "start" "original Source occurrence portfolio differs"
    in Session {graph = graph,scope = scope,sources = sources,
      original = original,validation = ref NONE,phase = ref Open} end
  (* A callback that closed the session cannot resurrect it. *)
  fun discovered (session as Session {validation,...}) prepared =
    (active session;validation := SOME prepared)
  fun discover (session as Session {sources,...}) callback =
    checked session (fn () => discovered session (callback sources))
  fun prepare graph scope sources original validation =
    let
      val _ = if exact (S.original_goal sources,original) then () else
        raise ERR "prepare" "original Source occurrence portfolio differs"
    in Session {graph = graph,scope = scope,sources = sources,
      original = original,validation = ref (SOME validation),
      phase = ref Open} end
  fun graph (session as Session {graph,...}) = (active session;graph)
  fun scope (session as Session {scope,...}) = (active session;scope)
  fun sources (session as Session {sources,...}) = (active session;sources)
  fun preprocessing (session as Session {validation,...}) =
    (active session;case !validation of SOME prepared => prepared
     | NONE => raise ERR "preprocessing" "preprocessing is not prepared")
  fun processed_goal session = GP.processed_goal (preprocessing session)
  fun roots session = GP.roots (preprocessing session) @
    GP.source_nodes (preprocessing session)
  fun begin_replay session = checked session (fn () => ())
  fun accept (session as Session {sources,phase,...}) theorem =
    checked session (fn () =>
      (S.check_goal sources theorem;phase := Accepted theorem))
  (* The theorem handed back must be the very object that passed
     S.check_goal in accept, before and after close. *)
  fun audit (session as Session {original,phase,...}) goal theorem =
    let
      val _ = if exact (original,goal) then () else
        raise ERR "audit" "solver invocation original goal differs"
      fun retained proof = if Portable.pointer_eq (proof,theorem) then ()
        else raise ERR "audit" "solver returned a different theorem"
    in case !phase of
        Accepted proof => retained proof
      | Retired (SOME proof) => retained proof
      | _ => raise ERR "audit" "solver result has not been Source-checked"
    end handle primary =>
      ((poison session handle _ => ());raise primary)
  structure I = SmtReplayInvocationWork
  (* The Work variants close the caller's Work on any refusal. *)
  fun closing expected action =
    action () handle primary => (I.close expected;raise primary)
  fun discover_with_work (session as Session {sources,...}) callback =
    checked session (fn () =>
      let val {work,preprocessing = prepared} = callback sources
      in closing work (fn () => discovered session prepared);work end)
  fun preprocessing_with_work expected session =
    closing expected (fn () => preprocessing session)
  fun processed_goal_with_work expected session =
    GP.processed_goal (preprocessing_with_work expected session)
  (* Before and after close, only the accepted-result pointer/goal audit
     is used. No retired Work or G/GP/S is reactivated. *)
  fun audit_with_work expected session original theorem =
    closing expected (fn () => audit session original theorem)

  (* Work already exists and is fixed BEFORE the callback. *)
  fun discover_with_policy expected
      (session as Session {sources,...}) callback =
    closing expected (fn () => checked session (fn () =>
      discovered session (callback sources)))
  val preprocessing_with_policy = preprocessing_with_work
  val processed_goal_with_policy = processed_goal_with_work
  val audit_with_policy = audit_with_work
end
