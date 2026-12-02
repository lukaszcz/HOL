(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtLib_GraphNeededCarrierDriver :>
    SmtLib_GraphNeededCarrierDriver =
struct
  structure W = SmtReplayInvocationWork
  structure N = SmtLib_GraphNeededTheorems
  structure X = SmtLib_GraphSelectedAuxiliary
  structure T = SmtLib_CompactCarrierScheduler
  val _ = SmtLib_CompactCarrierScheduler.run_aux_owned
  val _ = SmtLib_CompactCarrierScheduler.normalization_ordinal
  val _ = SmtLib_GraphNeededTheorems.pending_selections
  val _ = SmtLib_GraphSelectedAuxiliary.prepare
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphNeededCarrierDriver"
  datatype phase = Ready | Building | Complete | Retired
  datatype owner = Owner of
    {work : W.portfolio,scheduler : T.owner,needed : N.owner,
     check_type : Type.hol_type -> unit,phase : phase ref}
  fun close (Owner {work,scheduler,phase,...}) =
    (phase := Retired;T.close scheduler;W.close work)
  fun protected owner action = action () handle primary =>
    (close owner;raise primary)
  fun begin work {scheduler,portfolio,check_type} =
    Owner {work = work,scheduler = scheduler,
      needed = N.begin work {portfolio = portfolio,check_type = check_type},
      check_type = check_type,phase = ref Ready}
  fun meta (owner as Owner {work,...}) action = protected owner (fn () =>
    W.with_step work (fn () => (W.spend work 1;action ())))
  fun build (owner as Owner {work,scheduler,needed,check_type,phase}) =
    protected owner (fn () =>
    let
      val _ = if !phase = Ready then phase := Building else
        raise ERR "build" "driver already consumed or reentrant"
      fun batch pending =
        let
          (* N already aligned these opaque one-call selections with the
             exact originals in legacy theorem order. Never reselect. *)
          val selections = meta owner (fn () => N.pending_selections pending)
          fun reverse [] answer = answer
            | reverse (value :: rest) answer =
                (W.spend work 2;reverse rest (value :: answer))
          fun normalize [] accumulated =
                meta owner (fn () => reverse accumulated [])
            | normalize ((selected :
                  {selection : SmtLib_GraphNumericStock.selection,
                   ordinal : int}) :: rest) accumulated =
              let
                val _ = meta owner (fn () => W.spend work 1)
                val law = X.execute (X.prepare (X.begin work
                  {selection = #selection selected,
                   ordinal = #ordinal selected,
                   check_type = check_type}))
                (* Identity also returns a genuine checked equality. No
                   unsupported or failed producer can become identity. *)
                val conversion = T.run_aux_owned scheduler {law = law}
                val ordinal = T.normalization_ordinal scheduler
                val completed = N.normalize_result pending
                  {law = law,conversion = conversion,ordinal = ordinal}
                val _ = meta owner (fn () => W.spend work 2)
              in normalize rest (completed :: accumulated) end
        in N.resume pending (normalize selections []) end
      fun finish (N.NeedsNormalization pending) = finish (batch pending)
        | finish (N.Complete validation) = (phase := Complete;validation)
    in finish (N.collect needed) end)
end
