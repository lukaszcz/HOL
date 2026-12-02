structure SmtLib_OwnedBoundedScalarGen :> SmtLib_OwnedBoundedScalarGen =
struct
  structure W=SmtReplayInvocationWork
  structure P=SmtReplayProof
  structure Conditional=SmtLib_OwnedConditionalPredicate
  structure Q=SmtLib_OwnedConditionQuantifierSelection
  val _=SmtReplayProof.prepare_source_bounded_scalar_gen
  val _=SmtLib_OwnedConditionQuantifierSelection.prepare
  val ERR=Feedback.mk_HOL_ERR "SmtLib_OwnedBoundedScalarGen"
  datatype plan=Plan of P.source_bounded_scalar_gen_plan
  datatype result=Result of P.source_bounded_scalar_gen_result
  fun protect expected action=action()handle primary=>
    (W.close expected;raise primary)
  fun plan_for expected(Plan lower)=
    P.source_bounded_scalar_gen_plan_for expected lower
  fun prepare expected completed=
    protect expected(fn()=>
      let val cd=Conditional.completed_for expected completed
          (* No external policy runs until the low prepare finishes its
             entire Type portfolio. *)
          val selection=Q.prepare expected
            {completed=completed,check_type=fn _=>()}
          val q=Q.selection_for selection
          val _=case #decision q of Q.Singleton _=>() | _=>raise ERR
            "prepare" "genuine Q singleton is required"
      in Plan(P.prepare_source_bounded_scalar_gen expected(#lower cd))end)
  fun admit expected{plan=Plan lower,check_type}=
    protect expected(fn()=>P.admit_source_bounded_scalar_gen expected
      {plan=lower,check_type=check_type})
  fun execute expected(Plan lower)=
    protect expected(fn()=>
      Result(P.execute_source_bounded_scalar_gen expected lower))
  fun result_for expected(Result lower)=
    P.source_bounded_scalar_gen_result_for expected lower
end
