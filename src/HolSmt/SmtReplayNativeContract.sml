(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtReplayNativeContract :> SmtReplayNativeContract =
struct
  structure W = SmtReplayInvocationWork
  val ERR = Feedback.mk_HOL_ERR "SmtReplayNativeContract"
  type limits =
    {semantic_limits:W.limits,import_limit:int,type_work_limit:int}
  datatype contract = Contract of limits

  (* This retains the caller's existing finite native/opening/Type limits.
     It creates no allowance, receipt credit, or native admission. Every
     consumer must still measure its actual operands before constructors. *)
  fun capture work (limits as {semantic_limits,import_limit,type_work_limit}
      :limits) =
    W.with_step work (fn () =>
      if #input_limit semantic_limits>0 andalso
          #output_limit semantic_limits>0 andalso
          #template_limit semantic_limits>0 andalso import_limit>0 andalso
          type_work_limit>0 then Contract limits else
        raise ERR "capture" "nonpositive native caller contract")
    handle primary => (W.close work;raise primary)

  fun for_work (Contract limits) = limits
end
