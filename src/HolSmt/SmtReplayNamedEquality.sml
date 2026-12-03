(* Static actual theorem observation for the SAME equality worker. *)
structure SmtReplayNamedEqualityInput =
struct
end

structure SmtReplayNamedEquality :> SmtReplayNamedEquality =
  SmtReplayNamedEqualityFn(SmtReplayNamedEqualityInput)
