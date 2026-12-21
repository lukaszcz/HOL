(* Replay resource limits. *)
structure SmtReplayResourcePolicy :> SmtReplayResourcePolicy =
struct
  datatype limit = Uncapped | AtMost of IntInf.int

  fun from_int n = AtMost (IntInf.fromInt n)
  fun to_int_limit Uncapped = NONE
    | to_int_limit (AtMost n) = (SOME (IntInf.toInt n) handle Overflow => NONE)

  fun positive Uncapped = true
    | positive (AtMost n) = n > 0
  fun allows Uncapped amount = amount >= 0
    | allows (AtMost cap) amount = amount >= 0 andalso amount <= cap
end
