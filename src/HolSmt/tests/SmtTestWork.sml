(* Test support: the retirement probe tests assert. *)
structure SmtTestWork =
struct
  (* A retired Work refuses every new step. *)
  fun retired work =
    (SmtReplayInvocationWork.with_step work (fn () => ()); false)
    handle _ => true
end
