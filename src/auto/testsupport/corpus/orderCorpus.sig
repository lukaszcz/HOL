(* The goals of the order suite that are stated as plain terms, each with
   the name of its check. *)
signature orderCorpus =
sig
  val order_proved : (string * Term.term) list
  val order_refused : (string * Term.term) list
end
