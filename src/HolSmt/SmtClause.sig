(* Ordered, kernel-checked Boolean clause occurrences. *)
signature SmtClause =
sig
  type clause
  val term : Term.term list -> Term.term
  val from_literals : Term.term list -> Thm.thm -> clause
  val literals : clause -> Term.term list
  val theorem : clause -> Thm.thm
  type pivot = {positive : bool, atom : Term.term}
  val pivot_literals : pivot -> Term.term * Term.term
  val resolve_at : pivot ->
    Term.term list * Thm.thm * int -> Term.term list * Thm.thm * int -> Thm.thm
  val align : Term.term list -> clause -> clause option
end
