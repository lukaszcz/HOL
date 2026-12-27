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
  val resolve : pivot -> clause -> clause -> clause option
  val align : Term.term list -> clause -> clause option
end
