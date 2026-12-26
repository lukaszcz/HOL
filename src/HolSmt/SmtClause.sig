(* Ordered, kernel-checked Boolean clause occurrences. *)
signature SmtClause =
sig
  type clause
  val term : Term.term list -> Term.term
  val from_literals : Term.term list -> Thm.thm -> clause
  val literals : clause -> Term.term list
  val theorem : clause -> Thm.thm
  val contains : Term.term -> clause -> bool
  val resolve : Term.term -> clause -> clause -> clause option
  val resolve_chain :
    {pivots : Term.term list, premises : clause list,
     target : Term.term list option} -> clause option
  val align : Term.term list -> clause -> clause option
end
