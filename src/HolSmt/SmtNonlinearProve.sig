(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked proofs about products and integer division: the negated goal is
   refuted by case splits, linear arithmetic over monomials and products of
   pairs of facts.  [HOL_ERR] means that the method declines. *)

signature SmtNonlinearProve =
sig

  (* Both consumers use the same lazy scan for nested divisions. *)
  val plan : Term.term -> {euclidean : unit -> bool, nested : unit -> bool,
                          prove : unit -> Thm.thm}

  (* Project the antecedents from one hypothesis and close the result. *)
  val implication_premises : Term.term -> Thm.thm list * (Thm.thm -> Thm.thm)

  (* Delete repeated conjuncts, with a proof transport for the full goal. *)
  val project_implications : Term.term ->
    (Term.term * (Thm.thm -> Thm.thm)) option

  val prove : Term.term -> Thm.thm

end
