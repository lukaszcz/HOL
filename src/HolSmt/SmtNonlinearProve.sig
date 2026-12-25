(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked proofs about products and integer division: the negated goal is
   refuted by case splits, linear arithmetic over monomials and products of
   pairs of facts.  [HOL_ERR] means that the method declines. *)

signature SmtNonlinearProve =
sig

  val prove : Term.term -> Thm.thm

end
