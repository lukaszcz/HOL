(* Copyright (c) 2026 The HOL4 contributors. *)

(* Word goals with products, quotients and remainders, which bit-blasting
   decides only at small widths. *)

signature SmtNonlinearAbstract =
sig

  (* [prove base goal] proves [goal], a Boolean term over words, with [base],
     which must raise HOL_ERR on a goal that it does not prove.  [base] is
     first applied to [goal] with each product, quotient and remainder of
     non-literal operands replaced by a variable, one for all those whose
     operands [base] shows to be equal, and last to [goal] itself. *)
  val prove : (Term.term -> Thm.thm) -> Term.term -> Thm.thm

end
