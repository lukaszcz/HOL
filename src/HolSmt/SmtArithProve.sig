(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked proofs of integer, real and natural number arithmetic. *)

signature SmtArithProve =
sig

  val prove : Term.term -> Thm.thm

  (* [affine_difference n l r] is [l - r] as a constant and the coefficients
     of its variables, if it is an integer sum of variables and constants of
     at most [n] parts. *)
  val affine_difference : int -> Term.term -> Term.term ->
    (Arbint.int * (Term.term, Arbint.int) Redblackmap.dict) option

end
