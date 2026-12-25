(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked proofs of integer, real and natural number arithmetic. *)

signature SmtArithProve =
sig

  val prove : Term.term -> Thm.thm

end
