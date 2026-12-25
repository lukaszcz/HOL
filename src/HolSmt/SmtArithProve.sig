(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked proofs of integer, real and natural number arithmetic. *)

signature SmtArithProve =
sig

  (* How the prover reads an application of an operator: it [Decides] the
     equality of two of them from the equality of their arguments, or reads it
     but perhaps not that far ([Partly]), or does not read the operator. *)
  datatype reading = Decides | Partly | Unread
  val reading : Term.term -> reading

  (* If the methods decline a goal with arithmetic atoms, they are tried on
     each case of the truth values in it that are neither a connective nor
     such an atom. *)
  val prove : Term.term -> Thm.thm

end
