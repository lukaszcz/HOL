(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked proofs about equations between concatenations of lists and of
   SMT-LIB strings.  Strings are read as their lists of code points. *)

signature SmtSeqEquations =
sig

  (* |- (a = b) <=> nf, for an equation between lists or between strings.
     [nf] is T, F, an equation between lists without common components at
     either end, or a conjunction of equations with [].  A string equation
     is turned into one between the lists of code points. *)
  val normal_conv : Conv.conv

  (* Proves a Boolean combination of such equations, lengths and
     arithmetic, by refuting its negation.  HOL_ERR if the search ends
     without a proof, or if no concatenation occurs in an equation. *)
  val prove : Term.term -> Thm.thm

end
