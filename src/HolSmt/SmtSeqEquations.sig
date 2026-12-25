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

  (* Two provers of a Boolean combination of such equations, lengths and
     arithmetic, by refuting its negation.  HOL_ERR if no concatenation
     occurs in an equation or no proof is found. *)

  (* Substitution, cuts where the lengths of leading components are
     provably equal, and arithmetic on lengths.  It ends by itself. *)
  val cancel_prove : Term.term -> Thm.thm

  (* Also splits components whose lengths are unknown.  It may run until
     the caller's time limit, so it belongs after every cheaper method; a
     goal that needs the same system of equations twice on a branch is not
     proved.  In a budgeted rung (SmtResource.budget_rung) it goes to its
     first bound only and reports a breach there. *)
  val split_prove : Term.term -> Thm.thm

end
