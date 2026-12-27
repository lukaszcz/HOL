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

  (* Cancel the common ends of a concatenation equation. A residual
     equality between string representations is returned as string equality. *)
  val cancel_fact : Thm.thm -> Thm.thm list

  (* Two provers of a Boolean combination of such equations, lengths and
     arithmetic, by refuting its negation.  HOL_ERR if no concatenation
     occurs in an equation or no proof is found. *)

  (* Substitution, cuts where the lengths of leading components are
     provably equal, and arithmetic on lengths.  It ends by itself. *)
  val cancel_prove : Term.term -> Thm.thm

  (* Cancellation and order closure, admitted only for order constraints. *)
  val order_prove : Term.term -> Thm.thm

  (* Splitting belongs after cancellation and the other cheap methods.
     The first pass directs the search by the size of the equation system. *)
  val split_rung : Term.term -> SmtResource.step_budget -> Thm.thm option
  val with_split : (Term.term -> Thm.thm) -> Term.term -> Thm.thm
  val prove : Term.term -> Thm.thm

  (* Facts obtained by decomposing conjunctions and negations. *)
  val conjunctive_facts : Thm.thm -> Thm.thm list

  (* Premises for contextual replay and its deferred equation procedure.
     A premise can be dropped when its private variables can satisfy it. *)
  val prepare_context : Term.term list -> Term.term ->
    Term.term list * (unit -> Thm.thm)

end
