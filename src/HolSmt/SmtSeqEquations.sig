(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked proofs about concatenations, prefixes, suffixes, lexicographic
   order and replacement. SMT-LIB strings are read as code-point lists. *)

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

  (* Prove Boolean combinations of sequence constraints and lengths by
     refutation. Raises HOL_ERR if no sequence constraint or proof is found. *)

  (* Cancellation, substitution, cuts at equal lengths, prefix and suffix
     decomposition, lexicographic closure and arithmetic on lengths. *)
  val cancel_prove : Term.term -> Thm.thm

  (* Prove a numeric guard using checked normalization of sequence lengths. *)
  val prove_length_bound : Thm.thm list -> Term.term -> Thm.thm

  (* Share ordinary cancellation failures during one proof step. *)
  val with_cancellation_cache : ('a -> 'b) -> 'a -> 'b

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
