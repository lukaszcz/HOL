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

  val prove_with_cases : Term.term -> Thm.thm

  (* Prove a ring equality while keeping its scalar operands opaque. *)
  val prove_polynomial_projection : Term.term -> Thm.thm

  (* Checked linear proof for goals with nested quantifiers. *)
  val prove_quantified_linear : Term.term -> Thm.thm

  (* Checked linear arithmetic over opaque operands and propositions. *)
  val prove_projected_linear : Term.term -> Thm.thm

  (* Checked linear normalization of integer casts into real arithmetic. *)
  val prove_cast_linear : Term.term -> Thm.thm

  (* A short ordinary attempt and opaque projection precede branch proofs.
     The caller schedules the rungs in that order. *)
  val step_conditional_rungs : Term.term ->
    {ordinary : SmtResource.step_budget -> Thm.thm option,
     opaque : SmtResource.step_budget -> Thm.thm option,
     bounds : SmtResource.step_budget -> Thm.thm option,
     split : SmtResource.step_budget -> Thm.thm option}

  (* Orient order guards, normalize their operands and simplify minima. *)
  val ordered_conditional_conv : Conv.conv

  (* Split the guards of numeric conditionals and prove their branches. *)
  val conditional_prove : Term.term -> Thm.thm

  (* When a conclusion bounds a remainder using its divisor's magnitude,
     prepare the checked proof of that bound. Mixed quotient clauses keep
     ordinary arithmetic first. *)
  val remainder_bounds : Term.term ->
    {mixed : bool, prove : unit -> Thm.thm} option

  (* A point suggested by variable comparisons in the premises refutes the
     goal. Unknown operations prevent a result unless their values cannot
     affect it. *)
  val ordered_counterexample : Term.term -> bool

  (* Instantiate numeric variables, sharing values within the supplied
     checked order components. Evaluate ground order predicates in the
     full instance and leave other atoms symbolic. *)
  val ordered_instance : Thm.thm list -> Term.term -> Term.term option

  (* Derive equalities from non-strict order premises, and return the
     other premises. The equalities imply every discarded constraint
     when preserves_orders is true. *)
  val order_equalities : Thm.thm list ->
    {equalities : Thm.thm list, remaining : Thm.thm list,
     preserves_orders : bool}

  (* [affine_difference n l r] is [l - r] as a constant and the coefficients
     of its variables, if it is an integer sum of variables and constants of
     at most [n] parts. *)
  val affine_difference : int -> Term.term -> Term.term ->
    (Arbint.int * (Term.term, Arbint.int) Redblackmap.dict) option

end
