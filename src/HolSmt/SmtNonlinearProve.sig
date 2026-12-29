(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked proofs of nonlinear arithmetic. The negated goal is refuted
   using linear arithmetic over monomials, case splits, and certificates
   built from products of facts. [HOL_ERR] means the method declines. *)

signature SmtNonlinearProve =
sig

  (* The lazy scan for divisions is shared. After a trial, [bounded]
     identifies a bounded univariate root obligation seen by that attempt. *)
  type plan =
    {euclidean : unit -> bool, nested : unit -> bool, mixed : unit -> bool,
     bounded : unit -> bool,
     project : unit -> Term.term * (Thm.thm -> Thm.thm),
     prove : unit -> Thm.thm}

  val plan : Term.term -> plan

  (* Project the antecedents from one hypothesis and close the result. *)
  val implication_premises : Term.term -> Thm.thm list * (Thm.thm -> Thm.thm)

  (* Delete repeated conjuncts, with a proof transport for the full goal. *)
  val project_implications : Term.term ->
    (Term.term * (Thm.thm -> Thm.thm)) option

  (* Closed facts about a fully applied arithmetic operator. *)
  val operator_facts : (Term.term * (Term.term -> Thm.thm list)) list

  (* Refute bounded univariate facts drawn from the premises. *)
  val refute_bounded : Thm.thm list -> Thm.thm

  val prove : Term.term -> Thm.thm

end
