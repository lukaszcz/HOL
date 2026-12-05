(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked replay support for the Z3 Int-array bag encoding. *)

signature SmtBagProve =
sig

  val has_bag_encoding : Term.term -> bool
  val has_native_bag_encoding : Term.term -> bool
  val supported_bag_operator_names_for_test : string list

  (* Caller admission precedes native pattern, Hyp and branch operations.
     The supplied arithmetic worker retains its existing fallback position. *)
  val bag_prove_with_admission : (Term.term -> unit) ->
    (Term.term -> Thm.thm) -> Term.term -> Thm.thm
  (* bag_prove_with_admission on a term that has_bag_encoding holds of *)
  val encoded_bag_prove_with_admission : (Term.term -> unit) ->
    (Term.term -> Thm.thm) -> Term.term -> Thm.thm
  val bag_contextual_prove_with_admission : (Term.term -> unit) ->
    Term.term list -> Term.term -> Thm.thm

  val bag_rung : (Term.term -> unit) -> (Term.term -> Thm.thm) ->
    Term.term -> SmtResource.step_budget -> Thm.thm option
  val bag_steered : (Term.term -> unit) -> (Term.term -> Thm.thm) ->
    Term.term -> Thm.thm
  val bag_contextual_rung : (Term.term -> unit) -> Term.term list ->
    Term.term -> SmtResource.step_budget -> Thm.thm option
  val bag_contextual_rung_with_source_retry : (Term.term -> Thm.thm) ->
    (Term.term -> unit) -> Term.term list -> Term.term ->
    SmtResource.step_budget -> Thm.thm option
end
