(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked replay support for Int-array bag encodings. *)

signature SmtBagProve =
sig

  (* [has_bag_encoding t] means that [is_bag_encoding_node] holds of some
     subterm of [t]. *)
  val has_bag_encoding : Term.term -> bool
  val is_bag_encoding_node : Term.term -> bool
  val has_native_bag_encoding : Term.term -> bool
  val count_array_rewrites : unit -> Thm.thm list
  val count_echo_conv : Conv.conv
  (* An unmatched read permits a stronger array trial. The returned check
     asks whether its index is isolated from other uses and premises. *)
  val unmatched_membership_read : Thm.thm list -> Term.term ->
    (unit -> bool) option
  val count_assumption_prove : Thm.thm list -> Term.term -> Thm.thm
  val count_trial_time : Time.time
  val count_assumption_rung : Thm.thm list -> Term.term ->
    SmtResource.step_budget -> Thm.thm option

  (* bag_prove_with_admission on a term that has_bag_encoding holds of *)
  val encoded_bag_prove_with_admission : (Term.term -> unit) ->
    (Term.term -> Thm.thm) -> Term.term -> Thm.thm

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
