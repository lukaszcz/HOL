(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked multiplicity replay for bags and their array encodings. *)

signature SmtBagProve =
sig

  datatype encoding = Direct | LoweredExtremum
  (* The classifier shares guard normalization across a goal's scan. *)
  val new_encoding_classifier : unit -> Term.term -> encoding option
  val has_bag_encoding : Term.term -> bool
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

  (* [reduce goal] returns a pointwise obligation and a checked way back. *)
  val reduce : Term.term -> Term.term * (Thm.thm -> Thm.thm)

  val prove : (Term.term -> Thm.thm) -> Term.term -> Thm.thm
  val bag_rung : (Term.term -> Thm.thm) ->
    Term.term -> SmtResource.step_budget -> Thm.thm option
  val bag_contextual_rung_using : ((unit -> Thm.thm) -> Thm.thm) ->
    (Term.term -> Thm.thm) -> Term.term list -> Term.term ->
    SmtResource.step_budget -> Thm.thm option
  val bag_contextual_rung : (Term.term -> Thm.thm) -> Term.term list ->
    Term.term -> SmtResource.step_budget -> Thm.thm option
end
