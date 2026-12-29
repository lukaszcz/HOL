(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtSharedSimp =
sig
  type rules

  (* Read the rule heads and depths on the first normal form in a thread. *)
  val rules : simpLib.simpset -> rules

  (* A proved equality from the target to its normal form, or NONE if
     none of the rules changes it.  Context can supply hypotheses. *)
  val normal_form : rules -> Term.term list -> Term.term -> Thm.thm option

  (* Leave excluded nodes opaque during shared normalization. *)
  val normal_form_where : (Term.term -> bool) -> rules -> Term.term list ->
    Term.term -> Thm.thm option

  (* Use a checked normal form for a shared obligation and transport any
     result back to its original target and hypotheses. On an inconclusive
     normal form use the original procedure on the original obligation. *)
  val on_normal_form : rules -> Term.term list ->
    (Term.term list -> Term.term -> Thm.thm) -> Term.term -> Thm.thm
  (* An owned admission already declined. Try the checked normal form
     directly and let the requested procedure prove its consequent. *)
  val after_budget_refusal : rules -> Term.term list ->
    (Term.term list -> Term.term -> Thm.thm) -> Term.term -> Thm.thm
  (* Try a checked proof over names for repeated shared arguments. *)
  val on_named_operands : (Term.term list -> Term.term -> Thm.thm) ->
    (Term.term list -> Term.term -> Thm.thm) ->
    Term.term list -> Term.term -> Thm.thm
end
