(* Copyright (c) 2026 The HOL4 contributors. *)

(* The general prover for one proof step of either solver. *)

signature SmtStepProve =
sig

  (* [prove premises target] is a theorem with conclusion [target] whose
     hypotheses are among those of [premises].  The implication from the
     premises' conclusions to [target] is proved by the propositional
     skeleton, skeleton reduction with arithmetic atoms, and the provers
     of the theories that occur in it, then again after normalisation,
     and last by bounded searches for strings, by the combination of
     theories, its case splits, and first-order search.  A step that says
     that one string occurs in another tries the string lemmas first.  A
     HOL_ERR means that every method declined. Within a replay round, the
     final first-order search uses the round's scaled time limit. Replay
     can repeat the step with a larger allowance. Outside a replay round,
     this search uses the caller's time limit, with a local bound when
     called under [SmtResource.scoped_rung] with [Budgeted]. *)
  val prove : Thm.thm list -> Term.term -> Thm.thm

  (* Supply additional checked premises only after an ordinary refusal. *)
  val prove_with_context :
    Thm.thm list -> (unit -> Thm.thm list) -> Term.term -> Thm.thm

  val prove_seq_with_admission : (Term.term -> unit) ->
    Term.term list -> Term.term -> Thm.thm
  val bag_contextual_rung : ((unit -> Thm.thm) -> Thm.thm) ->
    Term.term list -> Term.term ->
    SmtResource.step_budget -> Thm.thm option
  val prove_set_with_context : Thm.thm list ->
    Term.term list -> Term.term -> Thm.thm

  (* Arithmetic on projected counts, with congruence in the element theory. *)
  val prove_multiplicities : Term.term -> Thm.thm

  (* An application of a symbol that has no owning theory or logical rule. *)
  val is_opaque_application : Term.term -> bool

  (* some subterm has type num, int or real, the numbers inside word
     literals not counted; each shared subterm is visited once *)
  val mentions_arithmetic : Term.term -> bool

  val eligible_word_congruence_child : Term.term -> bool
  val prove_shared_word_graph : Term.term -> Thm.thm

  (* An implication from an explicit guard to an application equality. *)
  val prove_guarded_congruence : Term.term -> Thm.thm option

  (* Equality of rounding modes expressed through their compared codes. *)
  val prove_rounding_comparison : Term.term -> Thm.thm option
  (* Fresh checked reconstruction under the caller's existing admission. *)
  val prove_fp_atom_bridge :
    SmtFpProve.atom_bridge_context -> Term.term -> Thm.thm
end
