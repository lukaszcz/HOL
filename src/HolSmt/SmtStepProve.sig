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
     HOL_ERR means that every method declined.  The first-order search runs
     without a bound of its own once every other method has declined, up to
     the caller's time limit, unless the caller runs this under
     [SmtResource.scoped_rung] with [Budgeted]. *)
  val prove : Thm.thm list -> Term.term -> Thm.thm

  (* Prove a closed obligation, trying an additional checked method after
     the original methods' first pass and before their unbudgeted retries. *)
  val prove_with_fallback : (unit -> Thm.thm) -> Term.term -> Thm.thm

  (* some subterm has type num, int or real, the numbers inside word
     literals not counted; each shared subterm is visited once *)
  val mentions_arithmetic : Term.term -> bool

end
