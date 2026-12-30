(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtWordDivider =
sig
  type divider = {definitions : (Term.term * Thm.thm) list,
                  quotient : Term.term, remainder : Term.term}

  (* Each equation has a theorem of its image when the fresh variables
     are replaced by the corresponding dividend, quotient or remainder. *)
  val divider : Term.term * Term.term -> divider

  type cache
  val new_cache : unit -> cache
  val hypotheses : cache -> Thm.thm -> Term.term list

  val contains_division : Term.term -> bool

  type elimination =
    {goal : Term.term, dividers : divider list, bridge : Thm.thm}

  (* The bridge equates the input with the new goal under the definitions. *)
  val eliminate : Thm.thm list -> Term.term -> elimination
  val eliminate_cached : cache -> Thm.thm list -> Term.term -> elimination

  val eliminate_for_matching : cache -> Thm.thm list -> Term.term ->
                              elimination
  val unmatched : cache -> Term.term -> int

  (* Prove the original conclusion under the fresh equations. *)
  val prove : (Term.term -> Thm.thm) -> elimination -> Thm.thm
  val prove_cached : cache -> (Term.term -> SmtWordGraph.outcome) -> bool ->
                     elimination -> Thm.thm

  val prove_division : cache -> SmtWordGraph.context -> bool -> Term.term ->
                       elimination * Thm.thm

  (* Close an ordinary theorem under the supplied divider equations. *)
  val discharge : divider list -> Thm.thm -> Thm.thm
  (* Close registered owners in reverse construction order once the replay
     has built a bounded theorem. The kernel checks their independence. *)
  val discharge_registered : cache -> Thm.thm -> Thm.thm
end
