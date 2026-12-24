(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked proofs of bit-vector goals, and the budgets and SAT-exception
   handling shared by the word replay methods. *)

signature SmtWordProve =
sig

  (* some subterm has a word type *)
  val has_word_atom : Term.term -> bool

  (* a HOL_ERR unless [has_word_atom] holds *)
  val require_bv_family : string -> Term.term -> unit

  (* Runs a word decision procedure, turning the SAT solver's
     counterexample exceptions into a HOL_ERR. *)
  val word_decider_attempt :
    string -> (Term.term -> Thm.thm) -> Term.term -> Thm.thm

  (* Runs a word method under the size and time limits of the current
     budgeted rung; without limits in an unbudgeted one. *)
  val bv_resource_prove_after_admission :
    string -> (Term.term -> Thm.thm) -> Term.term -> Thm.thm

  (* [require_bv_family], then [bv_resource_prove_after_admission] *)
  val bv_resource_prove :
    string -> (Term.term -> Thm.thm) -> Term.term -> Thm.thm

  (* Lifts conditionals out of the applications that BBLAST does not read,
     no further than the nearest one it does.  Raises [Conv.UNCHANGED] where
     there is none to lift. *)
  val conditional_lift_conv : Conv.conv

  (* Bit-blasting, first with concatenation payloads abstracted. *)
  val prove : Term.term -> Thm.thm

end
