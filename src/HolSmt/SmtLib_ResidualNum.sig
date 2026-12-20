(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtLib_ResidualNum =
sig
  (* Prove integer-image equalities for arithmetic in opaque arguments.
     The first argument preserves cvc5's bound-dependent encoding. *)
  val for_goal : bool -> (Term.term * Term.term list -> bool) ->
                 Term.term list * Term.term -> Thm.thm list
end
