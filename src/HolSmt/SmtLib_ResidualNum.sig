(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtLib_ResidualNum =
sig
  (* Prove integer-image equalities for arithmetic in opaque arguments.
     Bag counts already have an integer representation in the solver. *)
  val for_goal :
    {preserve_bound_arith : bool,
     opaque : Term.term * Term.term list -> bool,
     bag_count : Term.term -> bool,
     string_to_smt : Conv.conv} ->
    Term.term list * Term.term -> Thm.thm list

  (* Prove the integer value of a Num used through a LET or record field. *)
  val cast_value_facts :
    (Term.term -> {constructor : Term.term, selector_index : int,
                   scrutinee : Term.term} option) ->
    Term.term list * Term.term -> Thm.thm list
end
