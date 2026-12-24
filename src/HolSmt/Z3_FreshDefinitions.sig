(* Copyright (c) 2026 The HOL4 developers. See COPYRIGHT for details. *)

signature Z3_FreshDefinitions =
sig

  (* One rewrite conclusion of a proof that states what fresh variables of
     the proof stand for.  [definitions] are the equations "name = value",
     with [value] a part of [source]; together with the definitions of the
     variables that [source] mentions they imply [equation]. *)
  type link = {
    source : Term.term,
    definitions : Term.term list,
    equation : Term.term
  }

  (* The links that the steps of a proof state, in step order, each equation
     once.  Several links can define one name. *)
  val stated : Z3_Proof.proof -> link list

end
