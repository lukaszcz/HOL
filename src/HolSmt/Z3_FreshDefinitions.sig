(* Copyright (c) 2026 The HOL4 developers. See COPYRIGHT for details. *)

signature Z3_FreshDefinitions =
sig

  (* One rewrite conclusion of a proof that states what fresh variables of
     the proof stand for.  [definitions] are the equations "name = value"
     that no earlier link gives, with [value] a part of [source].  The
     definitions of this link and of the earlier ones imply [equation]. *)
  type link = {
    source : Term.term,
    definitions : Term.term list,
    equation : Term.term
  }

  (* The links that the steps of a proof state, in an order in which each
     link follows those whose definitions it relies on. *)
  val stated : Z3_Proof.proof -> link list

end
