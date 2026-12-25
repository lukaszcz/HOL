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

  (* What the fresh Booleans of a proof can stand for where the proof states
     no link: bits of the words of the assertions, one block of consecutive
     numbers per word, bit 0 first.  [defined] holds the variables that have
     a definition already.

     [rewrites] are the rewrite conclusions with a Boolean that needs a
     definition and a word that can own one.  [candidates viable] is the
     lazy sequence of proposals, each a list of equations [k = word ' i].  A
     proposal grows word by word; [viable] is asked about each part, and a
     part that it refuses has no extension. *)
  val proposals :
    {proof : Z3_Proof.proof,
     defined : Term.term HOLset.set,
     assertions : Term.term list} ->
    {rewrites : Term.term list,
     candidates : (Term.term list -> bool) -> Term.term list seq.seq}

  (* Unification pairs the operands of two equations in the order in which
     they are written.  Each theorem is [|- right = right'], where [right']
     turns round equations of the Boolean skeleton of [right] whose operands
     pair with those of [left] the other way round; a negation on one side
     only is passed over.  A variable of [flexible], alone or applied, pairs
     with any term.  The list is empty if no equation can be turned. *)
  val turned_equations : Term.term HOLset.set -> Term.term * Term.term ->
    Thm.thm list

end
