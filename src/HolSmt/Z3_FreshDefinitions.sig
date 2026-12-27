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

  type proof_data
  type rewrite = {target : Term.term,
                  variables : Term.term HOLset.set Susp.susp}

  (* Share rewrite enumeration, free variables and stated links. *)
  val prepare : Z3_Proof.proof -> proof_data
  val rewrites : proof_data -> rewrite list
  val stated : proof_data -> link list
  val named : proof_data -> Term.term list Termtab.table * Term.term list
  val boolean_aliases : proof_data -> Term.term Termtab.table
  val numbered : Term.term -> bool

  type owner = {id : int, word : Term.term, width : IntInf.int}
  type assignment = {owner : int, bit : IntInf.int,
                     definition : Term.term Susp.susp}
  type proposal = (Term.term, assignment) Redblackmap.dict

  (* Each proposal covers the eligible names of every required claim.
     [targets] supply the checked-normalized rewrites and their numbered
     undefined Booleans. [viable] may prune a prefix after one more block. *)
  val proposals :
    {data : proof_data,
     defined : Term.term HOLset.set,
     assertions : Term.term list,
     targets : (Term.term * Term.term list) list} ->
    {claims : {target : Term.term, names : Term.term list,
               owners : int Redblackset.set} list,
     owners : owner list,
     candidates : (Term.term list * proposal -> bool) -> proposal seq.seq}

  (* Lazily match independently oriented equations within two terms. Each
     candidate passed to [check] proves [|- right = right']. *)
  val turn_equations : Term.term HOLset.set ->
    (Thm.thm -> 'a option) -> Term.term * Term.term -> 'a option

end
