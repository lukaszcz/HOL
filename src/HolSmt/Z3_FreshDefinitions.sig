(* Copyright (c) 2026 The HOL4 developers. See COPYRIGHT for details. *)

signature Z3_FreshDefinitions =
sig

  (* One rewrite conclusion of a proof that states what fresh variables of
     the proof stand for. [definitions] assign the packed word of an FP
     source or the listed bits of a word. Replay proves [equation] under
     those definitions before installing them. *)
  datatype kind = ListedBits | PackedFloat
  type link = {
    kind : kind,
    source : Term.term,
    definitions : Term.term list,
    equation : Term.term
  }

  type proof_data
  type rewrite = {target : Term.term,
                  variables : Term.term HOLset.set Susp.susp,
                  oriented : unit -> Term.term}

  (* Share rewrite enumeration, free variables and stated links. *)
  val prepare : Z3_Proof.proof -> proof_data
  val rewrites : proof_data -> rewrite list
  val stated : proof_data -> link list
  (* The connected component of FP rewrites over projected proof words.
     Each entry carries the projected word names used to rank the search. *)
  val related_packs : proof_data -> Term.term HOLset.set ->
    Term.term HOLset.set -> (Term.term * Term.term HOLset.set) list

  val packed_candidates : {declared : Term.term HOLset.set,
    flexible : Term.term HOLset.set, linked : Term.term HOLset.set} ->
    Term.term -> Term.term list seq.seq
  val packed_carriers : {declared : Term.term HOLset.set,
    flexible : Term.term HOLset.set} -> Term.term * Term.term HOLset.set ->
    Term.term list
  val is_packed_sign_definition : Term.term -> bool
  (* Closed values for the typed sequence witnesses recorded by parsing. *)
  val sequence_definitions : proof_data -> Term.term list
  val named : proof_data -> Term.term list Termtab.table * Term.term list
  val boolean_aliases : proof_data -> Term.term Termtab.table
  val numbered : Term.term -> bool

  type owner = {id : int, word : Term.term, width : IntInf.int}
  type assignment = {owner : int, bit : IntInf.int,
                     definition : Term.term Susp.susp}
  type proposal = (Term.term, assignment) Redblackmap.dict

  (* Each proposal covers the eligible names of every required claim.
     [targets] supply the checked-normalized rewrites and their numbered
     undefined Booleans. [viable] may prune a prefix after one more block.
     An optional cooperative checkpoint runs before a layout expansion. *)
  val proposals :
    {data : proof_data,
     definitions : Term.term HOLset.set,
     assertions : Term.term list,
     packed : Term.term list,
     targets : (Term.term * Term.term list) list} ->
    {claims : {target : Term.term, names : Term.term list,
               owners : int Redblackset.set} list,
     owners : owner list,
     candidates : {viable : Term.term list * proposal -> bool,
                   checkpoint : (unit -> unit) option} -> proposal seq.seq}

  (* Lazily match independently oriented equations within two terms. Each
     candidate passed to [check] proves [|- right = right']. *)
  val turn_equations : Term.term HOLset.set ->
    (Thm.thm -> 'a option) -> Term.term * Term.term -> 'a option

end
