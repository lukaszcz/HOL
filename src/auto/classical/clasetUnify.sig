signature clasetUnify =
sig
  type term = Term.term
  type hol_type = Type.hol_type
  type meta = clasetMeta.meta
  type tymeta = clasetMeta.tymeta
  type store = clasetMeta.store

  datatype mode = Match | Unify
  type rule_metas = {terms : meta list, types : tymeta list}
  (* [imitate] lets an unknown applied to arguments meet a closed term
     that the pairing of heads and arguments does not meet, as the
     constant function to that term. *)
  type config = {mode : mode, rule_metas : rule_metas, imitate : bool}

  val unify_types : store -> config -> hol_type * hol_type -> store option
  val unify : store -> config -> term * term -> store option

end
