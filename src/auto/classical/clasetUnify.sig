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
  (* [unify] meets two terms only where some pair of their readings is
     not [rigid_apart]: a term reads under its head and, a membership,
     under the heads of the application crossing unfolds it to. *)
  val head_readings : term -> term list
  val rigid_apart : term * term -> bool
  val unify : store -> config -> term * term -> store option

end
