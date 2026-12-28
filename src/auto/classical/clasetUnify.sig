signature clasetUnify =
sig
  type term = Term.term
  type hol_type = Type.hol_type
  type meta = clasetMeta.meta
  type tymeta = clasetMeta.tymeta
  type store = clasetMeta.store

  datatype mode = Match | Unify
  type rule_metas = {terms : meta list, types : tymeta list}
  (* What an unknown applied to arguments may meet where pairing heads and
     arguments fails: under [Constant] a closed term, as the constant
     function to it; under [LastArguments] an application to more
     arguments, of which its own meet the last. *)
  datatype imitation = NoImitation | Constant | LastArguments
  type config = {mode : mode, rule_metas : rule_metas, imitate : imitation}

  val unify_types : store -> config -> hol_type * hol_type -> store option
  (* Two formulas can meet only if some pair of their readings is not
     [rigid_apart]. A membership may also read as an application, and
     a pair reader may expose an unknown head. *)
  val head_readings : term -> term list
  (* For formulas only. Inspect tupled abstractions applied to unknown
     pairs but leave memberships open, without crossing them. *)
  val closing_heads : term -> term list
  val rigid_apart : term * term -> bool
  (* An unknown pair bound to a pair of two new unknowns, which may hold
     what it may. *)
  val write_pair_out : meta -> store -> (meta list * store) option
  val unify : store -> config -> term * term -> store option

end
