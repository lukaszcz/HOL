signature clasetMeta =
sig
  type term = Term.term
  type hol_type = Type.hol_type
  type thm = Thm.thm

  type meta = term
  type tymeta = hol_type
  type store

  val empty : store
  (* Sibling proof-search subtrees extend a common store on disjoint
     domains.  Proof replay uses [absorb] to recover one covering store;
     unequal entries at a shared key report an engine invariant failure. *)
  val absorb : {base : store, extensions : store list} -> store
  (* Stores sharing both binding tables apply the same substitution,
     even if one has registered further eigenvariables or unknowns. *)
  val shares_bindings : store -> store -> bool
  val new_meta : {allow : term list, ty : hol_type} -> store ->
                 meta * store
  val new_tymeta : store -> tymeta * store
  val bind : meta * term -> store -> store option
  val bind_ty : tymeta * hol_type -> store -> store option
  val register_eigen : term -> store -> store option
  val walk : store -> term -> term
  (* Capture-safe transitive store substitution, without beta/eta
     normalization. *)
  val instantiate : store -> term -> term
  (* Substitute and beta-reduce, retaining eta redexes. *)
  val norm_beta : store -> term -> term
  val norm : store -> term -> term
  val norm_type : store -> hol_type -> hol_type
  (* All term metavariables introduced, including those now bound. *)
  val term_meta_count : store -> int
  val has_term_metas : store -> bool
  val occurs_unbound : store -> term -> bool
  val metas_of : store -> term -> meta list
  val metas_of_normalized : store -> term -> meta list
  val is_meta : term -> bool
  (* A displayed variable may have a metavariable's name but belong to
     another store, for example when a wrapper changes the goal. *)
  val is_open_meta : store -> term -> bool
  (* A metavariable is identified by its name alone.  Its type is refined as
     the type metavariables inside it are bound, so one metavariable has
     several spellings as a term: [bindings] reports the one it was created
     with, while a normalized term carries the refined one.  Comparing whole
     terms therefore reads a single metavariable as two, so any set or
     lookup keyed on metavariable identity must use this order. *)
  val meta_compare : meta * meta -> order
  val same_meta : meta -> meta -> bool
  (* Whether a term mentions a term metavariable, bound or not. *)
  val mentions_meta : term -> bool
  (* Whether a term names one of these unknowns. *)
  val mentions_any : meta list -> term -> bool
  (* The term with its unknowns, of terms and of types, numbered as they
     are met, whatever their names were, and its term unknowns in that
     order. *)
  val numbered : term -> term * meta list
  val is_tymeta : hol_type -> bool
  val same_tymeta : tymeta -> tymeta -> bool
  val is_eigen : store -> term -> bool
  (* Whether every eigenvariable of the term is one the metavariable may
     be bound to a term holding. *)
  val admits : store -> meta -> term -> bool
  (* The eigenvariables the metavariable was created allowed to hold. *)
  val allowed : store -> meta -> term list
  (* Whether the unbound metavariable may still be bound to the
     eigenvariable: it admits it, and so does every bound metavariable
     whose value holds the unbound one. *)
  val may_be : store -> meta -> term -> bool
  val ground : store -> store

  (* Persistent bindings support search-subtree diffs.  Each residue is
     normalized by [norm] when bound; metavariables in it that are bound
     later remain visible to dynamic pruning. *)
  val bindings : store ->
                 {terms : (meta * term) list,
                  types : (tymeta * hol_type) list}
  (* How many metavariables and type metavariables have a binding. *)
  val binding_count : store -> int
  (* Direct residues retain dependencies on metavariables bound later. *)
  val term_residue : store -> meta -> term option
  val type_residue : store -> tymeta -> hol_type option
  (* [new_bindings old new] returns the metavariables bound in [new]
     whose names had no binding in [old]. *)
  val new_bindings : store -> store -> {terms : meta list, types : tymeta list}
  (* Test for a newly bound metavariable satisfying either predicate. *)
  val exists_new_binding : {term : meta -> bool, ty : tymeta -> bool} ->
                           store -> store -> bool
  (* [denies_since selected old new]: a binding made since [old] leaves a
     selected metavariable of [old] unbound, but keeps from it an
     eigenvariable it could be bound to ([may_be]). *)
  val denies_since : (meta -> bool) -> store -> store -> bool
  (* Instantiate a theorem through the store's bindings. *)
  val instantiate_thm : store -> thm -> thm
end
