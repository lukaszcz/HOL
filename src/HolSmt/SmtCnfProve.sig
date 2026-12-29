signature SmtCnfProve =
sig
  (* Refuted has conclusion F and only input clauses as hypotheses.
     Model is a closed native existential witness for the identical Boolean
     abstraction; it does not assert realizability of non-Boolean atoms.
     Unknown keeps the caller's existing solver and exception behavior. *)
  datatype result = Refuted of Thm.thm
    | Model of Thm.thm * (Term.term * bool) list | Unknown
  val prove_clauses : (Term.term * Thm.thm) Array.array -> result
  (* Flatten the conjunction in clause order, then append the given clauses.
     Stop building the inventory as soon as the native limit is exceeded. *)
  val prove_conjunction : Term.term * Term.term list -> result
  (* Keep native clause atoms and their values for a search client. *)
  val prove_conjunction_with_model : Term.term * Term.term list -> result
end
