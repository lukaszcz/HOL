signature SmtReplaySchemaBuilder =
sig
  type context
  val new_recent_context : unit -> context
  val application : context -> Term.term * Term.term -> Term.term
  (* One synchronous traversal with a stable resolver and declaration
     lifetime. Only completed physical IDs are retained. *)
  val node_ids_for_call : (Term.term -> int) -> Term.term -> int
  (* Positive physical hints for one owning replay declaration epoch.
     Reset this wrapper together with the resolver on signature changes. *)
  val node_ids_for_recent_replay :
    (Term.term -> int option) -> Term.term -> int option
  val node_ids_for_replay :
    (Term.term -> int option) -> Term.term -> int option

  type word_program =
    {key : Term.term, context : Term.term,
     aliases : (Term.term * Term.term) list,
     inputs : (Term.term,Term.term) Lib.subst,
     memo : (int,Term.term) Redblackmap.dict,
     cost : int, dag : int, id : Term.term -> int}
  val word_program :
    {decline : exn, word_width : Type.hol_type -> int,
     worth_sharing : int * Term.term * Term.term -> bool,
     equation : Term.term * Term.term -> Term.term} ->
    (int -> Type.hol_type -> Term.term) -> Term.term -> word_program
end
