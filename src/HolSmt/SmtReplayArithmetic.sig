(* Bounded operator obligations for the existing checked arithmetic workers. *)
signature SmtReplayArithmetic =
sig
  (* Keep admission exceptions terminal through nested fallback ladders;
     restore the exact primary exception at the outermost consumer scope.
     Without an active scope, propagation raises the primary directly. *)
  val with_admission_errors : (unit -> 'a) -> 'a
  (* Restore terminal admission errors inside each replay attempt. *)
  val replay_step : string -> ('a -> 'b) -> 'a -> 'b
  val propagate_admission_error : exn -> 'a
  (* Invocation-local syntax admission with the original primitive-Type
     allowance/diagnostic, without evaluating word dimensions. *)
  val with_native_source_limit : (Term.term -> unit) -> Term.term list ->
    ((Term.term -> unit) -> 'a) -> (unit -> 'a option) -> 'a

  val new_type_check : (unit -> unit) -> Type.hol_type -> unit
  (* Complete native obligation admission, including buried annotations. *)
  val new_term_check : {limit:int,observe:unit -> unit} -> Term.term -> unit
  (* The same admission, for a check kept over many terms that share
     subterms: admitted subterms are recorded and not walked again. *)
  val new_shared_term_check : int -> Term.term -> unit
end
