(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtReplayImport =
sig
  (* Bounded public application-path hint. Binder bodies remain opaque and
     every bucket hit still requires an exact physical-identity check. *)
  val pointer_code : int -> Term.term -> word
  (* [pointer_code] reduced modulo a positive bucket count. *)
  val pointer_bucket : int -> int -> Term.term -> int
  (* Same bounded programme with paid metadata observations, not a
     hash certificate or permission to use a native operand. *)
  val pointer_bucket_observed : (IntInf.int -> unit) -> int -> int ->
    Term.term -> int

  (* Exact free variables, visiting shared application nodes once. *)
  val FVL_dag : Term.term list -> Term.term HOLset.set ->
    Term.term HOLset.set

  (* Singleton queries reuse the kernel result for shared binders. *)
  val free_variables_dag : Term.term -> Term.term HOLset.set
  (* The caller admits native work before each shared binder is visited. *)
  val free_variables_dag_ordered : (Term.term -> unit) ->
    (Term.term * Term.term -> order) -> Term.term -> Term.term HOLset.set
  val free_variables_dag_using : (Term.term -> unit) -> Term.term ->
    Term.term HOLset.set
  val new_free_variable_cache : int -> Term.term -> Term.term HOLset.set
  val has_free_variables_dag : Term.term -> bool

  (* Count-only view: marker names may collide with free variables. Never
     use this view for binding, free-variable analysis or proof endpoints. *)
  val count_body : Term.term -> Term.term

  (* Exact native dest_abs names, with name-only clash handling. Caller
     must first bound the raw body and admit range-Type classification. *)
  val dest_abs_preserving_names : Term.term -> Term.term * Term.term

  (* The raw Term.term_size metric excludes the binder variable slot. *)
  val bounded_raw_size : int -> Term.term -> int option
  (* Count unfolded nodes, including a variable slot for each binder.
     Uses the count-only view without rebuilding binder bodies. *)
  val bounded_tree_size : int -> Term.term -> int option
  (* The SAME raw visitor, with a local notification before each count-only
     binder opening. No extra Type getter or semantic/FV opening grant. *)
  val bounded_raw_size_observing_binders :
    (unit -> unit) -> int -> Term.term -> int option
  (* Same metric; check the function Type before count-only opening of
     EVERY binder. The check must admit native classification of its range,
     not just its domain (standard count_body uses REFL/Beta at the range). *)
  val bounded_raw_size_with_type_check :
    (Type.hol_type -> unit) -> int -> Term.term -> int option
  (* Count binder slots and admit each count-only opening as above. *)
  val bounded_tree_size_with_type_check :
    (Type.hol_type -> unit) -> int -> Term.term -> int option
  (* Same visitor and metric, observing every actual public syntax visit. *)
  val bounded_raw_size_with_type_check_observed :
    {check_type:Type.hol_type -> unit,observe:unit -> unit,limit:int} ->
    Term.term -> int option


end
