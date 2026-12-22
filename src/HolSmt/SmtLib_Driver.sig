(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-independent support for the command-line SMT-LIB drivers.  A
   driver is compiled whenever it runs; smtreplayheap preloads this module. *)

signature SmtLib_Driver =
sig

  (* The input file and the logic, optionally followed by one of [flags]:
     from the command line, else from the --extra data of 'hol run'. *)
  val arguments : string list -> string list

  (* A build heap has no active theory.  Native SMT datatypes create HOL
     types, so a driver establishes an ephemeral theory before it
     elaborates them. *)
  val ensure_theory : unit -> unit

  val conjunction : Term.term list -> Term.term

  (* The Z3 driver. *)

  type query = SmtLib_Parser.query_command
  type script = SmtLib_Parser.script_ast

  (* Unsupported command sequences of a script: [oracle] accepts any;
     [fold_left] says whether the solver knows seq.fold_left(i). *)
  val script_diagnostic : {oracle : bool, fold_left : bool} -> script ->
    string option
  (* Unsupported query sequences of the checked driver. *)
  val query_diagnostic : query list -> string option

  (* The goal of the first check-sat query, and the terms the logic
     fragment check inspects. *)
  val query_goal : query list -> Term.term list * Term.term
  val query_fragment_terms : query list -> Term.term list

  (* Response fields of echo commands. *)
  val echo_fields : script -> string list

  (* The final session of a script for a raw solver run, without commands
     that request responses beyond the check-sat result. *)
  val write_status_script : string * script -> TextIO.outstream -> unit

  (* The verdict in a raw solver output file, and whether an error line
     preceded it. *)
  val scan_raw_result : string -> (bool * SolverSpec.result) option

  datatype raw_observation =
      RawResult of SolverSpec.result
    | RawUnavailable

  type checked_query = {
    higher_order : bool,
    goal : Term.term list * Term.term,
    queries : query list,
    named_assertions : (string * Term.term) list,
    common_fields : string list
  }

  (* Outcome (PASS, FAIL or UNSUPPORTED) and fields of the checked prover
     on a query, compared with the raw solver's verdict. *)
  val checked_outcome :
    (Term.term list * Term.term -> SolverSpec.result) ->
    checked_query -> raw_observation -> string * string list

  (* Outcome and fields of one oracle verdict per check-sat query. *)
  val oracle_outcome :
    (Term.term list * Term.term -> SolverSpec.result) ->
    {logic : string, higher_order : bool, queries : query list,
     common_fields : string list} -> string * string list

end
