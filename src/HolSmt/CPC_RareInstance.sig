(* Instances of cvc5's rewrite rules, built as the unelaborated terms of a
   CPC proof. *)

signature CPC_RareInstance =
sig

  datatype raw_term =
      RawAtom of string
    | RawList of raw_term list

  (* Reads one term from CPC proof tokens. *)
  val read_raw_term : (unit -> string) -> raw_term

  (* CPC operators that cvc5 declares variadic and whose list of one operand
     is that operand. *)
  val cpc_nary_operators : string list

  (* Is this the name of a rewrite rule of CPC_RareRules? *)
  val is_rule : string -> bool

  (* [conclusion definition rule arguments] is the raw conclusion of the
     rewrite instance. [definition] supplies a named list's raw syntax and
     an operation to keep each of its operands in its declaration context.
     Raises HOL_ERR if an argument is missing or has the wrong list shape. *)
  val conclusion : (string -> (raw_term * (raw_term -> raw_term)) option) ->
                   string -> raw_term list -> raw_term

end
