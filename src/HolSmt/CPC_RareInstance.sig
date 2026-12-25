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

  (* [conclusion definition rule arguments] is the conclusion of the instance
     of [rule] with [arguments], as cvc5 builds it, not yet in the normal form
     of the parser's reader.  [definition] gives the term of a name that the
     proof defines.  Such names stay as they are, except where the rule needs
     the operands of a list argument.  Raises HOL_ERR if the number of
     arguments is wrong or a list argument is not a list of its operator. *)
  val conclusion : (string -> raw_term option) -> string -> raw_term list ->
                   raw_term

end
