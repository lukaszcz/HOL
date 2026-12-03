(* Dependency-free policy algebra only. No ledger, ownership or default. *)
structure SmtReplayResourcePolicy :> SmtReplayResourcePolicy =
struct
  datatype limit = Uncapped | AtMost of IntInf.int
  type semantic_policy =
    {input_limit : limit, output_limit : limit, template_limit : limit}
  type recipe_policy =
    {template_limit : limit, index_limit : limit,
     operand_limit : limit, token_limit : limit}
  type graph_policy =
    {import_limit : limit, literal_limit : limit, binder_limit : limit,
     recipe_limits : recipe_policy}

  fun from_int n = AtMost (IntInf.fromInt n)
  fun semantic_from_ints {input_limit, output_limit, template_limit} =
    {input_limit = from_int input_limit,
     output_limit = from_int output_limit,
     template_limit = from_int template_limit}
  fun recipe_from_ints
      {template_limit, index_limit, operand_limit, token_limit} =
    {template_limit = from_int template_limit,
     index_limit = from_int index_limit,
     operand_limit = from_int operand_limit,
     token_limit = from_int token_limit}
  fun to_int_limit Uncapped = NONE
    | to_int_limit (AtMost n) = (SOME (IntInf.toInt n) handle Overflow => NONE)

  fun positive Uncapped = true
    | positive (AtMost n) = n > 0
  fun allows Uncapped amount = amount >= 0
    | allows (AtMost cap) amount = amount >= 0 andalso amount <= cap
  fun remaining Uncapped charged =
        if charged >= 0 then Uncapped else raise Domain
    | remaining (AtMost cap) charged =
        if charged >= 0 andalso charged <= cap then AtMost (cap - charged)
        else raise Domain
end
