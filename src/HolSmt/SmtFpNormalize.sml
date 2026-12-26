(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtFpNormalize =
struct
  local
    fun entry law =
      let
        val (head, arguments) = boolSyntax.strip_comb
          (boolSyntax.lhs (Thm.concl law))
      in (head, length arguments, Conv.REWR_CONV law) end

    val commutativity = List.map entry
      [smtfloatTheory.smtfp_add_comm,
       smtfloatTheory.smtfp_mul_comm,
       smtfloatTheory.smtfp_fma_comm]
  in
    (* Only the two commutative operands follow the rounding mode.
       The comparison preserves Term.compare order and memoizes DAG pairs
       for the lifetime of the traversal. *)
    fun operand_order () =
      let
        val compare = Susp.delay SmtReplayTermBridge.new_term_order
        fun out_of_order operands =
          Susp.force compare operands = GREATER
          handle error as Feedback.HOL_ERR detail =>
            if SmtResource.is_limit detail then false else raise error
      in fn application =>
        case application of
          (head, arguments as _ :: left :: right :: _) =>
            (case List.find (fn (operator, arity, _) =>
                Term.same_const head operator andalso
                length arguments = arity) commutativity of
               SOME (_, _, rewrite) =>
                 if out_of_order (left, right)
                 then SOME rewrite else NONE
             | NONE => NONE)
        | _ => NONE
      end
  end
end
