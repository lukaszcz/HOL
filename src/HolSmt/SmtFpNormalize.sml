(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtFpNormalize =
struct
  (* Choose names lazily, since a binder-free traversal needs no free-name
     inventory. Equivalent scopes use identical names for the same depth. *)
  fun binder_opener root =
    let
      val prefix = Susp.delay (fn () =>
        let
          val names = HOLset.foldl (fn (variable, names) =>
            #1 (Term.dest_var variable) :: names) []
            (SmtReplayImport.free_variables_dag root)
          fun choose prefix =
            if List.exists (String.isPrefix prefix) names then
              choose (prefix ^ "_")
            else prefix
        in choose "$fp_bound_" end)
    in fn depth => fn abstraction =>
      Term.dest_abs (Term.rename_bvar
        (Susp.force prefix ^ Int.toString depth) abstraction)
    end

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
    (* The commutative operands are the first two after the rounding mode.
       The comparison preserves Term.compare order and memoizes DAG pairs
       for the lifetime of the traversal. *)
    fun operand_order () =
      let
        val compare = Susp.delay
          (SmtReplayTermBridge.new_term_order_with_binder_order Term.compare)
      in fn application =>
        case application of
          (head, arguments as _ :: left :: right :: _) =>
            (case List.find (fn (operator, arity, _) =>
                Term.same_const head operator andalso
                length arguments = arity) commutativity of
               SOME (_, _, rewrite) =>
                 if Susp.force compare (left, right) = GREATER
                 then SOME rewrite else NONE
             | NONE => NONE)
        | _ => NONE
      end
  end
end
