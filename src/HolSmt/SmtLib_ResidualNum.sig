(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtLib_ResidualNum =
sig
  (* Prepare a conversion if an opaque application has a residual
     arithmetic argument, including in conditional value branches. The first
     argument preserves bound arithmetic when cvc5 relies on its opaque
     encoding for quantifier instantiation. *)
  val for_goal : bool -> (Term.term * Term.term list -> bool) ->
                 Term.term list -> Conv.conv option
end
