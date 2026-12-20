(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtLib_ResidualNum =
sig
  (* Prepare a conversion if an opaque application has a residual
     arithmetic argument. The conversion can be reused across the goal. *)
  val for_goal : (Term.term * Term.term list -> bool) -> Term.term list ->
                 Conv.conv option
end
