(* Copyright (c) 2026 The HOL4 contributors. *)

(* A decision procedure for closed SMT-LIB regular expressions, by Brzozowski
   derivatives.  Closed means that the strings and numbers in an expression
   are literals.  Every function raises HOL_ERR on other terms. *)

signature SmtRegLanDecide =
sig
  include Abbrev

  (* |- reglan_equiv r r', where r' is the normal form of r *)
  val normal_conv : term -> thm

  (* smt_in_re s r = T or F, for a literal string s *)
  val member_conv : conv
end
