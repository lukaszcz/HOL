(* Copyright (c) 2026 The HOL4 contributors. *)

(* A decision procedure for closed SMT-LIB regular expressions, by Brzozowski
   derivatives.  Closed means that the strings and numbers in an expression
   are literals.  Every function raises HOL_ERR on other terms; for a relation
   that does not hold, the message names a shortest separating word. *)

signature SmtRegLanDecide =
sig
  include Abbrev

  (* |- reglan_equiv r r', where r' is the normal form of r.  Expressions that
     differ only in the order, grouping and repetition of the operands of
     their unions and intersections have the same normal form, in this call
     and any other. *)
  val normal_conv : term -> thm

  (* |- reglan_equiv r s *)
  val equiv_prove : term * term -> thm

  (* |- !u. re_lang r u ==> re_lang s u *)
  val subset_prove : term * term -> thm

  (* smt_in_re s r = T or F, for a literal string s *)
  val member_conv : conv
end
