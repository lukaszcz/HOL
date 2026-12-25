(* Copyright (c) 2026 The HOL4 developers. See COPYRIGHT for details. *)

signature SmtListedBits =
sig

  (* [whole_word w] is |- v2w [w ' (n - 1); ...; w ' 0] = w, where [w] is a
     word of numeral width n. *)
  val whole_word : Term.term -> Thm.thm

  (* The schemas that [conv] has proved, one of each form for a width. *)
  type schemas
  val new_schemas : unit -> schemas

  (* Rewrites a list of bits "v2w [b_(n-1); ...; b_0]" of the list's own
     width: the list of all bits of a word becomes that word, and any other
     list a tree of concatenations of one-bit words "if b then 1w else 0w".
     Raises [Conv.UNCHANGED] on every other term. *)
  val conv : schemas -> Conv.conv

end
