(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtLib_CarrierLetBindings =
sig
  type 'term operations =
    {dest_abs : 'term -> 'term * 'term,
     dest_let : 'term -> 'term * 'term,
     dest_plet : 'term -> 'term * 'term * 'term,
     strip_pabs : 'term -> 'term list * 'term,
     list_mk_comb : 'term * 'term list -> 'term,
     is_let : 'term -> bool,
     is_syntax_error : exn -> bool,
     not_a_let : unit -> exn}

  (* The stock simple/paired/parallel-let fallback and function-binding
     fixup, with the carrier's own syntax and construction callbacks.
     Only exceptions accepted by is_syntax_error trigger fallback or final
     error normalization. A graph adapter must recognize its private syntax
     mismatch exception, never arbitrary guard, budget or native failures.
     The Term adapter can retain the stock HOL_ERR policy and callbacks.
     Unequal parallel binding/value counts produce not_a_let directly.
     This helper creates no source, theorem or graph authority. *)
  val dest_anylet : 'term operations -> 'term ->
    ('term * 'term) list * 'term
end
