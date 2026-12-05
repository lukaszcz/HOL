(* Copyright (c) 2026 The HOL4 contributors. *)
structure Z3_HypothesisPresenceTests =
struct

open HolKernel testutils

fun run () =
  let
    val _ = tprint "Z3 open-hypothesis free variables"
    val has_free_variables =
      Z3_ProofReplay.hypothesis_has_free_variables_for_test
    val p = Term.mk_var ("presence_p", Type.bool)
    val q = Term.mk_var ("presence_q", Type.bool)
    val same_name = Term.mk_var ("presence_p", numSyntax.num)
    fun shared 0 term = term
      | shared n term =
          let val child = shared (n - 1) term
          in boolSyntax.mk_conj (child, child) end
    (* Preserve the shared body in both kernel representations. *)
    fun shared_binder depth leaf =
      let val body = shared depth leaf in
        if Thm.kernelid = "expknl" then
          Term.mk_abs (p, boolSyntax.mk_conj (p, body))
        else
          let val hole = Term.mk_var ("presence_body", Type.bool) in
            Term.subst [{redex = hole, residue = body}]
              (Term.mk_abs (p, boolSyntax.mk_conj (p, hole)))
          end
      end
    (* The depth-19 bodies exceed the old two-million-node binder bound.
       The depth-80 body must stay opaque because it has an exposed witness
       in the surrounding application. *)
    val open_binder = shared_binder 19 q
    val closed_binder = shared_binder 19 boolSyntax.T
    val deep = shared 80 p
    val mixed = boolSyntax.mk_conj
      (Term.mk_comb (shared_binder 80 boolSyntax.T, boolSyntax.T), q)
    fun check (term, expected) =
      ignore (assert (fn answer => answer = expected)
        (has_free_variables term))
    val _ = List.app check
      [(p, true), (boolSyntax.T, false), (boolSyntax.F, false),
       (boolSyntax.mk_conj (p, q), true), (deep, true),
       (Term.mk_abs (p, p), false), (Term.mk_abs (p, q), true),
       (Term.mk_abs (p, Term.mk_abs (q, p)), false),
       (Term.mk_abs (p, same_name), true),
       (open_binder, true), (closed_binder, false), (mixed, true)]
    val theorem = Z3_ProofReplay.hypothesis_theorem_for_test mixed
    val _ = assert (Term.aconv mixed) (Thm.concl theorem)
    val _ = assert (fn hypotheses => HOLset.equal
      (HOLset.singleton Term.compare mixed, hypotheses)) (Thm.hypset theorem)
    val name = "presence_stale_const"
    val _ = Theory.new_constant (name, Type.bool)
    val retired = Term.prim_mk_const
      {Name = name, Thy = Theory.current_theory ()}
    val _ = Theory.delete_const name
    val _ = check (retired, false)
    val _ = check (boolSyntax.mk_conj (p, retired), true)
    val _ = Count.counting_thms true
    val prior = Count.thm_count ()
    val _ = Portable.finally (fn () => Count.counting_thms false)
      (fn () =>
        (check (deep, true);
         assert (fn n => n = prior) (Count.thm_count ());
         ())) ()
  in OK () end

end
