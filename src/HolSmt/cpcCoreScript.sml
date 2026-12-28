(* Copyright (c) 2026 The HOL4 contributors. *)

Theory cpcCore
Ancestors HolSmt

Theorem xor_elim1:
  xor p q ==> p \/ q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem xor_elim2:
  xor p q ==> ~p \/ ~q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem not_xor_elim1:
  ~xor p q ==> p \/ ~q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem not_xor_elim2:
  ~xor p q ==> ~p \/ q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem arrays_read_over_write_contra:
  ~(((i:'a) =+ (e:'b)) a j = a j) ==> j = i
Proof
  metis_tac [HolSmtTheory.z3_array_store_select_other]
QED

Theorem sets_singleton_inj:
  {a:'a} = {b} ==> a = b
Proof
  simp [pred_setTheory.EXTENSION] >> metis_tac []
QED

Theorem quant_miniscope_ite:
  (!x:'a. if a then f x else g x) =
  (if a then (!x. f x) else (!x. g x))
Proof
  Cases_on ‘a’ >> simp[]
QED
