(* Copyright (c) 2026 The HOL4 contributors. *)

Theory cpcCore
Ancestors
  HolSmt integer real list pred_set cardinalityCore pair fcp words
Libs intLib RealField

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

Theorem int_tangent_difference[local]:
  (x * y - ((b * x + a * y) - a * b) : int) = (x - a) * (y - b)
Proof
  intLib.INT_RING_TAC
QED

Theorem real_tangent_difference[local]:
  (x * y - ((b * x + a * y) - a * b) : real) = (x - a) * (y - b)
Proof
  ACCEPT_TAC (RealField.REAL_RING
    “(x * y - ((b * x + a * y) - a * b) : real) = (x - a) * (y - b)”)
QED

Theorem int_tangent_order[local]:
  let tp = (b * x + a * y) - a * b : int in
  ((tp <= x * y) = (0 <= (x - a) * (y - b))) /\
  ((x * y <= tp) = ((x - a) * (y - b) <= 0))
Proof
  simp [LET_THM, GSYM int_tangent_difference,
        INT_SUB_LE, INT_LE_SUB_RADD]
QED

Theorem real_tangent_order[local]:
  let tp = (b * x + a * y) - a * b : real in
  ((tp <= x * y) = (0 <= (x - a) * (y - b))) /\
  ((x * y <= tp) = ((x - a) * (y - b) <= 0))
Proof
  simp [LET_THM, GSYM real_tangent_difference,
        REAL_SUB_LE, REAL_LE_SUB_RADD]
QED

Theorem int_non_strict_mul_sign[local]:
  ((0 <= (x * y : int)) = (0 <= x /\ 0 <= y \/ x <= 0 /\ y <= 0)) /\
  ((x * y <= 0) = (0 <= x /\ y <= 0 \/ x <= 0 /\ 0 <= y))
Proof
  simp [GSYM INT_NOT_LT, INT_MUL_SIGN_CASES] >> intLib.ARITH_TAC
QED

Theorem arith_mult_tangent_int[local]:
  !x y a b:int. !s.
    if s then
      (x * y >= (b * x + a * y) - a * b) =
      (x <= a /\ y <= b \/ x >= a /\ y >= b)
    else
      (x * y <= (b * x + a * y) - a * b) =
      (x <= a /\ y >= b \/ x >= a /\ y <= b)
Proof
  simp [LET_THM, SIMP_RULE bool_ss [LET_THM] int_tangent_order,
        int_non_strict_mul_sign, INT_GE, INT_SUB_LE, INT_LE_SUB_RADD] >>
  tautLib.TAUT_TAC
QED

Theorem arith_mult_tangent_real[local]:
  !x y a b:real. !s.
    if s then
      (x * y >= (b * x + a * y) - a * b) =
      (x <= a /\ y <= b \/ x >= a /\ y >= b)
    else
      (x * y <= (b * x + a * y) - a * b) =
      (x <= a /\ y >= b \/ x >= a /\ y <= b)
Proof
  simp [LET_THM, SIMP_RULE bool_ss [LET_THM] real_tangent_order,
        REAL_MUL_SIGN, real_ge, REAL_SUB_LE, REAL_LE_SUB_RADD] >>
  tautLib.TAUT_TAC
QED

Theorem arith_mult_tangent =
  CONJ arith_mult_tangent_int arith_mult_tangent_real

Theorem pairwise_cong:
  f = g ==> x = y ==> f x = g y
Proof
  simp[]
QED

Theorem distinct_true:
  ALL_DISTINCT (xs:'a list) ==> (ALL_DISTINCT xs = T)
Proof
  simp[]
QED

Theorem distinct_card_conflict:
  FINITE univ(:'a) /\ CARD univ(:'a) < LENGTH (xs:'a list) ==>
  (ALL_DISTINCT xs = F)
Proof
  rpt strip_tac >>
  CCONTR_TAC >> fs[] >>
  drule ALL_DISTINCT_CARD_LIST_TO_SET >> strip_tac >>
  ‘CARD (set xs) <= CARD univ(:'a)’ by (irule CARD_SUBSET >> simp[]) >>
  decide_tac
QED

Theorem univ_product_size:
  univ(:'a) HAS_SIZE m /\ univ(:'b) HAS_SIZE n ==>
  univ(:'a # 'b) HAS_SIZE (m * n)
Proof
  simp [CROSS_UNIV, HAS_SIZE, FINITE_CROSS, CARD_CROSS]
QED

Theorem finite_set_exp_card[local]:
  !B:'b set. FINITE B ==> !A:'a set. FINITE A ==>
    CARD (set_exp A B) = CARD A ** CARD B
Proof
  Induct_on ‘FINITE’ >> simp [EMPTY_set_exp] >> rpt strip_tac >>
  rename1 ‘CARD (set_exp A (e INSERT B)) = _’ >>
  ‘FINITE (set_exp A (e INSERT B))’ by simp[] >>
  ‘CARD (set_exp A (e INSERT B)) = CARD (A CROSS set_exp A B)’
    by metis_tac [exp_INSERT_cardeq, CARDEQ_CARD] >>
  simp [CARD_CROSS, CARD_INSERT, arithmeticTheory.EXP]
QED

Theorem univ_function_size:
  univ(:'a) HAS_SIZE m /\ univ(:'b) HAS_SIZE n ==>
  univ(:'a -> 'b) HAS_SIZE (n ** m)
Proof
  simp [HAS_SIZE, UNIV_fun_exp, finite_set_exp_card] >> metis_tac []
QED

Theorem univ_word_size:
  FINITE univ(:'a) ==> univ(:'a word) HAS_SIZE (2 ** dimindex(:'a))
Proof
  simp [HAS_SIZE, CARD_WORD]
QED

Theorem singleton_size:
  !x:'a. {x} HAS_SIZE 1
Proof
  simp [HAS_SIZE]
QED
