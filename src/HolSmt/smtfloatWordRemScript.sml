(* Copyright (c) 2026 The HOL4 contributors. *)

Theory smtfloatWordRem
Ancestors
  smtfloatWordMul intreal integer real arithmetic smtfloat
Libs
  wordsLib intLib realLib

val _ = intLib.deprecate_int ();
open wordsTheory;
open integer_wordTheory;
open binary_ieeeTheory;
Theorem smtfp_fraction_bounds[local]:
  0 <= f /\ f < 1 ==>
  INT_FLOOR (&q + f) = &q /\
  (0 < f ==> INT_CEILING (&q + f) = &(q + 1))
Proof
  strip_tac >>
  conj_tac
  >- (rewrite_tac [INT_FLOOR, real_of_int_add, real_of_int_num] >>
      REAL_ASM_ARITH_TAC) >>
  strip_tac >>
  rewrite_tac [INT_CEILING', real_of_int_num, GSYM REAL_OF_NUM_ADD] >>
  REAL_ASM_ARITH_TAC
QED

Theorem smtfp_nearest_fraction[local]:
  0 <= f /\ f < 1 ==>
  smt_nearest_integer (&q + f) =
    if f < 1 / 2 \/ f = 1 / 2 /\ EVEN q then &q else &(SUC q)
Proof
  strip_tac >>
  drule_all (Q.INST [`q` |-> `q:num`] smtfp_fraction_bounds) >>
  strip_tac >>
  Cases_on `f = 0` >- fs [smt_nearest_integer_def] >>
  `0 < f` by REAL_ASM_ARITH_TAC >>
  `(&q + f) - &q = f` by REAL_ARITH_TAC >>
  `abs f = f` by (simp [abs] >> REAL_ASM_ARITH_TAC) >>
  `(2 * f < 1 <=> f < 1 / 2) /\
   (2 * f = 1 <=> f = 1 / 2)` by REAL_ARITH_TAC >>
  fs [smt_nearest_integer_def, ADD1] >>
  simp [abs] >> REAL_ASM_ARITH_TAC
QED

Theorem smtfp_nearest_fraction_neg[local]:
  0 <= f /\ f < 1 ==>
  smt_nearest_integer (-(&q + f)) = -smt_nearest_integer (&q + f)
Proof
  strip_tac >>
  Cases_on `f = 0`
  >- (fs [] >>
      rewrite_tac [GSYM real_of_int_num, GSYM real_of_int_neg] >>
      `!z. INT_FLOOR (real_of_int z) = z` by
        (rewrite_tac [INT_FLOOR, real_of_int_add] >> simp []) >>
      simp [smt_nearest_integer_def]) >>
  `0 < f` by REAL_ASM_ARITH_TAC >>
  drule_all (Q.INST [`q` |-> `q:num`] smtfp_fraction_bounds) >>
  strip_tac >>
  `-(&q + f) - -&(q + 1) = 1 - f` by
    (rewrite_tac [GSYM REAL_OF_NUM_ADD] >> REAL_ARITH_TAC) >>
  `abs (1 - f) = 1 - f` by (simp [abs] >> REAL_ASM_ARITH_TAC) >>
  `(1 - f < 1 / 2 <=> 1 / 2 < f) /\
    (1 - f = 1 / 2 <=> f = 1 / 2)` by REAL_ARITH_TAC >>
  `smt_nearest_integer (&q + f) =
     (if f < 1 / 2 \/ f = 1 / 2 /\ EVEN q then &q else &(SUC q))` by
    metis_tac [smtfp_nearest_fraction] >>
  asm_simp_tac std_ss [smt_nearest_integer_def, INT_FLOOR_NEG,
      INT_CEILING_NEG, real_of_int_neg, real_of_int_num, INT_ABS_NEG,
      INT_ABS_NUM, NUM_OF_INT, ADD1, EVEN_ADD, LET_THM] >>
  rpt (COND_CASES_TAC >> fs []) >> REAL_ASM_ARITH_TAC
QED

Theorem smtfp_rem_fraction[local]:
  0 < b ==>
  (&a / &b : real) = &(a DIV b) + &(a MOD b) / &b /\
  0 <= (&(a MOD b) / &b : real) /\ &(a MOD b) / &b < (1 : real) /\
  ((&(a MOD b) / &b : real) < 1 / 2 <=> 2 * (a MOD b) < b) /\
  ((&(a MOD b) / &b : real) = 1 / 2 <=> 2 * (a MOD b) = b)
Proof
  strip_tac >>
  `a = (a DIV b) * b + a MOD b` by simp [DIVISION] >>
  `a MOD b < b` by simp [MOD_LESS] >>
  `0 < (&b : real)` by simp [] >>
  `(&b : real) <> 0` by REAL_ASM_ARITH_TAC >>
  `(&a : real) = &(a DIV b) * &b + &(a MOD b)` by
    (qpat_x_assum `a = _` (fn th =>
       ACCEPT_TAC (REWRITE_RULE
         [GSYM REAL_OF_NUM_ADD, GSYM REAL_OF_NUM_MUL]
         (AP_TERM ``real_of_num : num -> real`` th)))) >>
  conj_tac
  >- (asm_simp_tac bool_ss [REAL_EQ_LDIV_EQ, REAL_ADD_RDISTRIB,
        REAL_DIV_RMUL] >> REAL_ASM_ARITH_TAC) >>
  asm_simp_tac bool_ss [REAL_LE_DIV, REAL_POS, REAL_LT_LDIV_EQ,
    REAL_EQ_LDIV_EQ, REAL_MUL_LID, REAL_OF_NUM_LT] >>
  `0 < (2 : real)` by simp [] >>
  ONCE_REWRITE_TAC [REAL_MUL_COMM] >>
  asm_simp_tac bool_ss [GSYM real_div, REAL_LT_RDIV_EQ, REAL_EQ_RDIV_EQ,
    REAL_MUL_LID, GSYM REAL_OF_NUM_MUL, REAL_OF_NUM_LT, REAL_OF_NUM_EQ] >>
  rewrite_tac [GSYM REAL_OF_NUM_LT, GSYM REAL_OF_NUM_EQ,
    GSYM REAL_OF_NUM_MUL] >> REAL_ASM_ARITH_TAC
QED

(* With a positive divisor the fractional part is the unsigned remainder
   divided by the divisor. Its comparison with a half and the low quotient
   bit determine the nearest integer and the centred remainder. *)
Theorem smtfp_nearest_remainder:
  0 < b ==>
  let q = a DIV b in
  let r = a MOD b in
  let down = (2 * r < b \/ 2 * r = b /\ EVEN q) in
    smt_nearest_integer (&a / &b) = (if down then &q else &(SUC q)) /\
    &a - &b * real_of_int (smt_nearest_integer (&a / &b)) =
      (if down then &r else &r - &b)
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  strip_assume_tac (MATCH_MP smtfp_rem_fraction
    (ASSUME ``0 < b:num``)) >>
  `smt_nearest_integer (&a / &b) =
   (if 2 * (a MOD b) < b \/ 2 * (a MOD b) = b /\ EVEN (a DIV b)
    then &(a DIV b) else &(SUC (a DIV b)))` by
    (qpat_x_assum `&a / &b = _` (fn th => once_rewrite_tac [th]) >>
     asm_simp_tac bool_ss [smtfp_nearest_fraction]) >>
  `a = (a DIV b) * b + a MOD b` by simp [DIVISION] >>
  `(&a : real) = &(a DIV b) * &b + &(a MOD b)` by
    (qpat_x_assum `a = _` (fn th =>
       ACCEPT_TAC (REWRITE_RULE
         [GSYM REAL_OF_NUM_ADD, GSYM REAL_OF_NUM_MUL]
         (AP_TERM ``real_of_num : num -> real`` th)))) >>
  asm_simp_tac bool_ss [real_of_int_num] >>
  rpt (COND_CASES_TAC >> asm_simp_tac bool_ss [real_of_int_num, ADD1,
    REAL_OF_NUM_ADD, REAL_ADD_LDISTRIB, REAL_MUL_RID]) >>
  rewrite_tac [GSYM REAL_OF_NUM_ADD] >> REAL_ASM_ARITH_TAC
QED

Theorem smtfp_nearest_ratio_neg:
  0 < b ==>
  smt_nearest_integer (-(&a / &b)) = -smt_nearest_integer (&a / &b)
Proof
  strip_tac >>
  strip_assume_tac (MATCH_MP smtfp_rem_fraction
    (ASSUME ``0 < b:num``)) >>
  qpat_x_assum `&a / &b = _` (fn th => once_rewrite_tac [th]) >>
  irule smtfp_nearest_fraction_neg >> asm_rewrite_tac []
QED

