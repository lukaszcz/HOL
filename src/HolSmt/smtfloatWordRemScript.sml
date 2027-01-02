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

(* Align both significands at the smaller unpacked exponent.  Z3 keeps a
   fixed-width copy of the shifted dividend and can discard high bits.  The
   separate dividend word below has enough bits for the full shift. *)
Definition smtfp_word_rem_operands_def:
  smtfp_word_rem_operands (sigx : 'm word) (expx : 'c word)
      (sigy : 'm word) (expy : 'c word) (shape : 'd word) =
    let less = (expx < expy) in
    let dividend =
      (if less then (w2w sigx : 'd word)
       else smtfp_word_lsl_bv (w2w sigx : 'd word) (expx - expy))
      << 3 in
    let divisor =
      (if less then
         smtfp_word_lsl_bv (w2w sigy : 'd word) (expy - expx)
       else (w2w sigy : 'd word)) << 3 in
      (dividend, divisor)
End

(* The same operands feed one unsigned quotient and remainder.  Comparison
   against divisor - residue cannot overflow, including at the maximum
   supported exponent gap. *)
Definition smtfp_word_rem_quotrem_def:
  smtfp_word_rem_quotrem (dividend : 'd word) (divisor : 'd word) =
    let quotient = dividend // divisor in
    let residue = word_mod dividend divisor in
    let complement = divisor - residue in
    let up = (complement <+ residue \/
              (complement = residue /\ word_lsb quotient)) in
      (up, if up then complement else residue)
End

Definition smtfp_word_rem_fields_wide_def:
  smtfp_word_rem_fields_wide (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('m # 's # 'd # 'h # 'c) itself) :
      word1 # 'w word # 't word =
    let xzero = (ex = 0w /\ fx = 0w) in
    let yzero = (ey = 0w /\ fy = 0w) in
    if smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy \/
       ex = UINT_MAXw \/ yzero then (0w, UINT_MAXw, 1w)
    else if ey = UINT_MAXw \/ xzero then (sx, ex, fx)
    else
      let (sigx, expx) = smtfp_word_unpack ex fx :
        'm word # 'c word in
      let (sigy, expy) = smtfp_word_unpack ey fy :
        'm word # 'c word in
      let (dividend, divisor) =
        smtfp_word_rem_operands sigx expx sigy expy
          (ARB : 'd word) in
      let (up, magnitude) =
        smtfp_word_rem_quotrem dividend divisor in
      if magnitude = 0w then (sx, 0w, 0w)
      else
        let sign = if up then ~sx else sx in
        let exponent = if expx < expy then expx else expy in
        let (e, f) = smtfp_word_round_fields RNE sign
          (w2w magnitude : 's word) exponent (ARB : 'h word) in
          (sign, e, f)
End

Definition smtfp_word_rem_wide_def:
  smtfp_word_rem_wide (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('m # 's # 'd # 'h # 'c) itself) : ('t,'w) smtfp =
    let (sign, exponent, fraction) =
      smtfp_word_rem_fields_wide sx ex fx sy ey fy widths in
      smtfp_bits sign exponent fraction
End

Theorem smtfp_nearest_remainder_small:
  0 < b /\ 2 * a < b ==>
  smt_nearest_integer (&a / &b) = 0 /\
  &a - &b * real_of_int (smt_nearest_integer (&a / &b)) = &a
Proof
  strip_tac >>
  `a < b` by decide_tac >>
  mp_tac (Q.INST [`a` |-> `a`, `b` |-> `b`]
    (SPEC_ALL smtfp_nearest_remainder)) >>
  asm_simp_tac bool_ss [LET_THM, LESS_DIV_EQ_ZERO, LESS_MOD,
    EVEN, real_of_int_num, REAL_MUL_RZERO, REAL_SUB_RZERO]
QED

Theorem smtfp_nearest_remainder_half:
  0 < b /\ 2 * a <= b ==>
  smt_nearest_integer (&a / &b) = 0
Proof
  strip_tac >>
  `a < b` by decide_tac >>
  `2 * a < b \/ 2 * a = b` by decide_tac >>
  mp_tac (Q.INST [`a` |-> `a`, `b` |-> `b`]
    (SPEC_ALL smtfp_nearest_remainder)) >>
  asm_simp_tac bool_ss [LET_THM, LESS_DIV_EQ_ZERO, LESS_MOD,
    EVEN, real_of_int_num]
QED

Theorem smtfp_word_rem_quotrem_value:
  0 < B /\ A < dimword (:'d) /\ B < dimword (:'d) ==>
  let q = A DIV B in
  let r = A MOD B in
  let up = (B - r < r \/ B - r = r /\ ODD q) in
    smtfp_word_rem_quotrem (n2w A : 'd word) (n2w B) =
      (up, n2w (if up then B - r else r))
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  `A MOD B < B /\ A DIV B < dimword (:'d)` by
    (conj_tac >- simp [MOD_LESS] >>
     irule LESS_EQ_LESS_TRANS >> qexists_tac `A` >>
     asm_simp_tac bool_ss [DIV_LESS_EQ, ZERO_LT_EXP]) >>
  `B - A MOD B < dimword (:'d)` by decide_tac >>
  `w2n (n2w A : 'd word) = A /\ w2n (n2w B : 'd word) = B` by
    simp [LESS_MOD] >>
  `((n2w A : 'd word) // n2w B) = n2w (A DIV B)` by
    simp [word_div_def, LESS_MOD] >>
  `word_mod (n2w A : 'd word) (n2w B) = n2w (A MOD B)` by
    simp [word_mod_def, LESS_MOD] >>
  `(n2w (A MOD B) : 'd word) <=+ n2w B` by
    simp [WORD_LS, LESS_MOD] >>
  `A MOD B <= B` by decide_tac >>
  `((n2w B : 'd word) - n2w (A MOD B)) = n2w (B - A MOD B)` by
    (asm_simp_tac std_ss [n2w_sub] >> decide_tac) >>
  asm_simp_tac bool_ss [smtfp_word_rem_quotrem_def, LET_THM,
    word_lsb_n2w, WORD_LO, w2n_n2w, LESS_MOD] >>
  BETA_TAC >>
  Cases_on `B - A MOD B < A MOD B` >>
  Cases_on `B - A MOD B = A MOD B` >>
  simp [WORD_LO]
QED

Theorem smtfp_word_rem_quotrem_one:
  0 < ny /\ ny < nx /\ nx < 2 * ny /\
  8 * nx < dimword (:'d) /\ 16 * ny < dimword (:'d) ==>
  smtfp_word_rem_quotrem
    (n2w (8 * nx) : 'd word) (n2w (16 * ny)) =
    (T, n2w (8 * (2 * ny - nx)))
Proof
  strip_tac >>
  `8 * nx < 16 * ny /\
   0 < 16 * ny /\
   16 * ny - 8 * nx < 8 * nx` by decide_tac >>
  mp_tac (Q.INST [`A` |-> `8 * nx`, `B` |-> `16 * ny`]
    (SPEC_ALL smtfp_word_rem_quotrem_value)) >>
  asm_simp_tac bool_ss [LET_THM, LESS_DIV_EQ_ZERO, LESS_MOD] >>
  BETA_TAC >>
  `16 * ny - 8 * nx = 8 * (2 * ny - nx)` by decide_tac >>
  asm_simp_tac bool_ss []
QED

Theorem smtfp_word_rem_operands_words:
  let kx = if expx < expy then 0 else w2n (expx - expy) in
  let ky = if expx < expy then w2n (expy - expx) else 0 in
  smtfp_word_rem_operands (sigx : 'm word) (expx : 'c word)
    sigy expy (ARB : 'd word) =
  (n2w (w2n sigx * 2 ** (kx + 3)),
   n2w (w2n sigy * 2 ** (ky + 3)))
Proof
  simp_tac bool_ss [smtfp_word_rem_operands_def, LET_THM] >>
  BETA_TAC >>
  Cases_on `expx < expy` >>
  asm_simp_tac bool_ss [smtfloatReplayWordTheory.smtfp_word_lsl_bv_exact,
    w2w_def,
    WORD_MUL_LSL, word_mul_n2w, EXP_ADD, EXP_0] >>
  simp_tac bool_ss [MULT_CLAUSES, pairTheory.PAIR_EQ] >>
  rpt conj_tac >> AP_TERM_TAC >>
  CONV_TAC (AC_CONV (MULT_ASSOC, MULT_COMM))
QED

Theorem smtfp_rem_shift_capacity:
  n < 2 ** m /\ m + k + 3 <= dimindex (:'d) ==>
  n * 2 ** (k + 3) < dimword (:'d)
Proof
  strip_tac >>
  `n * 2 ** (k + 3) < 2 ** m * 2 ** (k + 3)` by
    simp [LT_MULT_RCANCEL] >>
  `2 ** m * 2 ** (k + 3) = 2 ** (m + k + 3)` by
    simp [EXP_ADD] >>
  `2 ** (m + k + 3) <= 2 ** dimindex (:'d)` by
    simp [EXP_BASE_LE_MONO] >>
  simp [dimword_def] >> decide_tac
QED

Theorem smtfp_word_rem_operands_value:
  let kx = if expx < expy then 0 else w2n (expx - expy) in
  let ky = if expx < expy then w2n (expy - expx) else 0 in
  let A = w2n (sigx : 'm word) * 2 ** (kx + 3) in
  let B = w2n (sigy : 'm word) * 2 ** (ky + 3) in
  A < dimword (:'d) /\ B < dimword (:'d) ==>
  let (dividend, divisor) =
    smtfp_word_rem_operands sigx (expx : 'c word) sigy expy
      (ARB : 'd word) in
    w2n dividend = A /\ w2n divisor = B
Proof
  simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  strip_tac >>
  rewrite_tac [SIMP_RULE bool_ss [LET_THM]
    smtfp_word_rem_operands_words] >>
  simp_tac bool_ss [pairTheory.UNCURRY] >> BETA_TAC >>
  asm_simp_tac bool_ss [pairTheory.FST, pairTheory.SND,
    w2n_n2w, LESS_MOD]
QED

Theorem smtfp_rem_magnitude_bound:
  0 < B ==>
  let r = A MOD B in
  let up = (B - r < r \/ B - r = r /\ ODD (A DIV B)) in
  let magnitude = if up then B - r else r in
    magnitude <= A /\ magnitude < B
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  `A MOD B < B /\ A MOD B <= A` by
    simp [MOD_LESS, MOD_LESS_EQ] >>
  Cases_on `B - A MOD B < A MOD B` >>
  Cases_on `B - A MOD B = A MOD B` >>
  simp [] >> decide_tac
QED

Theorem smtfp_rem_i2w_sub[local]:
  (i2w i : 'c word) - i2w j = i2w (i - j)
Proof
  rewrite_tac [word_sub_def, WORD_NEG_MUL, MULT_MINUS_ONE,
    word_i2w_add, int_sub]
QED

Theorem smtfp_rem_word_difference:
  w2i (x : 'c word) = w2i y + &k /\ k < dimword (:'c) ==>
  w2n (x - y) = k
Proof
  strip_tac >>
  `x - y = i2w (w2i x - w2i y)` by
    (rewrite_tac [GSYM smtfp_rem_i2w_sub, i2w_w2i]) >>
  `w2i x - w2i y = &k` by intLib.ARITH_TAC >>
  asm_simp_tac bool_ss [i2w_pos, w2n_n2w, LESS_MOD]
QED

Theorem smtfp_rem_exponent_gaps:
  w2i (expx : 'c word) = &ax - &bx /\
  w2i (expy : 'c word) = &ay - &by /\
  0 < ax /\ ax <= 2 * N /\ 0 < ay /\ ay <= 2 * N /\
  N <= bx /\ bx <= N + t /\
  N <= by /\ by <= N + t /\
  2 * (N + t) <= INT_MIN (:'c) ==>
  (expx < expy <=> ax + by < ay + bx) /\
  (expx < expy ==>
    w2n (expy - expx) = ay + bx - (ax + by)) /\
  (~(expx < expy) ==>
    w2n (expx - expy) = ax + by - (ay + bx))
Proof
  strip_tac >>
  `expx < expy <=> ax + by < ay + bx` by
    (rewrite_tac [WORD_LTi] >>
     asm_rewrite_tac [GSYM INT_ADD, GSYM INT_LT] >>
     intLib.ARITH_TAC) >>
  `dimword (:'c) = 2 * INT_MIN (:'c)` by
    simp [dimword_IS_TWICE_INT_MIN] >>
  asm_rewrite_tac [] >>
  Cases_on `ax + by < ay + bx` >> asm_rewrite_tac []
  >- (`ay + bx - (ax + by) < dimword (:'c)` by decide_tac >>
      `w2i expy = w2i expx + &(ay + bx - (ax + by))` by
        (asm_rewrite_tac [GSYM INT_ADD] >> intLib.ARITH_TAC) >>
      irule smtfp_rem_word_difference >> asm_rewrite_tac []) >>
  `ax + by - (ay + bx) < dimword (:'c)` by decide_tac >>
  `w2i expx = w2i expy + &(ax + by - (ay + bx))` by
    (asm_rewrite_tac [GSYM INT_ADD] >> intLib.ARITH_TAC) >>
  irule smtfp_rem_word_difference >> asm_rewrite_tac []
QED

Theorem smtfp_rem_dividend_capacity:
  dimindex (:'m) = t + 1 /\
  2 * N + 2 * t + 5 <= dimindex (:'d) /\
  kx <= 2 * N + t /\ ky <= 2 * N + t ==>
  w2n (sigx : 'm word) * 2 ** (kx + 3) < dimword (:'d) /\
  w2n (sigy : 'm word) * 2 ** (ky + 3) < dimword (:'d)
Proof
  strip_tac >>
  `w2n sigx < 2 ** dimindex (:'m) /\
   w2n sigy < 2 ** dimindex (:'m)` by
    simp [GSYM dimword_def, w2n_lt] >>
  conj_tac >> irule smtfp_rem_shift_capacity >>
  qexists_tac `dimindex (:'m)` >>
  asm_rewrite_tac [] >> decide_tac
QED

Theorem smtfp_rem_sign_scale[local]:
  (if nx then -(x * c) else x * c) -
  (if ny then -(y * c) else y * c) *
  (if nx = ny then n else -n) =
  (if nx then -((x - y * n) * c) else (x - y * n) * c)
Proof
  Cases_on `nx` >> Cases_on `ny` >> simp [] >>
  (fn (asl,g) => ACCEPT_TAC (RealField.REAL_FIELD g) (asl,g))
QED

Theorem smtfp_rem_scaled_ratio[local]:
  0 < B /\ c <> (0 : real) ==>
  (if nx then -(&A * c) else &A * c) /
  (if ny then -(&B * c) else &B * c) =
  (if nx = ny then &A / &B else -(&A / &B))
Proof
  strip_tac >>
  `(&B : real) <> 0` by simp [] >>
  `(&A * c : real) / (&B * c) = &A / &B` by
    (irule (RealField.REAL_FIELD
      ``(y:real) <> 0 /\ c <> 0 ==> x * c / (y * c) = x / y``) >>
     asm_rewrite_tac []) >>
  Cases_on `nx` >> Cases_on `ny` >>
  asm_simp_tac std_ss [REAL_DIV_LNEG, REAL_DIV_RNEG,
    REAL_NEG_NEG]
QED

Theorem smtfp_rem_scaled_value:
  0 < B /\ c <> (0 : real) ==>
  let n = smt_nearest_integer (&A / &B) in
  let r = A MOD B in
  let down = (2 * r < B \/ 2 * r = B /\ EVEN (A DIV B)) in
  let centered = (if down then &r else &r - &B : real) in
  let xv = (if nx then -(&A * c) else &A * c) in
  let yv = (if ny then -(&B * c) else &B * c) in
  xv - yv * real_of_int (smt_nearest_integer (xv / yv)) =
    (if nx then -(centered * c) else centered * c)
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  qabbrev_tac `n = smt_nearest_integer (&A / &B)` >>
  `smt_nearest_integer
    ((if nx then -(&A * c) else &A * c) /
     (if ny then -(&B * c) else &B * c)) =
     (if nx = ny then n else -n)` by
    (asm_simp_tac bool_ss [smtfp_rem_scaled_ratio, Abbr `n`] >>
     Cases_on `nx = ny` >>
     asm_simp_tac bool_ss [smtfp_nearest_ratio_neg]) >>
  `(&A : real) - &B * real_of_int n =
     (if 2 * (A MOD B) < B \/
         2 * (A MOD B) = B /\ EVEN (A DIV B)
      then &(A MOD B) else &(A MOD B) - &B)` by
    (qunabbrev_tac `n` >>
     mp_tac (Q.INST [`a` |-> `A`, `b` |-> `B`]
       (SPEC_ALL smtfp_nearest_remainder)) >>
     asm_simp_tac bool_ss [LET_THM] >> BETA_TAC >>
     simp []) >>
  `real_of_int (if nx = ny then n else -n) =
   (if nx = ny then real_of_int n else -real_of_int n)` by
    (Cases_on `nx = ny` >> simp [real_of_int_neg]) >>
  asm_rewrite_tac [smtfp_rem_sign_scale] >>
  asm_rewrite_tac []
QED

Theorem smtfp_rem_rescale:
  a + v = u + b + k ==>
  &(n * 2 ** (k + 3)) * 2 pow u / 2 pow (v + t + 3) =
  &n * 2 pow a / 2 pow (b + t)
Proof
  strip_tac >>
  rewrite_tac [GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW] >>
  irule (RealField.REAL_FIELD
    ``(p:real) <> 0 /\ q <> 0 /\
      (n * s * u) * p = (n * a) * q ==>
      (n * s * u) / q = (n * a) / p``) >>
  simp [] >>
  DISJ2_TAC >>
  rewrite_tac [GSYM REAL_POW_ADD] >>
  AP_TERM_TAC >> decide_tac
QED

Theorem smtfp_rem_canon_value[local]:
  float_value (canon <| Sign := s; Exponent := e; Significand := f |>) =
  if smtfp_nan_pattern e f then NaN
  else if e = UINT_MAXw then Infinity
  else Float (float_to_real <| Sign := s; Exponent := e;
                             Significand := f |>)
Proof
  Cases_on `smtfp_nan_pattern e f` >> simp [canon_def] >>
  Cases_on `e = UINT_MAXw` >>
  gvs [binary_ieeeTheory.float_value_def, smtfp_nan_pattern_def]
QED

Theorem smtfp_rem_canon_zero[local]:
  canon <|Sign := s; Exponent := 0w : 'w word;
          Significand := 0w : 't word|> =
  <|Sign := s; Exponent := 0w; Significand := 0w|>
Proof
  simp [canon_def, float_is_nan_def, float_value_def]
QED

Theorem smtfp_rem_canon_qnan[local]:
  canon (float_canon_qnan : ('t,'w) float) = float_canon_qnan
Proof
  simp [canon_def, float_is_nan_def, float_value_def,
    float_canon_qnan_def]
QED

Theorem smtfp_rem_canon_sign[local]:
  ~smtfp_nan_pattern e f ==>
  (canon <|Sign := s; Exponent := e; Significand := f|>).Sign = s
Proof
  Cases_on `e = UINT_MAXw` >> Cases_on `f = 0w` >>
  fs [canon_def, float_is_nan_def, float_value_def,
    smtfp_nan_pattern_def]
QED

Theorem smtfp_rem_bits_cases[local]:
  smtfp_rem (smtfp_bits sx (ex : 'w word) (fx : 't word))
            (smtfp_bits sy ey fy) =
    let xzero = (ex = 0w /\ fx = 0w) in
    let yzero = (ey = 0w /\ fy = 0w) in
    if smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy \/
       ex = UINT_MAXw \/ yzero then smtfp_bits 0w UINT_MAXw 1w
    else if ey = UINT_MAXw then smtfp_bits sx ex fx
    else SmtFp (canon (smt_float_round RNE (sx = 1w)
      (let x = float_to_real
         <| Sign := sx; Exponent := ex; Significand := fx |> in
       let y = float_to_real
         <| Sign := sy; Exponent := ey; Significand := fy |> in
       x - y * real_of_int (smt_nearest_integer (x / y)))))
Proof
  qabbrev_tac `x = <|Sign := sx; Exponent := ex; Significand := fx|>` >>
  qabbrev_tac `y = <|Sign := sy; Exponent := ey; Significand := fy|>` >>
  `float_value (canon x) =
    if smtfp_nan_pattern ex fx then NaN
    else if ex = UINT_MAXw then Infinity else Float (float_to_real x)` by
    simp [Abbr `x`, smtfp_rem_canon_value] >>
  `float_value (canon y) =
    if smtfp_nan_pattern ey fy then NaN
    else if ey = UINT_MAXw then Infinity else Float (float_to_real y)` by
    simp [Abbr `y`, smtfp_rem_canon_value] >>
  `(float_to_real x = 0 <=> ex = 0w /\ fx = 0w) /\
   (float_to_real y = 0 <=> ey = 0w /\ fy = 0w)` by
    (qunabbrev_tac `x` >> qunabbrev_tac `y` >>
     map_every wordsLib.Cases_on_word_value [`sx`, `sy`] >>
     simp [float_to_real_EQ0, float_plus_zero_def,
       float_minus_zero_def, float_negate_def,
       float_component_equality]) >>
  `smtfp_bits 0w (UINT_MAXw : 'w word) (1w : 't word) =
   smtfp_nan` by (irule smtfp_bits_nan >> simp []) >>
  rewrite_tac [smtfp_rem_def, smtfp_rep_bits,
    float_rem_def, LET_THM] >> BETA_TAC >>
  Cases_on `smtfp_nan_pattern ex fx` >>
  Cases_on `smtfp_nan_pattern ey fy` >>
  Cases_on `ex = UINT_MAXw` >> Cases_on `ey = UINT_MAXw` >>
  Cases_on `ex = 0w /\ fx = 0w` >>
  Cases_on `ey = 0w /\ fy = 0w` >>
  map_every wordsLib.Cases_on_word_value [`sx`, `sy`] >>
  fs [Abbr `x`, Abbr `y`, smtfp_bits_def, smtfp_nan_def,
    smt_float_round_zero, REAL_DIV_LZERO,
    float_plus_zero_def, float_minus_zero_def,
    float_negate_def, EVAL ``(-1w : word1)``] >>
  Cases_on `ey = 0w /\ fy = 0w` >>
  asm_simp_tac bool_ss [boolTheory.COND_RAND] >>
  asm_simp_tac (srw_ss()) [smtfp_rem_canon_zero,
    smtfp_rem_canon_qnan, smtfp_rem_canon_sign]
QED

Theorem smtfp_rem_round_capacity[local]:
  dimindex (:'s) = dimindex (:'t) + 5 /\
  0 < INT_MAX (:'w) /\
  2 * (INT_MAX (:'w) + dimindex (:'t) + 3) <= INT_MIN (:'c) /\
  w2i (exp : 'c word) = &a - &b /\
  0 < a /\ a <= 2 * INT_MAX (:'w) /\
  INT_MAX (:'w) <= b /\ b <= INT_MAX (:'w) + dimindex (:'t) /\
  0 < n /\ n < dimword (:'s) ==>
  smtfp_word_round_capacity (:'t # 'w) exp
    (dimindex (:'s) - 1 - LOG2 n) /\
  w2i exp <= &INT_MAX (:'w)
Proof
  strip_tac >>
  `LOG2 n < dimindex (:'s)` by
    (fs [dimword_def, bitTheory.LT_TWOEXP]) >>
  `dimindex (:'s) - 1 = dimindex (:'t) + 4` by
    (asm_simp_tac arith_ss [] >> decide_tac) >>
  `dimindex (:'s) - 1 - LOG2 n <= dimindex (:'t) + 4` by
    (asm_rewrite_tac [] >> simp [arithmeticTheory.SUB_LESS_EQ]) >>
  `words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1 /\
   dimword (:'c) = 2 * words$INT_MIN (:'c)` by
    simp [wordsTheory.INT_MAX_def, dimword_IS_TWICE_INT_MIN] >>
  simp_tac bool_ss
    [smtfloatWordRoundTheory.smtfp_word_round_capacity_def] >>
  rpt conj_tac
  >- decide_tac
  >- decide_tac
  >- (asm_rewrite_tac [integer_wordTheory.INT_MIN_def,
        integer_wordTheory.INT_MAX_def] >>
      rewrite_tac [GSYM INT_ADD, GSYM INT_SUB] >>
      intLib.ARITH_TAC) >>
  asm_rewrite_tac [GSYM INT_SUB] >> intLib.ARITH_TAC
QED

Theorem smtfp_rem_up_down:
  0 < B ==>
  let r = A MOD B in
  let up = (B - r < r \/ B - r = r /\ ODD (A DIV B)) in
  let down = (2 * r < B \/ 2 * r = B /\ EVEN (A DIV B)) in
    up = ~down
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  `A MOD B < B` by simp [MOD_LESS] >>
  Cases_on `EVEN (A DIV B)` >>
  asm_simp_tac bool_ss [ODD_EVEN] >> decide_tac
QED

Theorem smtfp_rem_magnitude_small:
  dimindex (:'m) = dimindex (:'t) + 1 /\
  0 < B /\
  (A = w2n (sigx : 'm word) * 2 ** 3 \/
   B = w2n (sigy : 'm word) * 2 ** 3) ==>
  let r = A MOD B in
  let up = (B - r < r \/ B - r = r /\ ODD (A DIV B)) in
    (if up then B - r else r) < 2 ** (dimindex (:'t) + 4)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  `A MOD B < B /\ A MOD B <= A` by
    simp [MOD_LESS, MOD_LESS_EQ] >>
  `(if B - A MOD B < A MOD B \/
       B - A MOD B = A MOD B /\ ODD (A DIV B)
    then B - A MOD B else A MOD B) <= A /\
   (if B - A MOD B < A MOD B \/
       B - A MOD B = A MOD B /\ ODD (A DIV B)
    then B - A MOD B else A MOD B) < B` by
    (Cases_on `B - A MOD B < A MOD B` >>
     Cases_on `B - A MOD B = A MOD B` >>
     simp [] >> decide_tac) >>
  `w2n sigx < 2 ** dimindex (:'m) /\
   w2n sigy < 2 ** dimindex (:'m)` by
    rewrite_tac [GSYM dimword_def, w2n_lt] >>
  `2 ** (dimindex (:'t) + 4) =
   2 ** dimindex (:'m) * 2 ** 3` by
    (rewrite_tac [GSYM EXP_ADD] >>
     `dimindex (:'t) + 4 = dimindex (:'m) + 3` by decide_tac >>
     asm_rewrite_tac []) >>
  `w2n sigx * 2 ** 3 < 2 ** dimindex (:'m) * 2 ** 3 /\
   w2n sigy * 2 ** 3 < 2 ** dimindex (:'m) * 2 ** 3` by
    simp [LT_MULT_RCANCEL] >>
  `A < 2 ** (dimindex (:'t) + 4) \/
   B < 2 ** (dimindex (:'t) + 4)` by
    metis_tac [] >>
  decide_tac
QED

Theorem smtfp_rem_centered_sign:
  r <= B ==>
  (if sx = 1w then
     -((if up then &r - &B else &r) * c)
   else (if up then &r - &B else &r) * c) =
  (let sign = if up then ~(sx : word1) else sx in
   let magnitude = if up then B - r else r in
     if sign = 0w then &magnitude * c else -(&magnitude * c))
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  Cases_on `up` >> wordsLib.Cases_on_word_value `sx` >>
  asm_simp_tac (srw_ss()) [REAL_OF_NUM_SUB] >>
  (fn (asl,g) => ACCEPT_TAC (RealField.REAL_FIELD g) (asl,g))
QED

(* Two or more exponent positions below the divisor, the dividend is
   strictly closer to zero than to either adjacent multiple of it. *)
Theorem smtfp_rem_gap_two:
  2 ** t <= ny /\ nx < 2 ** (t + 1) /\ 2 <= k ==>
  2 * (nx * 2 ** 3) < ny * 2 ** (k + 3) /\
  smt_nearest_integer
    (&(nx * 2 ** 3) / &(ny * 2 ** (k + 3))) = 0
Proof
  strip_tac >>
  `0 < 2 ** (k + 3) /\ 0 < 2 ** t` by simp [] >>
  `2 ** (t + 5) = 2 ** (t + 1) * 2 ** 4 /\
   2 ** (t + 5) = 2 ** t * 2 ** 5` by
    simp [EXP_ADD] >>
  `2 * (nx * 2 ** 3) = nx * 2 ** 4` by simp [] >>
  `nx * 2 ** 4 < 2 ** (t + 1) * 2 ** 4` by
    simp [LT_MULT_RCANCEL] >>
  `2 ** 5 <= 2 ** (k + 3)` by
    simp [EXP_BASE_LE_MONO] >>
  `2 ** t * 2 ** 5 <= ny * 2 ** (k + 3)` by
    (irule LESS_MONO_MULT2 >> decide_tac) >>
  `0 < ny * 2 ** (k + 3)` by decide_tac >>
  conj_tac >- decide_tac >>
  `2 * (nx * 2 ** 3) < ny * 2 ** (k + 3)` by decide_tac >>
  metis_tac [smtfp_nearest_remainder_small]
QED

Theorem smtfp_rem_small_exact:
  0 < B /\ 2 * A < B /\ c <> (0 : real) ==>
  let x = if nx then -(&A * c) else &A * c in
  let y = if ny then -(&B * c) else &B * c in
    x - y * real_of_int (smt_nearest_integer (x / y)) = x
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  `smt_nearest_integer (&A / &B) = 0` by
    metis_tac [smtfp_nearest_remainder_small] >>
  `smt_nearest_integer
     ((if nx then -(&A * c) else &A * c) /
      (if ny then -(&B * c) else &B * c)) = 0` by
    (`(if nx then -(&A * c) else &A * c) /
       (if ny then -(&B * c) else &B * c) =
       (if nx = ny then &A / &B else -(&A / &B))` by
       (irule smtfp_rem_scaled_ratio >> asm_rewrite_tac []) >>
     asm_rewrite_tac [] >> Cases_on `nx = ny` >>
     simp [smtfp_nearest_ratio_neg]) >>
  asm_simp_tac bool_ss [real_of_int_num, REAL_MUL_RZERO,
    REAL_SUB_RZERO]
QED

Theorem smtfp_rem_scaled_nearest_half:
  0 < B /\ 2 * A <= B /\ c <> (0 : real) ==>
  smt_nearest_integer
    ((if sx then -(&A * c) else &A * c) /
     (if sy then -(&B * c) else &B * c)) = 0
Proof
  strip_tac >>
  `smt_nearest_integer (&A / &B) = 0` by
    metis_tac [smtfp_nearest_remainder_half] >>
  asm_simp_tac bool_ss [smtfp_rem_scaled_ratio] >>
  Cases_on `sx = sy` >>
  asm_simp_tac bool_ss [smtfp_nearest_ratio_neg,
    INT_NEG_0]
QED

Theorem smtfp_rem_centered_scale:
  r <= B /\ M = (if up then B - r else r) ==>
  (if sx = 1w then
     -((if up then &r - &B else &r) *
       (2 pow a / 2 pow d))
   else (if up then &r - &B else &r) *
       (2 pow a / 2 pow d)) =
  (let sign = if up then ~(sx : word1) else sx in
     if sign = 0w then &M * 2 pow a / 2 pow d
     else -(&M * 2 pow a / 2 pow d))
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  `&M * 2 pow a / 2 pow d = &M * (2 pow a / 2 pow d)` by
    (irule (RealField.REAL_FIELD
      ``v <> (0 : real) ==> m * p / v = m * (p / v)``) >>
     simp []) >>
  asm_rewrite_tac [] >>
  Cases_on `up` >> wordsLib.Cases_on_word_value `sx` >>
  asm_simp_tac (srw_ss()) [REAL_OF_NUM_SUB] >>
  (fn (asl,g) => ACCEPT_TAC (RealField.REAL_FIELD g) (asl,g))
QED

Theorem smtfp_rem_nonzero_round:
  2 <= dimindex (:'w) /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'h) = 2 * dimindex (:'s) /\
  0 < M /\ M < dimword (:'s) /\
  r <= B /\ M = (if up then B - r else r) /\
  smtfp_word_round_capacity (:'t # 'w) (exp : 'c word)
    (dimindex (:'s) - 1 - LOG2 M) /\
  w2i exp <= &INT_MAX (:'w) /\ w2i exp = &a - &b ==>
  smtfp_word_round RNE (if up then ~(sx : word1) else sx)
    (n2w M : 's word) exp (ARB : 'h word) : ('t,'w) smtfp =
  SmtFp (canon (smt_float_round RNE
    ((if up then ~(sx : word1) else sx) = 1w)
    (let c = 2 pow a / 2 pow (b + dimindex (:'t) + 3) in
     if sx = 1w then -((if up then &r - &B else &r) * c)
     else (if up then &r - &B else &r) * c)))
Proof
  strip_tac >>
  `w2n (n2w M : 's word) = M` by
    asm_simp_tac bool_ss [w2n_n2w, LESS_MOD] >>
  `(n2w M : 's word) <> 0w` by
    (strip_tac >> fs []) >>
  `(let c = 2 pow a / 2 pow (b + dimindex (:'t) + 3) in
    if sx = 1w then -((if up then &r - &B else &r) * c)
    else (if up then &r - &B else &r) * c) =
   (if (if up then ~(sx : word1) else sx) = 0w then
      &M * 2 pow a / 2 pow (b + dimindex (:'t) + 3)
    else -(&M * 2 pow a / 2 pow (b + dimindex (:'t) + 3)))` by
    (simp_tac bool_ss [LET_THM] >> BETA_TAC >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_rem_centered_scale)) >>
     asm_rewrite_tac []) >>
  qpat_x_assum `M = _` kall_tac >>
  asm_simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  qpat_assum `w2n (n2w M : 's word) = M` (fn th =>
    CONV_TAC (RAND_CONV (DEPTH_CONV (REWR_CONV (GSYM th))))) >>
  irule smtfloatWordRoundTheory.smtfp_word_round_exact >>
  qpat_assum `w2n (n2w M : 's word) = M` (fn th =>
    rewrite_tac [th]) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem smtfp_rem_quotrem_bits:
  0 < B /\ A < dimword (:'d) /\ B < dimword (:'d) /\
  M < B /\ M < dimword (:'s) /\
  r = A MOD B /\
  up = (B - r < r \/ B - r = r /\ ODD (A DIV B)) /\
  M = (if up then B - r else r) ==>
  smtfp_word_rem_quotrem (n2w A : 'd word) (n2w B) =
    (up, n2w M) /\
  (w2w (SND (smtfp_word_rem_quotrem
    (n2w A : 'd word) (n2w B))) : 's word) = n2w M /\
  (SND (smtfp_word_rem_quotrem
    (n2w A : 'd word) (n2w B)) = 0w <=> M = 0)
Proof
  strip_tac >>
  `smtfp_word_rem_quotrem (n2w A : 'd word) (n2w B) =
   (up, n2w M)` by
    (qpat_x_assum `M = _` SUBST1_TAC >>
     qpat_x_assum `up = _` SUBST1_TAC >>
     qpat_x_assum `r = A MOD B` SUBST1_TAC >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_word_rem_quotrem_value)) >>
     asm_rewrite_tac []) >>
  `M < dimword (:'d)` by decide_tac >>
  `w2n (n2w M : 'd word) = M` by
    asm_simp_tac bool_ss [w2n_n2w, LESS_MOD] >>
  qpat_x_assum `M = _` kall_tac >>
  asm_simp_tac bool_ss [w2w_def, w2n_n2w, LESS_MOD,
    pairTheory.SND] >>
  metis_tac [word_0_n2w]
QED

Theorem smtfp_rem_scaled_center:
  0 < B /\ c <> (0 : real) /\ r = A MOD B /\
  up = (B - r < r \/ B - r = r /\ ODD (A DIV B)) ==>
  let x = if (sx : word1) = 1w then -(&A * c) else &A * c in
  let y = if (sy : word1) = 1w then -(&B * c) else &B * c in
  x - y * real_of_int (smt_nearest_integer (x / y)) =
    (if sx = 1w then
       -((if up then &r - &B else &r) * c)
     else (if up then &r - &B else &r) * c)
Proof
  strip_tac >> rewrite_tac [LET_THM] >> BETA_TAC >>
  `up = ~(2 * r < B \/ 2 * r = B /\ EVEN (A DIV B))` by
    (mp_tac (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
      smtfp_rem_up_down)) >>
     asm_simp_tac bool_ss []) >>
  `((if sx = 1w then -(&A * c) else &A * c) -
    (if sy = 1w then -(&B * c) else &B * c) *
    real_of_int
      (smt_nearest_integer
        ((if sx = 1w then -(&A * c) else &A * c) /
         (if sy = 1w then -(&B * c) else &B * c)))) =
   (if sx = 1w then
      -((if 2 * r < B \/ 2 * r = B /\ EVEN (A DIV B)
         then &r else &r - &B) * c)
    else (if 2 * r < B \/ 2 * r = B /\ EVEN (A DIV B)
          then &r else &r - &B) * c)` by
    (qpat_x_assum `r = A MOD B` SUBST1_TAC >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_rem_scaled_value)) >>
     asm_rewrite_tac []) >>
  asm_rewrite_tac [] >>
  Cases_on `2 * r < B \/ 2 * r = B /\ EVEN (A DIV B)` >>
  fs []
QED

Theorem smtfp_rem_common_scale:
  ay + bx + kx = ax + by + ky ==>
  let c = 2 pow ax / 2 pow (bx + kx + t + 3) in
  &(nx * 2 ** (kx + 3)) * c =
    &nx * 2 pow ax / 2 pow (bx + t) /\
  &(ny * 2 ** (ky + 3)) * c =
    &ny * 2 pow ay / 2 pow (by + t)
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  rewrite_tac [RealField.REAL_FIELD
    ``(m : real) * (p / v) = m * p / v``] >>
  conj_tac >> irule smtfp_rem_rescale >> decide_tac
QED

Theorem smtfp_rem_exponent_relation:
  w2i (expx : 'c word) = &ax - &bx /\
  w2i (expy : 'c word) = &ay - &by /\
  0 < ax /\ ax <= 2 * N /\ 0 < ay /\ ay <= 2 * N /\
  N <= bx /\ bx <= N + t /\
  N <= by /\ by <= N + t /\
  2 * (N + t) <= INT_MIN (:'c) ==>
  let kx = if expx < expy then 0 else w2n (expx - expy) in
  let ky = if expx < expy then w2n (expy - expx) else 0 in
    ay + bx + kx = ax + by + ky /\
    kx <= 2 * N + t /\ ky <= 2 * N + t
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  mp_tac (Q.INST [`expx` |-> `expx:'c word`,
    `expy` |-> `expy:'c word`, `ax` |-> `ax`, `ay` |-> `ay`,
    `bx` |-> `bx`, `by` |-> `by`, `N` |-> `N`, `t` |-> `t`]
    smtfp_rem_exponent_gaps) >>
  impl_tac >- asm_rewrite_tac [] >>
  strip_tac >> Cases_on `expx < expy` >>
  fs [] >> decide_tac
QED

Theorem smtfp_rem_scaled_operands:
  ay + bx + kx = ax + by + ky /\
  x = (if (sx : word1) = 0w then 1 else -1) *
      (&nx * 2 pow ax / 2 pow (bx + t)) /\
  y = (if (sy : word1) = 0w then 1 else -1) *
      (&ny * 2 pow ay / 2 pow (by + t)) ==>
  let A = nx * 2 ** (kx + 3) in
  let B = ny * 2 ** (ky + 3) in
  let c = 2 pow ax / 2 pow (bx + kx + t + 3) in
    x = (if sx = 1w then -(&A * c) else &A * c) /\
    y = (if sy = 1w then -(&B * c) else &B * c)
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  `&(nx * 2 ** (kx + 3)) *
     (2 pow ax / 2 pow (bx + kx + t + 3)) =
     &nx * 2 pow ax / 2 pow (bx + t) /\
   &(ny * 2 ** (ky + 3)) *
     (2 pow ax / 2 pow (bx + kx + t + 3)) =
     &ny * 2 pow ay / 2 pow (by + t)` by
    (irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
      smtfp_rem_common_scale)) >> asm_rewrite_tac []) >>
  wordsLib.Cases_on_word_value `sx` >>
  wordsLib.Cases_on_word_value `sy` >>
  asm_rewrite_tac [EVAL ``(1w : word1) = 0w``,
    EVAL ``(0w : word1) = 1w``,
    REAL_MUL_LID, REAL_MUL_LNEG, REAL_NEG_NEG]
QED

Theorem smtfp_rem_centered_units:
  0 < b /\
  M = (if up then 8 * b - (8 * a) MOD (8 * b)
       else (8 * a) MOD (8 * b)) /\
  M < 8 * limit ==>
  ?m. M = 8 * m /\ m < limit
Proof
  strip_tac >>
  `(8 * a) MOD (8 * b) = 8 * (a MOD b)` by
    (irule (GSYM MOD_COMMON_FACTOR) >> simp []) >>
  `a MOD b < b` by asm_simp_tac std_ss [MOD_LESS] >>
  Cases_on `up` >> fs []
  >- (qexists_tac `b - a MOD b` >>
      asm_rewrite_tac [LEFT_SUB_DISTRIB] >> decide_tac) >>
  qexists_tac `a MOD b` >> asm_rewrite_tac [] >> decide_tac
QED

Theorem smtfp_rem_normalized_units:
  0 < B /\ A = nx * 2 ** (kx + 3) /\
  B = ny * 2 ** (ky + 3) /\
  M = (if up then B - A MOD B else A MOD B) /\
  M < 2 ** (t + 4) ==>
  ?q. M = 8 * q /\ q < 2 ** (t + 1)
Proof
  strip_tac >>
  `A = 8 * (nx * 2 ** kx) /\
   B = 8 * (ny * 2 ** ky)` by
    asm_simp_tac arith_ss [EXP_ADD] >>
  `0 < ny * 2 ** ky` by decide_tac >>
  `2 ** (t + 4) = 8 * 2 ** (t + 1)` by
    (simp [EXP_ADD] >> simp [MULT_COMM]) >>
  mp_tac (Q.INST [`a` |-> `nx * 2 ** kx`,
    `b` |-> `ny * 2 ** ky`, `up` |-> `up`, `M` |-> `M`,
    `limit` |-> `2 ** (t + 1)`] smtfp_rem_centered_units) >>
  asm_rewrite_tac [] >> metis_tac []
QED

Theorem smtfp_word_rem_circuit_split:
  ~(smtfp_nan_pattern ex fx) /\
  ~(smtfp_nan_pattern ey fy) /\
  ex <> UINT_MAXw /\ ey <> UINT_MAXw /\
  ~(ey = 0w /\ fy = 0w) /\
  ~(ex = 0w /\ fx = 0w) /\
  smtfp_word_unpack ex fx = (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack ey fy = (sigy : 'm word, expy : 'c word) /\
  smtfp_word_rem_operands sigx expx sigy expy
    (ARB : 'd word) = (n2w A, n2w B) /\
  smtfp_word_rem_quotrem (n2w A : 'd word) (n2w B) =
    (up, n2w M) /\
  M < dimword (:'d) /\ M < dimword (:'s) ==>
  smtfp_word_rem_wide sx ex fx sy ey fy
    (ARB : ('m # 's # 'd # 'h # 'c) itself) =
    if M = 0 then (smtfp_bits sx 0w 0w : ('t,'w) smtfp)
    else smtfp_word_round RNE (if up then ~sx else sx)
      (n2w M : 's word)
      (if expx < expy then expx else expy) (ARB : 'h word) :
      ('t,'w) smtfp
Proof
  strip_tac >>
  `(w2w (n2w M : 'd word) : 's word) = n2w M` by
    asm_simp_tac bool_ss [w2w_def, w2n_n2w, LESS_MOD] >>
  `((n2w M : 'd word) = 0w <=> M = 0)` by
    metis_tac [word_0_n2w, w2n_n2w, LESS_MOD] >>
  asm_simp_tac bool_ss [smtfp_word_rem_wide_def,
    smtfp_word_rem_fields_wide_def,
    smtfloatWordRoundTheory.smtfp_word_round_def,
    LET_THM, pairTheory.UNCURRY_DEF] >>
  Cases_on `M = 0` >> asm_simp_tac bool_ss [] >>
  Cases_on `smtfp_word_round_fields RNE
    (if up then ~sx else sx) (n2w M : 's word)
    (if expx < expy then expx else expy) (ARB : 'h word) :
    'w word # 't word` >>
  simp []
QED

Theorem smtfp_word_rem_finite_nonzero:
  2 <= dimindex (:'w) /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'h) = 2 * dimindex (:'s) /\
  ~(smtfp_nan_pattern ex fx) /\
  ~(smtfp_nan_pattern ey fy) /\
  ex <> UINT_MAXw /\ ey <> UINT_MAXw /\
  ~(ey = 0w /\ fy = 0w) /\
  ~(ex = 0w /\ fx = 0w) /\
  smtfp_word_unpack ex fx = (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack ey fy = (sigy : 'm word, expy : 'c word) /\
  smtfp_word_rem_operands sigx expx sigy expy
    (ARB : 'd word) = (n2w A, n2w B) /\
  0 < B /\ A < dimword (:'d) /\ B < dimword (:'d) /\
  M < B /\ M < dimword (:'s) /\ 0 < M /\
  r = A MOD B /\
  up = (B - r < r \/ B - r = r /\ ODD (A DIV B)) /\
  M = (if up then B - r else r) /\
  smtfp_word_round_capacity (:'t # 'w)
    (if expx < expy then expx else expy)
    (dimindex (:'s) - 1 - LOG2 M) /\
  w2i (if expx < expy then expx else expy) <=
    &INT_MAX (:'w) /\
  w2i (if expx < expy then expx else expy) = &a - &b /\
  x = (if sx = 1w then -(&A * c) else &A * c) /\
  y = (if sy = 1w then -(&B * c) else &B * c) /\
  c = 2 pow a / 2 pow (b + dimindex (:'t) + 3) ==>
  smtfp_word_rem_wide sx ex fx sy ey fy
    (ARB : ('m # 's # 'd # 'h # 'c) itself) =
  (SmtFp (canon (smt_float_round RNE
    ((if up then ~(sx : word1) else sx) = 1w)
    (x - y * real_of_int (smt_nearest_integer (x / y))))) :
    ('t,'w) smtfp)
Proof
  strip_tac >>
  `r < B` by metis_tac [MOD_LESS] >>
  `smtfp_word_rem_quotrem (n2w A : 'd word) (n2w B) =
    (up, n2w M)` by
    (mp_tac smtfp_rem_quotrem_bits >>
     impl_tac >- asm_rewrite_tac [] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `M < dimword (:'d)` by decide_tac >>
  `M <> 0` by decide_tac >>
  `smtfp_word_rem_wide sx ex fx sy ey fy
      (ARB : ('m # 's # 'd # 'h # 'c) itself) =
   smtfp_word_round RNE (if up then ~sx else sx)
     (n2w M : 's word)
     (if expx < expy then expx else expy) (ARB : 'h word)` by
    (`smtfp_word_rem_wide sx ex fx sy ey fy
        (ARB : ('m # 's # 'd # 'h # 'c) itself) =
      (if M = 0 then smtfp_bits sx 0w 0w
       else smtfp_word_round RNE (if up then ~sx else sx)
         (n2w M : 's word)
         (if expx < expy then expx else expy)
         (ARB : 'h word))` by
       (irule smtfp_word_rem_circuit_split >>
        rpt (conj_tac >- first_assum ACCEPT_TAC) >>
        MAP_EVERY qexists_tac [`A`, `B`, `sigx`, `sigy`] >>
        asm_rewrite_tac []) >>
     qpat_x_assum
       `smtfp_word_rem_wide sx ex fx sy ey fy _ = _`
       (fn th => rewrite_tac [th]) >>
     asm_rewrite_tac []) >>
  `x - y * real_of_int (smt_nearest_integer (x / y)) =
   (if sx = 1w then
      -((if up then &r - &B else &r) * c)
    else (if up then &r - &B else &r) * c)` by
    (qpat_assum `x = _` (fn hx =>
       qpat_assum `y = _` (fn hy => rewrite_tac [hx,hy])) >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_rem_scaled_center)) >>
     asm_rewrite_tac [] >> simp []) >>
  qpat_assum `smtfp_word_rem_wide sx ex fx sy ey fy _ = _`
    (fn th => rewrite_tac [th]) >>
  qpat_assum `x - y * real_of_int _ = _`
    (fn th => rewrite_tac [th]) >>
  qpat_assum `c = _` (fn th => rewrite_tac [th]) >>
  MATCH_MP_TAC (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
    (Q.INST [`exp` |->
      `(if expx < expy then expx else expy) : 'c word`,
      `sx` |-> `sx : word1`] smtfp_rem_nonzero_round))) >>
  rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE decide_tac)
QED

Theorem smtfp_rem_zero_center:
  0 < B /\ r = A MOD B /\
  M = (if up then B - r else r) /\ M = 0 ==>
  r = 0 /\ ~up
Proof
  strip_tac >>
  `r < B` by metis_tac [MOD_LESS] >>
  Cases_on `up` >> fs [] >> decide_tac
QED

Theorem smtfp_word_rem_finite_zero:
  ~(smtfp_nan_pattern ex fx) /\
  ~(smtfp_nan_pattern ey fy) /\
  ex <> UINT_MAXw /\ ey <> UINT_MAXw /\
  ~(ey = 0w /\ fy = 0w) /\
  ~(ex = 0w /\ fx = 0w) /\
  smtfp_word_unpack ex fx = (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack ey fy = (sigy : 'm word, expy : 'c word) /\
  smtfp_word_rem_operands sigx expx sigy expy
    (ARB : 'd word) = (n2w A, n2w B) /\
  0 < B /\ A < dimword (:'d) /\ B < dimword (:'d) /\
  r = A MOD B /\
  up = (B - r < r \/ B - r = r /\ ODD (A DIV B)) /\
  M = (if up then B - r else r) /\ M = 0 /\
  x = (if sx = 1w then -(&A * c) else &A * c) /\
  y = (if sy = 1w then -(&B * c) else &B * c) /\
  c <> (0 : real) ==>
  smtfp_word_rem_wide sx ex fx sy ey fy
    (ARB : ('m # 's # 'd # 'h # 'c) itself) =
  (SmtFp (canon (smt_float_round RNE (sx = 1w)
    (x - y * real_of_int (smt_nearest_integer (x / y))))) :
    ('t,'w) smtfp)
Proof
  strip_tac >>
  `r = 0 /\ ~up` by
    metis_tac [smtfp_rem_zero_center] >>
  `M < B` by decide_tac >>
  `M < dimword (:'s)` by (asm_rewrite_tac [] >> simp []) >>
  `smtfp_word_rem_quotrem (n2w A : 'd word) (n2w B) =
    (up, n2w M)` by
    (mp_tac smtfp_rem_quotrem_bits >>
     impl_tac >-
       (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `M < dimword (:'d)` by decide_tac >>
  `smtfp_word_rem_wide sx ex fx sy ey fy
      (ARB : ('m # 's # 'd # 'h # 'c) itself) =
   smtfp_bits sx 0w 0w` by
    (`smtfp_word_rem_wide sx ex fx sy ey fy
        (ARB : ('m # 's # 'd # 'h # 'c) itself) =
      (if M = 0 then smtfp_bits sx 0w 0w
       else smtfp_word_round RNE (if up then ~sx else sx)
         (n2w M : 's word)
         (if expx < expy then expx else expy)
         (ARB : 'h word))` by
       (irule smtfp_word_rem_circuit_split >>
        rpt (conj_tac >- first_assum ACCEPT_TAC) >>
        MAP_EVERY qexists_tac [`A`, `B`, `sigx`, `sigy`] >>
        asm_rewrite_tac []) >>
     metis_tac []) >>
  `x - y * real_of_int (smt_nearest_integer (x / y)) = 0` by
    (`x - y * real_of_int (smt_nearest_integer (x / y)) =
      (if sx = 1w then
         -((if up then &r - &B else &r) * c)
       else (if up then &r - &B else &r) * c)` by
       (qpat_assum `x = _` (fn hx =>
          qpat_assum `y = _` (fn hy => rewrite_tac [hx,hy])) >>
        irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
          smtfp_rem_scaled_center)) >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     asm_rewrite_tac [] >> simp []) >>
  asm_rewrite_tac [smtfp_SmtFp_round_zero] >>
  wordsLib.Cases_on_word_value `sx` >>
  simp [EVAL ``(1w : word1) = 0w``,
    EVAL ``(0w : word1) = 1w``]
QED

(* The ULP of the operand with the larger stored exponent is an integer
   power-of-two multiple of the other operand's ULP.  The zero-exponent
   case uses the same effective exponent as the least normal binade. *)
Theorem smtfp_rem_ulp_ratio:
  w2n lo.Exponent <= w2n hi.Exponent ==>
  ?k. float_ulp (hi : ('t,'w) float) =
      & (2 ** k) * float_ulp (lo : ('t,'w) float)
Proof
  strip_tac >>
  qabbrev_tac `el = if lo.Exponent = 0w then 1
                     else w2n lo.Exponent` >>
  qabbrev_tac `eh = if hi.Exponent = 0w then 1
                     else w2n hi.Exponent` >>
  `lo.Exponent <> 0w ==> 0 < w2n lo.Exponent` by
    simp [DECIDE ``0 < n:num <=> n <> 0``, w2n_eq_0] >>
  `hi.Exponent <> 0w ==> 0 < w2n hi.Exponent` by
    simp [DECIDE ``0 < n:num <=> n <> 0``, w2n_eq_0] >>
  `el <= eh` by
    (Cases_on `lo.Exponent = 0w` >>
     Cases_on `hi.Exponent = 0w` >>
     fs [Abbr `el`, Abbr `eh`, w2n_eq_0] >> decide_tac) >>
  qexists_tac `eh - el` >>
  `2 pow eh = 2 pow (eh - el) * 2 pow el` by
    (once_rewrite_tac [GSYM REAL_POW_ADD] >>
     AP_TERM_TAC >> decide_tac) >>
  asm_simp_tac bool_ss [float_ulp_def, ULP_def,
    Abbr `el`, Abbr `eh`, GSYM REAL_OF_NUM_POW] >>
  (fn (asl,g) => ACCEPT_TAC (RealField.REAL_FIELD g) (asl,g))
QED

Theorem smtfp_rem_value_on_finer_ulp:
  w2n lo.Exponent <= w2n hi.Exponent ==>
  ?i : int. float_to_real (hi : ('t,'w) float) =
    real_of_int i * float_ulp (lo : ('t,'w) float)
Proof
  strip_tac >>
  drule smtfp_rem_ulp_ratio >> strip_tac >>
  wordsLib.Cases_on_word_value `hi.Sign`
  >- (qexists_tac `-&(binary_ieeeProps$mantissa hi * 2 ** k)` >>
      asm_simp_tac bool_ss
        [binary_ieeePropsTheory.float_to_real_ulp,
         real_of_int_neg, real_of_int_num, REAL_OF_NUM_MUL,
         REAL_MUL_ASSOC, EVAL ``w2n (1w : word1)``,
         realTheory.pow] >>
      once_rewrite_tac [EVAL ``(-1 : real) pow 1``] >>
      simp_tac bool_ss [REAL_OF_NUM_MUL, REAL_MUL_LNEG,
        REAL_MUL_ASSOC] >>
      once_rewrite_tac [MULT_LEFT_1] >> REFL_TAC) >>
  qexists_tac `&(binary_ieeeProps$mantissa hi * 2 ** k)` >>
  asm_simp_tac bool_ss
    [binary_ieeePropsTheory.float_to_real_ulp,
     real_of_int_num, REAL_OF_NUM_MUL, REAL_MUL_ASSOC,
     EVAL ``w2n (0w : word1)``, realTheory.pow] >>
  once_rewrite_tac [MULT_LEFT_1] >> REFL_TAC
QED

(* Integer linear combinations of two values stay on the finer ULP
   lattice.  A centered combination bounded by the finer operand is
   representable, including at the subnormal boundary. *)
Theorem smtfp_rem_lattice_representable:
  2 <= dimindex (:'w) /\
  w2n (lo : ('t,'w) float).Exponent <=
    w2n (hi : ('t,'w) float).Exponent /\
  float_value (lo : ('t,'w) float) =
    Float (float_to_real lo) /\
  abs (float_to_real lo -
       float_to_real hi * real_of_int n) <=
    abs (float_to_real lo) ==>
  ?f : ('t,'w) float.
    float_value f = Float
      (float_to_real lo - float_to_real hi * real_of_int n)
Proof
  strip_tac >>
  `?il : int. float_to_real lo =
    real_of_int il * float_ulp lo` by
    (irule smtfp_rem_value_on_finer_ulp >> simp []) >>
  `?ih : int. float_to_real hi =
    real_of_int ih * float_ulp lo` by
    metis_tac [smtfp_rem_value_on_finer_ulp] >>
  irule binary_ieeePropsTheory.smaller_floats_representable_lemma >>
  conj_tac
  >- asm_rewrite_tac [] >>
  qexists_tac `lo` >>
  qexists_tac `il - ih * n` >>
  qexists_tac `float_to_real lo` >>
  conj_tac
  >- (qpat_assum `float_value lo = Float (float_to_real lo)`
       ACCEPT_TAC) >>
  conj_tac
  >- (qpat_assum `float_to_real lo = _` (fn hx =>
        qpat_assum `float_to_real hi = _` (fn hy =>
          rewrite_tac [hx,hy,real_of_int_sub,
            real_of_int_mul])) >>
      (fn (asl,g) => ACCEPT_TAC
        (RealField.REAL_FIELD g) (asl,g))) >>
  qpat_assum
    `abs (float_to_real lo -
       float_to_real hi * real_of_int n) <=
     abs (float_to_real lo)` ACCEPT_TAC
QED

(* When the divisor has the finer ULP, the same integer-lattice
   argument uses the dividend as the higher-exponent operand. *)
Theorem smtfp_rem_lattice_representable_reverse:
  2 <= dimindex (:'w) /\
  w2n (lo : ('t,'w) float).Exponent <=
    w2n (hi : ('t,'w) float).Exponent /\
  float_value lo = Float (float_to_real lo) /\
  abs (float_to_real hi -
       float_to_real lo * real_of_int n) <=
    abs (float_to_real lo) ==>
  ?f : ('t,'w) float.
    float_value f = Float
      (float_to_real hi - float_to_real lo * real_of_int n)
Proof
  strip_tac >>
  `?il : int. float_to_real lo =
    real_of_int il * float_ulp lo` by
    (irule smtfp_rem_value_on_finer_ulp >> simp []) >>
  `?ih : int. float_to_real hi =
    real_of_int ih * float_ulp lo` by
    metis_tac [smtfp_rem_value_on_finer_ulp] >>
  irule binary_ieeePropsTheory.smaller_floats_representable_lemma >>
  conj_tac
  >- asm_rewrite_tac [] >>
  qexists_tac `lo` >>
  qexists_tac `ih - il * n` >>
  qexists_tac `float_to_real lo` >>
  conj_tac
  >- (qpat_assum `float_value lo = Float (float_to_real lo)`
       ACCEPT_TAC) >>
  conj_tac
  >- (qpat_assum `float_to_real lo = _` (fn hx =>
        qpat_assum `float_to_real hi = _` (fn hy =>
          rewrite_tac [hx,hy,real_of_int_sub,
            real_of_int_mul])) >>
      (fn (asl,g) => ACCEPT_TAC
        (RealField.REAL_FIELD g) (asl,g))) >>
  qpat_assum
    `abs (float_to_real hi -
       float_to_real lo * real_of_int n) <=
     abs (float_to_real lo)` ACCEPT_TAC
QED

Theorem smtfp_rem_scaled_bound:
  0 < B /\ 0 < c /\ r = A MOD B /\
  up = (B - r < r \/ B - r = r /\ ODD (A DIV B)) /\
  M = (if up then B - r else r) ==>
  let x = if (sx : word1) = 1w then -(&A * c) else &A * c in
  let y = if (sy : word1) = 1w then -(&B * c) else &B * c in
  let rr = x - y * real_of_int (smt_nearest_integer (x / y)) in
    abs rr = &M * c /\
    abs rr <= abs x /\ abs rr < abs y
Proof
  strip_tac >> rewrite_tac [LET_THM] >> BETA_TAC >>
  `r < B` by
    (qpat_assum `r = A MOD B` SUBST1_TAC >> simp [MOD_LESS]) >>
  `r <= B` by decide_tac >>
  `M <= A /\ M < B` by
    (qpat_x_assum `M = _` SUBST1_TAC >>
     qpat_x_assum `up = _` SUBST1_TAC >>
     qpat_x_assum `r = A MOD B` SUBST1_TAC >>
     mp_tac (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_rem_magnitude_bound)) >>
     asm_rewrite_tac []) >>
  `((if sx = 1w then -(&A * c) else &A * c) -
    (if sy = 1w then -(&B * c) else &B * c) *
    real_of_int (smt_nearest_integer
      ((if sx = 1w then -(&A * c) else &A * c) /
       (if sy = 1w then -(&B * c) else &B * c)))) =
   (if (if up then ~(sx : word1) else sx) = 0w then
      &M * c else -(&M * c))` by
    (`((if sx = 1w then -(&A * c) else &A * c) -
      (if sy = 1w then -(&B * c) else &B * c) *
      real_of_int (smt_nearest_integer
        ((if sx = 1w then -(&A * c) else &A * c) /
         (if sy = 1w then -(&B * c) else &B * c)))) =
      (if sx = 1w then
         -((if up then &r - &B else &r) * c)
       else (if up then &r - &B else &r) * c)` by
       (irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
         smtfp_rem_scaled_center)) >>
        metis_tac [REAL_LT_IMP_NE]) >>
     first_x_assum (fn th => once_rewrite_tac [th]) >>
     qpat_assum `M = _` SUBST1_TAC >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_rem_centered_sign)) >>
     asm_rewrite_tac []) >>
  `0 <= c` by realLib.REAL_ASM_ARITH_TAC >>
  `0 <= &M * c` by simp [REAL_LE_MUL] >>
  `abs ((if sx = 1w then -(&A * c) else &A * c) -
    (if sy = 1w then -(&B * c) else &B * c) *
    real_of_int (smt_nearest_integer
      ((if sx = 1w then -(&A * c) else &A * c) /
       (if sy = 1w then -(&B * c) else &B * c)))) =
   &M * c` by
    (qpat_assum
       `(_ : real) =
        (if (if up then ~(sx : word1) else sx) = 0w then
           &M * c else -(&M * c))`
       (fn th => once_rewrite_tac [th]) >>
     Cases_on `(if up then ~(sx : word1) else sx) = 0w` >>
     asm_simp_tac bool_ss [ABS_REFL, ABS_NEG] >>
     metis_tac []) >>
  `abs (if sx = 1w then -(&A * c) else &A * c) = &A * c /\
   abs (if sy = 1w then -(&B * c) else &B * c) = &B * c` by
    (Cases_on `sx = 1w` >> Cases_on `sy = 1w` >>
     simp [ABS_REFL, REAL_LE_MUL]) >>
  qpat_assum `abs _ = &M * c`
    (fn th => once_rewrite_tac [th]) >>
  qpat_assum `abs _ = &A * c`
    (fn th => once_rewrite_tac [th]) >>
  qpat_assum `abs _ = &B * c`
    (fn th => rewrite_tac [th]) >>
  `(&M : real) <= &A /\ &M < &B` by simp [] >>
  conj_tac
  >- (irule REAL_LE_RMUL_IMP >> metis_tac []) >>
  irule REAL_LT_RMUL_IMP >> metis_tac []
QED

Theorem smtfp_rem_representable:
  2 <= dimindex (:'w) /\
  float_is_finite (x : ('t,'w) float) /\
  float_is_finite (y : ('t,'w) float) /\
  (let rr = float_to_real x - float_to_real y *
    real_of_int (smt_nearest_integer
      (float_to_real x / float_to_real y)) in
    abs rr <= abs (float_to_real x) /\
    abs rr < abs (float_to_real y)) ==>
  ?f : ('t,'w) float. float_value f = Float
    (float_to_real x - float_to_real y *
     real_of_int (smt_nearest_integer
       (float_to_real x / float_to_real y)))
Proof
  strip_tac >> fs [LET_THM] >> BETA_TAC >>
  `w2n x.Exponent <= w2n y.Exponent \/
   w2n y.Exponent <= w2n x.Exponent` by decide_tac >>
  Cases_on `w2n x.Exponent <= w2n y.Exponent`
  >- (irule smtfp_rem_lattice_representable >>
      asm_simp_tac std_ss
        [binary_ieeePropsTheory.float_value_eq_float_to_real]) >>
  `w2n y.Exponent <= w2n x.Exponent` by decide_tac >>
  irule smtfp_rem_lattice_representable_reverse >>
  asm_simp_tac std_ss
    [binary_ieeePropsTheory.float_value_eq_float_to_real,
     REAL_LT_IMP_LE]
QED

Theorem smtfp_rem_round_representable:
  2 <= dimindex (:'w) /\
  float_value (f : ('t,'w) float) = Float r /\ r <> 0 ==>
  smt_float_round mode to_neg r = f
Proof
  strip_tac >>
  `float_is_finite f` by
    metis_tac [binary_ieeeTheory.float_is_finite_thm] >>
  `float_to_real f = r` by
    metis_tac [binary_ieeePropsTheory.float_value_float_to_real] >>
  qpat_assum `float_to_real f = r`
    (fn th => once_rewrite_tac [GSYM th]) >>
  irule smt_float_round_representable_nonzero >>
  asm_rewrite_tac []
QED

Theorem smtfp_rem_nearest_zero:
  2 <= dimindex (:'w) /\
  ~(smtfp_nan_pattern ex fx) /\
  ~(smtfp_nan_pattern ey fy) /\
  ex <> UINT_MAXw /\ ey <> UINT_MAXw /\
  ~(ex = 0w /\ fx = 0w) /\ ~(ey = 0w /\ fy = 0w) /\
  smt_nearest_integer
    (float_to_real <|Sign := sx; Exponent := ex; Significand := fx|> /
     float_to_real <|Sign := sy; Exponent := ey; Significand := fy|>)
    = 0 ==>
  smtfp_rem (smtfp_bits sx (ex : 'w word) (fx : 't word))
            (smtfp_bits sy ey fy) = smtfp_bits sx ex fx
Proof
  strip_tac >>
  qabbrev_tac `x = <|Sign := sx; Exponent := ex;
    Significand := fx|> : ('t,'w) float` >>
  `float_is_finite x` by
    fs [Abbr `x`, binary_ieeeTheory.float_is_finite_def,
      binary_ieeeTheory.float_value_def] >>
  `float_to_real x <> 0` by
    (simp [Abbr `x`, float_to_real_EQ0] >>
     wordsLib.Cases_on_word_value `sx` >>
     fs [float_plus_zero_def, float_minus_zero_def,
       float_component_equality]) >>
  `smt_float_round RNE (sx = 1w) (float_to_real x) = x` by
    (irule smt_float_round_representable_nonzero >>
     asm_rewrite_tac []) >>
  asm_simp_tac bool_ss [smtfp_rem_bits_cases, LET_THM,
    real_of_int_num, REAL_MUL_RZERO, REAL_SUB_RZERO] >>
  BETA_TAC >>
  asm_simp_tac bool_ss [Abbr `x`, smtfp_bits_def,
    real_of_int_num, REAL_MUL_RZERO, REAL_SUB_RZERO]
QED

Theorem smtfp_rem_round_all_modes:
  2 <= dimindex (:'w) /\
  float_value (f : ('t,'w) float) = Float r /\ r <> 0 ==>
  (smt_float_round mode to_neg r : ('t,'w) float) =
    (smt_float_round RNE to_neg r : ('t,'w) float)
Proof
  strip_tac >>
  `smt_float_round mode to_neg r = f` by
    (irule smtfp_rem_round_representable >>
     asm_rewrite_tac []) >>
  `smt_float_round RNE to_neg r = f` by
    (irule smtfp_rem_round_representable >>
     asm_rewrite_tac []) >>
  qpat_assum `smt_float_round mode to_neg r = f` (fn hm =>
    qpat_assum `smt_float_round RNE to_neg r = f` (fn hn =>
      ACCEPT_TAC (TRANS hm (SYM hn))))
QED

Theorem smtfp_rem_round_nonzero_sign:
  2 <= dimindex (:'w) /\
  float_value (f : ('t,'w) float) = Float r /\ r <> 0 ==>
  (smt_float_round RNE sign1 r : ('t,'w) float) =
    (smt_float_round RNE sign2 r : ('t,'w) float)
Proof
  strip_tac >>
  `smt_float_round RNE sign1 r = f` by
    (irule smtfp_rem_round_representable >>
     asm_rewrite_tac []) >>
  `smt_float_round RNE sign2 r = f` by
    (irule smtfp_rem_round_representable >>
     asm_rewrite_tac []) >>
  qpat_assum `smt_float_round RNE sign1 r = f` (fn h1 =>
    qpat_assum `smt_float_round RNE sign2 r = f` (fn h2 =>
      ACCEPT_TAC (TRANS h1 (SYM h2))))
QED

Theorem smtfp_rem_scaled_finite_result:
  2 <= dimindex (:'w) /\
  float_is_finite (xf : ('t,'w) float) /\
  float_is_finite (yf : ('t,'w) float) /\
  float_to_real xf =
    (if (sx : word1) = 1w then -(&A * c) else &A * c) /\
  float_to_real yf =
    (if (sy : word1) = 1w then -(&B * c) else &B * c) /\
  0 < B /\ 0 < c /\ r = A MOD B /\
  up = (B - r < r \/ B - r = r /\ ODD (A DIV B)) /\
  M = (if up then B - r else r) ==>
  let rr = float_to_real xf - float_to_real yf *
    real_of_int (smt_nearest_integer
      (float_to_real xf / float_to_real yf)) in
    (?f : ('t,'w) float. float_value f = Float rr) /\
    (0 < M ==> rr <> 0)
Proof
  strip_tac >> rewrite_tac [LET_THM] >> BETA_TAC >>
  `abs (float_to_real xf - float_to_real yf *
     real_of_int (smt_nearest_integer
       (float_to_real xf / float_to_real yf))) = &M * c /\
   abs (float_to_real xf - float_to_real yf *
     real_of_int (smt_nearest_integer
       (float_to_real xf / float_to_real yf))) <=
     abs (float_to_real xf) /\
   abs (float_to_real xf - float_to_real yf *
     real_of_int (smt_nearest_integer
       (float_to_real xf / float_to_real yf))) <
     abs (float_to_real yf)` by
    (qpat_assum `float_to_real xf = _` (fn hx =>
       qpat_assum `float_to_real yf = _` (fn hy =>
         rewrite_tac [hx,hy])) >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_rem_scaled_bound)) >>
     metis_tac []) >>
  conj_tac
  >- (irule smtfp_rem_representable >>
      fs [LET_THM]) >>
  strip_tac >>
  `0 < (&M : real) * c` by simp [REAL_LT_MUL] >>
  strip_tac >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem smtfp_rem_scale_swap[local]:
  ax + by = ay + bx + k ==>
  2 pow ax / 2 pow (bx + k + t + 3) =
  2 pow ay / 2 pow (by + t + 3)
Proof
  strip_tac >>
  irule (RealField.REAL_FIELD
    ``(p:real) <> 0 /\ q <> 0 /\ u * p = a * q ==>
      u / q = a / p``) >>
  simp [] >>
  rewrite_tac [GSYM REAL_POW_ADD] >>
  AP_TERM_TAC >> decide_tac
QED

Theorem smtfp_rem_one_unshifted[local]:
  kx = (if p then 0 else dx) /\
  ky = (if p then dy else 0) /\
  A = nx * 2 ** (kx + 3) /\
  B = ny * 2 ** (ky + 3) ==>
  A = nx * 2 ** 3 \/ B = ny * 2 ** 3
Proof
  strip_tac >> Cases_on `p` >> fs []
QED

Theorem smtfp_word_rem_wide_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'h) = 2 * dimindex (:'s) /\
  2 * (words$INT_MAX (:'w) + dimindex (:'t) + 3) <=
    words$INT_MIN (:'c) /\
  dimindex (:'w) + 2 <= dimindex (:'c) /\
  2 * words$INT_MAX (:'w) + 2 * dimindex (:'t) + 5 <=
    dimindex (:'d) ==>
  smtfp_word_rem_wide sx (ex : 'w word) (fx : 't word)
    sy ey fy (ARB : ('m # 's # 'd # 'h # 'c) itself) =
  smtfp_rem (smtfp_bits sx ex fx) (smtfp_bits sy ey fy)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  rewrite_tac [smtfp_rem_bits_cases] >>
  simp_tac bool_ss [LET_THM] >>
  BETA_TAC >>
  Cases_on `smtfp_nan_pattern ex fx \/
    smtfp_nan_pattern ey fy \/ ex = UINT_MAXw \/
    (ey = 0w /\ fy = 0w)`
  >- (
      asm_simp_tac bool_ss [smtfp_word_rem_wide_def,
        smtfp_word_rem_fields_wide_def, LET_THM,
        pairTheory.UNCURRY_DEF] >>
      BETA_TAC >> simp []) >>
  Cases_on `ey = UINT_MAXw`
  >- (
      asm_simp_tac bool_ss [smtfp_word_rem_wide_def,
        smtfp_word_rem_fields_wide_def, LET_THM,
        pairTheory.UNCURRY_DEF] >>
      BETA_TAC >> simp []) >>
  Cases_on `ex = 0w /\ fx = 0w`
  >- (
      asm_simp_tac bool_ss [smtfp_word_rem_wide_def,
        smtfp_word_rem_fields_wide_def, LET_THM,
        pairTheory.UNCURRY_DEF] >>
      BETA_TAC >> simp [smtfp_SmtFp_round_zero] >>
      simp [float_to_real_def, REAL_DIV_LZERO,
        smt_nearest_integer_basic, smtfp_SmtFp_round_zero] >>
      wordsLib.Cases_on_word_value `sx` >> EVAL_TAC) >>
  asm_simp_tac bool_ss [] >>
  fs [DE_MORGAN_THM] >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `N = words$INT_MAX (:'w)` >>
  `0 < t` by simp [Abbr `t`] >>
  `0 < N` by
    (
     `dimword (:'w) = 2 * words$INT_MIN (:'w) /\
      N = words$INT_MIN (:'w) - 1` by
       (simp [Abbr `N`, dimword_IS_TWICE_INT_MIN,
         wordsTheory.INT_MAX_def] ) >>
     `2 <= words$INT_MIN (:'w)` by
       (`2 ** 1 <= 2 ** (dimindex (:'w) - 1)` by
          (
           simp [EXP_BASE_LE_MONO]) >>
        fs [wordsTheory.INT_MIN_def]) >>
     decide_tac) >>
  `N + t <= words$INT_MAX (:'c)` by
    (simp [wordsTheory.INT_MAX_def] >> decide_tac) >>
  `2 * (N + t) <= words$INT_MIN (:'c)` by decide_tac >>
  `?sigx expx. smtfp_word_unpack ex fx =
    (sigx : 'm word, expx : 'c word)` by
    metis_tac [pairTheory.PAIR] >>
  `?sigy expy. smtfp_word_unpack ey fy =
    (sigy : 'm word, expy : 'c word)` by
    metis_tac [pairTheory.PAIR] >>
  mp_tac (Q.INST [`e` |-> `ex`, `f` |-> `fx`,
    `sig` |-> `sigx`, `exp` |-> `expx`,
    `s` |-> `sx`] (SPEC_ALL smtfp_word_unpack_exact)) >>
  impl_tac >- fs [Abbr `t`, Abbr `N`] >>
  strip_tac >>
  rename [`w2i expx = &ax - &bx`] >>
  mp_tac (Q.INST [`e` |-> `ey`, `f` |-> `fy`,
    `sig` |-> `sigy`, `exp` |-> `expy`,
    `s` |-> `sy`] (SPEC_ALL smtfp_word_unpack_exact)) >>
  impl_tac >- fs [Abbr `t`, Abbr `N`] >>
  strip_tac >>
  rename [`w2i expy = &ay - &by`] >>
  qabbrev_tac `kx = if expx < expy then 0 else w2n (expx - expy)` >>
  qabbrev_tac `ky = if expx < expy then w2n (expy - expx) else 0` >>
  `ay + bx + kx = ax + by + ky /\
   kx <= 2 * N + t /\ ky <= 2 * N + t` by
    (qunabbrev_tac `kx` >> qunabbrev_tac `ky` >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
      smtfp_rem_exponent_relation)) >>
     fs [Abbr `N`, Abbr `t`] ) >>
  qabbrev_tac `nx = w2n sigx` >>
  qabbrev_tac `ny = w2n sigy` >>
  qabbrev_tac `A = nx * 2 ** (kx + 3)` >>
  qabbrev_tac `B = ny * 2 ** (ky + 3)` >>
  qabbrev_tac `c = 2 pow ax / 2 pow (bx + kx + t + 3)` >>
  `0 < ny` by
    (`0 < 2 ** dimindex (:'t)` by simp [] >>
     decide_tac) >>
  `0 < ny /\ 0 < B /\ 0 < c` by
    simp [Abbr `ny`, Abbr `B`, Abbr `c`] >>
  `A < dimword (:'d) /\ B < dimword (:'d)` by
    (qunabbrev_tac `A` >> qunabbrev_tac `B` >>
     qunabbrev_tac `nx` >> qunabbrev_tac `ny` >>
     irule smtfp_rem_dividend_capacity >>
     qexists_tac `N` >> qexists_tac `t` >>
     fs [Abbr `N`, Abbr `t`]) >>
  `smtfp_word_rem_operands sigx expx sigy expy
     (ARB : 'd word) = (n2w A, n2w B)` by
    (simp_tac bool_ss
       [SIMP_RULE bool_ss [LET_THM]
          smtfp_word_rem_operands_words,
        Abbr `A`, Abbr `B`, Abbr `nx`, Abbr `ny`,
        Abbr `kx`, Abbr `ky`] >>
     BETA_TAC) >>
  `float_to_real <|Sign := sx; Exponent := ex;
      Significand := fx|> =
      (if sx = 1w then -(&A * c) else &A * c) /\
   float_to_real <|Sign := sy; Exponent := ey;
      Significand := fy|> =
      (if sy = 1w then -(&B * c) else &B * c)` by
    (qunabbrev_tac `A` >> qunabbrev_tac `B` >>
     qunabbrev_tac `c` >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_rem_scaled_operands)) >>
     conj_tac >- fs [Abbr `nx`, Abbr `t`] >>
     qexists_tac `ay` >> qexists_tac `by` >>
     fs [Abbr `ny`, Abbr `t`] ) >>
  qabbrev_tac `r = A MOD B` >>
  qabbrev_tac `takeup = (B - r < r \/
    (B - r = r /\ ODD (A DIV B)))` >>
  qabbrev_tac `M = if takeup then B - r else r` >>
  `M <= A /\ M < B` by
    (qunabbrev_tac `M` >> qunabbrev_tac `takeup` >>
     qunabbrev_tac `r` >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_rem_magnitude_bound)) >>
     asm_rewrite_tac []) >>
  `A = w2n sigx * 2 ** 3 \/
   B = w2n sigy * 2 ** 3` by
    (irule smtfp_rem_one_unshifted >>
     MAP_EVERY qexists_tac
       [`w2n (expx - expy)`, `w2n (expy - expx)`,
        `kx`, `ky`, `expx < expy`] >>
     simp_tac bool_ss [Abbr `A`, Abbr `B`, Abbr `nx`, Abbr `ny`,
       Abbr `kx`, Abbr `ky`] ) >>
  `M < 2 ** (dimindex (:'t) + 4)` by
    (qunabbrev_tac `M` >> qunabbrev_tac `takeup` >>
     qunabbrev_tac `r` >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_rem_magnitude_small)) >>
     conj_tac >- asm_rewrite_tac [] >>
     conj_tac >- (simp_tac bool_ss [Abbr `t`] >>
                    asm_rewrite_tac []) >>
     MAP_EVERY qexists_tac [`sigx`, `sigy`] >>
     metis_tac []) >>
  `M < dimword (:'s)` by
    (`dimword (:'s) = 2 ** (dimindex (:'t) + 5)` by
       fs [dimword_def, Abbr `t`] >>
     asm_rewrite_tac [] >>
     irule LESS_TRANS >>
     qexists_tac `2 ** (dimindex (:'t) + 4)` >>
     asm_rewrite_tac [] >> simp [EXP_BASE_LT_MONO]) >>
  `float_is_finite
     (<|Sign := sx; Exponent := ex; Significand := fx|> :
       ('t,'w) float) /\
   float_is_finite
     (<|Sign := sy; Exponent := ey; Significand := fy|> :
       ('t,'w) float)` by
    simp [binary_ieeeTheory.float_is_finite_def,
      binary_ieeeTheory.float_value_def] >>
  `(?f : ('t,'w) float.
      float_value f = Float
        (float_to_real
          <|Sign := sx; Exponent := ex; Significand := fx|> -
         float_to_real
          <|Sign := sy; Exponent := ey; Significand := fy|> *
         real_of_int (smt_nearest_integer
           (float_to_real
             <|Sign := sx; Exponent := ex; Significand := fx|> /
            float_to_real
             <|Sign := sy; Exponent := ey;
               Significand := fy|>)))) /\
   (0 < M ==>
      float_to_real
        <|Sign := sx; Exponent := ex; Significand := fx|> -
      float_to_real
        <|Sign := sy; Exponent := ey; Significand := fy|> *
      real_of_int (smt_nearest_integer
        (float_to_real
          <|Sign := sx; Exponent := ex; Significand := fx|> /
         float_to_real
          <|Sign := sy; Exponent := ey; Significand := fy|>)) <> 0)` by
    (irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
      smtfp_rem_scaled_finite_result)) >>
     conj_tac >- simp [binary_ieeeTheory.float_is_finite_def,
       binary_ieeeTheory.float_value_def] >>
     conj_tac >- simp [binary_ieeeTheory.float_is_finite_def,
       binary_ieeeTheory.float_value_def] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     MAP_EVERY qexists_tac [`A`, `B`, `c`, `r`,
       `sx`, `sy`, `takeup`] >>
     fs [Abbr `r`, Abbr `takeup`, Abbr `M`]) >>
  Cases_on `M = 0` >>
  ((qpat_assum `M = 0` assume_tac >>
      irule smtfp_word_rem_finite_zero >>
      rpt (conj_tac >- fs []) >>
      MAP_EVERY qexists_tac [`A`, `B`, `M`, `c`,
        `expx`, `expy`, `r`, `sigx`, `sigy`, `takeup`] >>
      asm_rewrite_tac [REAL_LT_IMP_NE] >>
      conj_tac >- realLib.REAL_ASM_ARITH_TAC >>
      conj_tac >-
        (simp_tac bool_ss [Abbr `takeup`] >>
         asm_rewrite_tac []) >>
      conj_tac >- metis_tac [Abbr `M`] >>
      simp_tac bool_ss [Abbr `r`, Abbr `A`, Abbr `nx`,
        Abbr `kx`] >>
      asm_simp_tac bool_ss [] )
    ORELSE ALL_TAC) >>
  `0 < M` by decide_tac >>
  `?ar br.
    w2i (if expx < expy then expx else expy) = &ar - &br /\
    0 < ar /\ ar <= 2 * words$INT_MAX (:'w) /\
    words$INT_MAX (:'w) <= br /\
    br <= words$INT_MAX (:'w) + dimindex (:'t) /\
    c = 2 pow ar / 2 pow (br + dimindex (:'t) + 3)` by
    (Cases_on `expx < expy`
     >- (qexists_tac `ax` >> qexists_tac `bx` >>
         asm_simp_tac bool_ss
           [Abbr `c`, Abbr `kx`, Abbr `t`] >>
         simp_tac bool_ss [ADD_CLAUSES] ) >>
     qexists_tac `ay` >> qexists_tac `by` >>
     `ky = 0` by asm_simp_tac bool_ss [Abbr `ky`] >>
     asm_simp_tac bool_ss [Abbr `c`, Abbr `t`] >>
     irule smtfp_rem_scale_swap >>

     qpat_assum `ky = 0` mp_tac >>
     qpat_assum `ay + bx + kx = ax + by + ky` mp_tac >>
     simp_tac bool_ss [ADD_CLAUSES] >>
     metis_tac []) >>
  pop_assum strip_assume_tac >>
  rename [`w2i (if expx < expy then expx else expy) =
    &ar - &br`] >>
  `smtfp_word_round_capacity (:'t # 'w)
      (if expx < expy then expx else expy)
      (dimindex (:'s) - 1 - LOG2 M) /\
   w2i (if expx < expy then expx else expy) <=
      &words$INT_MAX (:'w)` by
    (irule smtfp_rem_round_capacity >>
     asm_simp_tac bool_ss [Abbr `N`, Abbr `t`] >>
     conj_tac >-
       (simp_tac bool_ss [ADD_ASSOC] >>
        decide_tac) >>
     qexists_tac `ar` >> qexists_tac `br` >>
     asm_simp_tac bool_ss [] ) >>
  qabbrev_tac `rr =
    float_to_real
      <|Sign := sx; Exponent := ex; Significand := fx|> -
    float_to_real
      <|Sign := sy; Exponent := ey; Significand := fy|> *
    real_of_int (smt_nearest_integer
      (float_to_real
        <|Sign := sx; Exponent := ex; Significand := fx|> /
       float_to_real
        <|Sign := sy; Exponent := ey; Significand := fy|>))` >>
  `smtfp_word_rem_wide sx ex fx sy ey fy
      (ARB : ('m # 's # 'd # 'h # 'c) itself) =
    (SmtFp (canon (smt_float_round RNE
      ((if takeup then ~(sx : word1) else sx) = 1w) rr)) :
      ('t,'w) smtfp)` by
    (qunabbrev_tac `rr` >>
     irule smtfp_word_rem_finite_nonzero >>
     rpt (conj_tac >- fs []) >>
     MAP_EVERY qexists_tac [`A`, `B`, `M`, `ar`, `br`,
       `c`, `expx`, `expy`, `r`, `sigx`, `sigy`] >>
     asm_rewrite_tac [] >>
     conj_tac >-
       (simp_tac bool_ss [Abbr `takeup`] >>
        asm_simp_tac bool_ss []) >>
     conj_tac >- metis_tac [Abbr `M`] >>
     simp_tac bool_ss [Abbr `r`] >>
     asm_simp_tac bool_ss []) >>
  qpat_assum
    `smtfp_word_rem_wide sx ex fx sy ey fy _ = _`
    (fn th => once_rewrite_tac [th]) >>
  AP_TERM_TAC >> AP_TERM_TAC >>
  irule smtfp_rem_round_nonzero_sign >>
  metis_tac []
QED

Theorem smtfp_word_rem_wide_gap_one:
  ~(smtfp_nan_pattern ex fx) /\
  ~(smtfp_nan_pattern ey fy) /\
  ex <> UINT_MAXw /\ ey <> UINT_MAXw /\
  ~(ex = 0w /\ fx = 0w) /\ ~(ey = 0w /\ fy = 0w) /\
  smtfp_word_unpack ex fx = (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack ey fy = (sigy : 'm word, expy : 'c word) /\
  expx < expy /\ w2n (expy - expx) = 1 /\
  nx = w2n sigx /\ ny = w2n sigy /\
  0 < ny /\ ny < nx /\ nx < 2 * ny /\
  8 * nx < dimword (:'d) /\ 16 * ny < dimword (:'d) /\
  8 * (2 * ny - nx) < dimword (:'s) ==>
  smtfp_word_rem_wide sx ex fx sy ey fy
    (ARB : ('m # 's # 'd # 'h # 'c) itself) =
  smtfp_word_round RNE (~sx)
    (n2w (8 * (2 * ny - nx)) : 's word)
    expx (ARB : 'h word) : ('t,'w) smtfp
Proof
  strip_tac >>
  `0 < 8 * (2 * ny - nx) /\
   8 * (2 * ny - nx) < dimword (:'d)` by decide_tac >>
  `2 ** (0 + 3) = 8 /\ 2 ** (1 + 3) = 16` by EVAL_TAC >>
  `smtfp_word_rem_operands sigx expx sigy expy
      (ARB : 'd word) = (n2w (nx * 8), n2w (ny * 16))` by
    (mp_tac (SIMP_RULE bool_ss [LET_THM]
       smtfp_word_rem_operands_words) >>
     asm_simp_tac bool_ss []) >>
  `nx * 8 = 8 * nx /\ ny * 16 = 16 * ny` by decide_tac >>
  `smtfp_word_rem_operands sigx expx sigy expy
      (ARB : 'd word) = (n2w (8 * nx), n2w (16 * ny))` by
    asm_rewrite_tac [] >>
  `smtfp_word_rem_quotrem (n2w (8 * nx) : 'd word)
      (n2w (16 * ny)) =
    (T, n2w (8 * (2 * ny - nx)))` by
    (irule smtfp_word_rem_quotrem_one >>
     asm_rewrite_tac []) >>
  `smtfp_word_rem_wide sx ex fx sy ey fy
      (ARB : ('m # 's # 'd # 'h # 'c) itself) =
    if 8 * (2 * ny - nx) = 0 then smtfp_bits sx 0w 0w
    else smtfp_word_round RNE (~sx)
      (n2w (8 * (2 * ny - nx)) : 's word)
      expx (ARB : 'h word)` by
    (mp_tac (Q.INST
       [`A` |-> `8 * nx`, `B` |-> `16 * ny`,
        `M` |-> `8 * (2 * ny - nx)`, `up` |-> `T`,
        `sigx` |-> `sigx : 'm word`,
        `sigy` |-> `sigy : 'm word`,
        `expx` |-> `expx : 'c word`,
        `expy` |-> `expy : 'c word`]
       (SPEC_ALL smtfp_word_rem_circuit_split)) >>
     impl_tac >- (asm_rewrite_tac [] >> decide_tac) >>
     asm_simp_tac bool_ss []) >>
  fs []
QED

Theorem smtfp_word_rem_one_magnitude:
  nx = w2n (sigx : 'm word) /\
  ny = w2n (sigy : 'm word) /\ nx <= 2 * ny ==>
  ((((w2w sigy : 's word) << 1) - w2w sigx) << 3) =
    n2w (8 * (2 * ny - nx))
Proof
  strip_tac >>
  `(((w2w sigy : 's word) << 1) - w2w sigx) =
    n2w (2 * ny - nx)` by
    (asm_simp_tac std_ss [w2w_def, WORD_MUL_LSL,
       word_mul_n2w, MULT_COMM] >>
     irule (GSYM n2w_sub) >> decide_tac) >>
  asm_simp_tac std_ss [WORD_MUL_LSL, word_mul_n2w, MULT_COMM]
QED

(* Negative normalized exponent gaps need no widened division.  With a gap
   of one, the nearest quotient is zero at and below the halfway tie, and
   one above it.  The latter residue is 2*sigy-sigx at exponent expx.
   Under expx < expy, a difference other than one is at least two. *)
Definition smtfp_word_rem_fields_def:
  smtfp_word_rem_fields (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('m # 's # 'd # 'h # 'c) itself) :
      word1 # 'w word # 't word =
    let xzero = (ex = 0w /\ fx = 0w) in
    let yzero = (ey = 0w /\ fy = 0w) in
    if smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy \/
       ex = UINT_MAXw \/ yzero then (0w, UINT_MAXw, 1w)
    else if ey = UINT_MAXw \/ xzero then (sx, ex, fx)
    else
      let (sigx, expx) = smtfp_word_unpack ex fx :
        'm word # 'c word in
      let (sigy, expy) = smtfp_word_unpack ey fy :
        'm word # 'c word in
      if expx < expy /\ expy - expx <> 1w then (sx, ex, fx)
      else if expx < expy /\ expy - expx = 1w then
        if sigx <=+ sigy then (sx, ex, fx)
        else
          let magnitude =
            (((w2w sigy : 's word) << 1) - w2w sigx) << 3 in
          let sign = ~sx in
          let (e, f) = smtfp_word_round_fields RNE sign
            magnitude expx (ARB : 'h word) in
            (sign, e, f)
      else smtfp_word_rem_fields_wide sx ex fx sy ey fy widths
End

Definition smtfp_word_rem_def:
  smtfp_word_rem (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('m # 's # 'd # 'h # 'c) itself) : ('t,'w) smtfp =
    let (sign, exponent, fraction) =
      smtfp_word_rem_fields sx ex fx sy ey fy widths in
      smtfp_bits sign exponent fraction
End

Theorem smtfp_word_rem_fast_zero:
  2 <= dimindex (:'w) /\
  ~(smtfp_nan_pattern (ex : 'w word) fx) /\
  ~(smtfp_nan_pattern ey fy) /\
  ex <> UINT_MAXw /\ ey <> UINT_MAXw /\
  ~(ex = 0w /\ fx = 0w) /\ ~(ey = 0w /\ fy = 0w) /\
  smtfp_word_unpack ex fx = (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack ey fy = (sigy : 'm word, expy : 'c word) /\
  expx < expy /\
  (expy - expx <> 1w \/ sigx <=+ sigy) /\
  0 < B /\ c <> (0 : real) /\ 2 * A <= B /\
  float_to_real <|Sign := sx; Exponent := ex; Significand := fx|> =
    (if sx = 1w then -(&A * c) else &A * c) /\
  float_to_real <|Sign := sy; Exponent := ey; Significand := fy|> =
    (if sy = 1w then -(&B * c) else &B * c) /\
  smtfp_word_rem_wide sx ex fx sy ey fy
    (ARB : ('m # 's # 'd # 'h # 'c) itself) =
  smtfp_rem (smtfp_bits sx ex fx) (smtfp_bits sy ey fy) ==>
  smtfp_word_rem sx ex fx sy ey fy
    (ARB : ('m # 's # 'd # 'h # 'c) itself) =
  smtfp_word_rem_wide sx ex fx sy ey fy
    (ARB : ('m # 's # 'd # 'h # 'c) itself)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `smt_nearest_integer
    (float_to_real <|Sign := sx; Exponent := ex; Significand := fx|> /
     float_to_real <|Sign := sy; Exponent := ey;
       Significand := fy|>) = 0` by
    (asm_rewrite_tac [] >>
     irule smtfp_rem_scaled_nearest_half >>
     asm_rewrite_tac []) >>
  `smtfp_rem (smtfp_bits sx ex fx) (smtfp_bits sy ey fy) =
   smtfp_bits sx ex fx` by
    (irule smtfp_rem_nearest_zero >> asm_rewrite_tac []) >>
  `smtfp_word_rem sx ex fx sy ey fy
      (ARB : ('m # 's # 'd # 'h # 'c) itself) =
   smtfp_bits sx ex fx` by
    (asm_simp_tac bool_ss [smtfp_word_rem_def,
       smtfp_word_rem_fields_def, LET_THM,
       pairTheory.UNCURRY_DEF] >>
     BETA_TAC >>
     Cases_on `expy - expx = 1w` >> fs []) >>
  metis_tac []
QED

Theorem smtfp_word_rem_fast_one:
  ~(smtfp_nan_pattern ex fx) /\
  ~(smtfp_nan_pattern ey fy) /\
  ex <> UINT_MAXw /\ ey <> UINT_MAXw /\
  ~(ex = 0w /\ fx = 0w) /\ ~(ey = 0w /\ fy = 0w) /\
  smtfp_word_unpack ex fx = (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack ey fy = (sigy : 'm word, expy : 'c word) /\
  expx < expy /\ expy - expx = 1w /\
  nx = w2n sigx /\ ny = w2n sigy /\
  0 < ny /\ ny < nx /\ nx < 2 * ny /\
  8 * nx < dimword (:'d) /\ 16 * ny < dimword (:'d) /\
  8 * (2 * ny - nx) < dimword (:'s) ==>
  smtfp_word_rem sx ex fx sy ey fy
    (ARB : ('m # 's # 'd # 'h # 'c) itself) =
  smtfp_word_rem_wide sx ex fx sy ey fy
    (ARB : ('m # 's # 'd # 'h # 'c) itself)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `w2n (expy - expx) = 1` by
    asm_simp_tac bool_ss [word_1_n2w, ONE_LT_dimword] >>
  `smtfp_word_rem_wide sx ex fx sy ey fy
      (ARB : ('m # 's # 'd # 'h # 'c) itself) =
    smtfp_word_round RNE (~sx)
      (n2w (8 * (2 * ny - nx)) : 's word)
      expx (ARB : 'h word)` by
    (irule (Q.INST
       [`sigx` |-> `sigx : 'm word`,
        `sigy` |-> `sigy : 'm word`,
        `expx` |-> `expx : 'c word`,
        `expy` |-> `expy : 'c word`]
       (SPEC_ALL smtfp_word_rem_wide_gap_one)) >>
     asm_rewrite_tac [] >>
     conj_tac >-
       (qexists_tac `sigx` >> asm_rewrite_tac []) >>
     qexists_tac `expy` >> qexists_tac `sigy` >>
     asm_rewrite_tac []) >>
  `((((w2w sigy : 's word) << 1) - w2w sigx) << 3) =
     n2w (8 * (2 * ny - nx))` by
    (irule smtfp_word_rem_one_magnitude >>
     asm_rewrite_tac [] >> decide_tac) >>
  `~(sigx <=+ sigy)` by fs [WORD_LS] >>
  asm_simp_tac bool_ss [smtfp_word_rem_def,
    smtfp_word_rem_fields_def, LET_THM,
    pairTheory.UNCURRY_DEF] >>
  BETA_TAC >>
  asm_simp_tac bool_ss
    [smtfloatWordRoundTheory.smtfp_word_round_def,
     LET_THM, pairTheory.UNCURRY_DEF] >>
  qabbrev_tac `fields = smtfp_word_round_fields RNE (~sx)
    (n2w (8 * (2 * w2n sigy - w2n sigx)) : 's word)
    expx (ARB : 'h word)` >>
  PairCases_on `fields` >> fs [pairTheory.UNCURRY_DEF]
QED

Theorem smtfp_word_rem_fast_eq_wide:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'h) = 2 * dimindex (:'s) /\
  2 * (words$INT_MAX (:'w) + dimindex (:'t) + 3) <=
    words$INT_MIN (:'c) /\
  dimindex (:'w) + 2 <= dimindex (:'c) /\
  2 * words$INT_MAX (:'w) + 2 * dimindex (:'t) + 5 <=
    dimindex (:'d) ==>
  smtfp_word_rem sx (ex : 'w word) (fx : 't word)
    sy ey fy (ARB : ('m # 's # 'd # 'h # 'c) itself) =
  smtfp_word_rem_wide sx ex fx sy ey fy
    (ARB : ('m # 's # 'd # 'h # 'c) itself)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `smtfp_nan_pattern ex fx \/
    smtfp_nan_pattern ey fy \/ ex = UINT_MAXw \/
    (ey = 0w /\ fy = 0w)`
  >- (asm_simp_tac bool_ss [smtfp_word_rem_def,
        smtfp_word_rem_fields_def, smtfp_word_rem_wide_def,
        smtfp_word_rem_fields_wide_def, LET_THM,
        pairTheory.UNCURRY_DEF] >> BETA_TAC >> simp []) >>
  Cases_on `ey = UINT_MAXw`
  >- (asm_simp_tac bool_ss [smtfp_word_rem_def,
        smtfp_word_rem_fields_def, smtfp_word_rem_wide_def,
        smtfp_word_rem_fields_wide_def, LET_THM,
        pairTheory.UNCURRY_DEF] >> BETA_TAC >> simp []) >>
  Cases_on `ex = 0w /\ fx = 0w`
  >- (asm_simp_tac bool_ss [smtfp_word_rem_def,
        smtfp_word_rem_fields_def, smtfp_word_rem_wide_def,
        smtfp_word_rem_fields_wide_def, LET_THM,
        pairTheory.UNCURRY_DEF] >> BETA_TAC >> simp []) >>
  fs [DE_MORGAN_THM] >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `N = words$INT_MAX (:'w)` >>
  `0 < t` by simp [Abbr `t`] >>
  `0 < N` by
    (
     `dimword (:'w) = 2 * words$INT_MIN (:'w) /\
      N = words$INT_MIN (:'w) - 1` by
       (simp [Abbr `N`, dimword_IS_TWICE_INT_MIN,
         wordsTheory.INT_MAX_def] ) >>
     `2 <= words$INT_MIN (:'w)` by
       (`2 ** 1 <= 2 ** (dimindex (:'w) - 1)` by
          (
           simp [EXP_BASE_LE_MONO]) >>
        fs [wordsTheory.INT_MIN_def]) >>
     decide_tac) >>
  `N + t <= words$INT_MAX (:'c)` by
    (simp [wordsTheory.INT_MAX_def] >> decide_tac) >>
  `2 * (N + t) <= words$INT_MIN (:'c)` by decide_tac >>
  `?sigx expx. smtfp_word_unpack ex fx =
    (sigx : 'm word, expx : 'c word)` by
    metis_tac [pairTheory.PAIR] >>
  `?sigy expy. smtfp_word_unpack ey fy =
    (sigy : 'm word, expy : 'c word)` by
    metis_tac [pairTheory.PAIR] >>
  mp_tac (Q.INST [`e` |-> `ex`, `f` |-> `fx`,
    `sig` |-> `sigx`, `exp` |-> `expx`,
    `s` |-> `sx`] (SPEC_ALL smtfp_word_unpack_exact)) >>
  impl_tac >- fs [Abbr `t`, Abbr `N`] >>
  strip_tac >>
  rename [`w2i expx = &ax - &bx`] >>
  mp_tac (Q.INST [`e` |-> `ey`, `f` |-> `fy`,
    `sig` |-> `sigy`, `exp` |-> `expy`,
    `s` |-> `sy`] (SPEC_ALL smtfp_word_unpack_exact)) >>
  impl_tac >- fs [Abbr `t`, Abbr `N`] >>
  strip_tac >>
  rename [`w2i expy = &ay - &by`] >>
  qabbrev_tac `kx = if expx < expy then 0 else w2n (expx - expy)` >>
  qabbrev_tac `ky = if expx < expy then w2n (expy - expx) else 0` >>
  `ay + bx + kx = ax + by + ky /\
   kx <= 2 * N + t /\ ky <= 2 * N + t` by
    (qunabbrev_tac `kx` >> qunabbrev_tac `ky` >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
      smtfp_rem_exponent_relation)) >>
     fs [Abbr `N`, Abbr `t`] ) >>
  qabbrev_tac `nx = w2n sigx` >>
  qabbrev_tac `ny = w2n sigy` >>
  qabbrev_tac `A = nx * 2 ** (kx + 3)` >>
  qabbrev_tac `B = ny * 2 ** (ky + 3)` >>
  qabbrev_tac `c = 2 pow ax / 2 pow (bx + kx + t + 3)` >>
  `0 < ny` by
    (`0 < 2 ** dimindex (:'t)` by simp [] >>
     decide_tac) >>
  `2 ** t <= ny` by
    (simp_tac bool_ss [Abbr `t`, Abbr `ny`] >>
     qpat_assum
       `2 ** dimindex (:'t) <= w2n sigy` ACCEPT_TAC) >>
  `0 < ny /\ 0 < B /\ 0 < c` by
    simp [Abbr `ny`, Abbr `B`, Abbr `c`] >>
  `A < dimword (:'d) /\ B < dimword (:'d)` by
    (qunabbrev_tac `A` >> qunabbrev_tac `B` >>
     qunabbrev_tac `nx` >> qunabbrev_tac `ny` >>
     irule smtfp_rem_dividend_capacity >>
     qexists_tac `N` >> qexists_tac `t` >>
     fs [Abbr `N`, Abbr `t`]) >>
  `smtfp_word_rem_operands sigx expx sigy expy
     (ARB : 'd word) = (n2w A, n2w B)` by
    (simp_tac bool_ss
       [SIMP_RULE bool_ss [LET_THM]
          smtfp_word_rem_operands_words,
        Abbr `A`, Abbr `B`, Abbr `nx`, Abbr `ny`,
        Abbr `kx`, Abbr `ky`] >>
     BETA_TAC) >>
  `float_to_real <|Sign := sx; Exponent := ex;
      Significand := fx|> =
      (if sx = 1w then -(&A * c) else &A * c) /\
   float_to_real <|Sign := sy; Exponent := ey;
      Significand := fy|> =
      (if sy = 1w then -(&B * c) else &B * c)` by
    (qunabbrev_tac `A` >> qunabbrev_tac `B` >>
     qunabbrev_tac `c` >>
     irule (BETA_RULE (PURE_REWRITE_RULE [LET_THM]
       smtfp_rem_scaled_operands)) >>
     conj_tac >- fs [Abbr `nx`, Abbr `t`] >>
     qexists_tac `ay` >> qexists_tac `by` >>
     fs [Abbr `ny`, Abbr `t`] ) >>
  `dimword (:'m) = 2 ** (t + 1)` by
    asm_simp_tac std_ss [dimword_def, Abbr `t`] >>
  `nx < 2 ** (t + 1)` by
    (qpat_assum `dimword (:'m) = 2 ** (t + 1)`
       (fn th => once_rewrite_tac [GSYM th]) >>
     simp [Abbr `nx`, w2n_lt]) >>
  `c <> (0 : real)` by realLib.REAL_ASM_ARITH_TAC >>
  Cases_on `expx < expy`
  >- (`smtfp_word_rem_wide sx ex fx sy ey fy
          (ARB : ('m # 's # 'd # 'h # 'c) itself) =
        smtfp_rem (smtfp_bits sx ex fx) (smtfp_bits sy ey fy)` by
        (irule smtfp_word_rem_wide_exact >>
         asm_rewrite_tac [] >>
         fs [Abbr `N`, Abbr `t`]) >>
      `kx = 0 /\ ky = w2n (expy - expx)` by
        fs [Abbr `kx`, Abbr `ky`] >>
      `expy - expx <> 0w` by
        (strip_tac >>
         `expy = expx` by
           (once_rewrite_tac [GSYM WORD_EQ_SUB_ZERO] >>
            asm_rewrite_tac []) >>
         fs []) >>
      `w2n (expy - expx) <> 0` by
        (once_rewrite_tac [w2n_eq_0] >> asm_rewrite_tac []) >>
      `ky <> 0` by
        (qpat_assum `ky = w2n (expy - expx)`
           (fn th => once_rewrite_tac [th]) >>
         qpat_assum `w2n (expy - expx) <> 0` ACCEPT_TAC) >>
      `0 < ky` by
        (qpat_assum `ky <> 0`
           (fn th => ACCEPT_TAC (EQ_MP
             (Q.SPEC `ky` arithmeticTheory.NOT_ZERO_LT_ZERO) th))) >>
      Cases_on `ky = 1`
      >- (`w2n (expy - expx) = 1` by
            (qpat_assum `ky = w2n (expy - expx)` (fn gap =>
               qpat_assum `ky = 1` (fn one =>
                 ACCEPT_TAC (TRANS (SYM gap) one)))) >>
          `w2n (1w : 'c word) = 1` by
            simp [word_1_n2w, ONE_LT_dimword] >>
          `expy - expx = 1w` by
            (once_rewrite_tac [GSYM w2n_11] >>
             qpat_assum `w2n (expy - expx) = 1`
               (fn th => once_rewrite_tac [th]) >>
             qpat_assum `w2n (1w : 'c word) = 1`
               (fn th => once_rewrite_tac [th]) >>
             REFL_TAC) >>
          `A = 8 * nx /\ B = 16 * ny` by
            (simp_tac bool_ss [Abbr `A`, Abbr `B`] >>
             qpat_assum `kx = 0`
               (fn th => once_rewrite_tac [th]) >>
             qpat_assum `ky = 1`
               (fn th => once_rewrite_tac [th]) >>
             simp_tac bool_ss
               [EVAL ``2 ** (0 + 3)``, EVAL ``2 ** (1 + 3)``,
                MULT_COMM]) >>
          Cases_on `sigx <=+ sigy`
          >- (`nx <= ny` by
                (simp_tac bool_ss
                   [Abbr `nx`, Abbr `ny`, GSYM WORD_LS] >>
                 qpat_assum `sigx <=+ sigy` ACCEPT_TAC) >>
              `2 * A <= B` by decide_tac >>
              irule smtfp_word_rem_fast_zero >>
              asm_simp_tac bool_ss
                [GSYM wordsTheory.WORD_NEG_1] >>
              conj_tac >-
                (qexists_tac `A` >> qexists_tac `B` >>
                 qexists_tac `c` >>
                 rpt conj_tac
                 >- (qpat_assum `c <> (0 : real)` ACCEPT_TAC)
                 >- (simp [Abbr `B`])
                 >- (qpat_assum `2 * A <= B` ACCEPT_TAC)
                 >- (qpat_assum `A = 8 * nx`
                       (fn th => once_rewrite_tac
                         [SYM th]) >>
                     REFL_TAC) >>
                 qpat_assum `B = 16 * ny`
                   (fn th => once_rewrite_tac
                     [SYM th]) >>
                 REFL_TAC) >>
              qexists_tac `expx` >> qexists_tac `expy` >>
              qexists_tac `sigx` >> qexists_tac `sigy` >>
              rpt conj_tac
              >- REFL_TAC >- REFL_TAC
              >- (strip_tac >>
                  qpat_assum `sigx <=+ sigy` ACCEPT_TAC) >>
              qpat_assum `expx < expy` ACCEPT_TAC) >>
          `~(nx <= ny)` by
            (simp_tac bool_ss
               [Abbr `nx`, Abbr `ny`, GSYM WORD_LS] >>
             qpat_assum `~(sigx <=+ sigy)` ACCEPT_TAC) >>
          `ny < nx` by decide_tac >>
          `2 ** (t + 1) = 2 * 2 ** t` by
            simp [EXP_ADD, MULT_COMM] >>
          `nx < 2 * ny` by decide_tac >>
          `8 * nx < dimword (:'s)` by
            (`nx * 2 ** (0 + 3) < dimword (:'s)` by
               (irule (Q.INST [`m` |-> `t + 1`]
                 (SPEC_ALL smtfp_rem_shift_capacity)) >>
                qexists_tac `t` >>
                conj_tac >-
                  (qpat_assum `nx < 2 ** (t + 1)` ACCEPT_TAC) >>
                qpat_assum `dimindex (:'s) = t + 5`
                  (fn th => once_rewrite_tac [th]) >>
                decide_tac) >>
             qpat_assum
               `nx * 2 ** (0 + 3) < dimword (:'s)`
               (fn th => mp_tac th) >>
             simp_tac bool_ss [EVAL ``2 ** (0 + 3)``] >>
             decide_tac) >>
          `8 * (2 * ny - nx) < dimword (:'s)` by decide_tac >>
          irule smtfp_word_rem_fast_one >>
          asm_simp_tac bool_ss
            [GSYM wordsTheory.WORD_NEG_1] >>
          qexists_tac `expx` >> qexists_tac `expy` >>
          qexists_tac `sigx` >> qexists_tac `sigy` >>
          asm_simp_tac bool_ss [Abbr `nx`, Abbr `ny`] >>
          decide_tac) >>
      `2 <= ky` by decide_tac >>
      `expy - expx <> 1w` by
        (strip_tac >>
         `w2n (expy - expx) = 1` by
           asm_simp_tac bool_ss [word_1_n2w, ONE_LT_dimword] >>
         fs []) >>
      `2 * A < B` by
        (mp_tac (Q.INST [`t` |-> `t`, `ny` |-> `ny`,
          `nx` |-> `nx`, `k` |-> `ky`]
          (SPEC_ALL smtfp_rem_gap_two)) >>
         asm_simp_tac bool_ss [Abbr `A`, Abbr `B`, EXP_0] >>
         strip_tac >>
         simp_tac bool_ss
           [EVAL ``2 ** (0 + 3)``, EVAL ``2 ** 3``] >>
         qpat_assum
           `2 * (nx * 2 ** 3) <
              ny * 2 ** (w2n (expy - expx) + 3)`
           (fn th => mp_tac th) >>
         simp_tac bool_ss [EVAL ``2 ** 3``]) >>
      irule smtfp_word_rem_fast_zero >>
      asm_simp_tac bool_ss
        [GSYM wordsTheory.WORD_NEG_1] >>
      conj_tac >-
        (qexists_tac `A` >> qexists_tac `B` >>
         qexists_tac `c` >>
         rpt conj_tac
         >- (qpat_assum `c <> (0 : real)` ACCEPT_TAC)
         >- simp [Abbr `B`]
         >- decide_tac
         >- REFL_TAC >> REFL_TAC) >>
      qexists_tac `expx` >> qexists_tac `expy` >>
      qexists_tac `sigx` >> qexists_tac `sigy` >>
      rpt conj_tac
      >- REFL_TAC >- REFL_TAC
      >- (qpat_assum `expy - expx <> 1w`
            (fn th => simp_tac bool_ss [th])) >>
      qpat_assum `expx < expy` ACCEPT_TAC) >>
  `~(ey = 0w /\ fy = 0w)` by
    (qpat_assum `ey = 0w ==> fy <> 0w`
       (fn th => mp_tac th) >>
     tautLib.TAUT_TAC) >>
  `~(ex = 0w /\ fx = 0w)` by
    (qpat_assum `ex = 0w ==> fx <> 0w`
       (fn th => mp_tac th) >>
     tautLib.TAUT_TAC) >>
  asm_simp_tac bool_ss [smtfp_word_rem_def,
    smtfp_word_rem_fields_def, smtfp_word_rem_wide_def,
    LET_THM, pairTheory.UNCURRY_DEF,
    GSYM wordsTheory.WORD_NEG_1] >>
  BETA_TAC >>
  asm_simp_tac bool_ss []
QED

Theorem smtfp_word_rem_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'h) = 2 * dimindex (:'s) /\
  2 * (words$INT_MAX (:'w) + dimindex (:'t) + 3) <=
    words$INT_MIN (:'c) /\
  dimindex (:'w) + 2 <= dimindex (:'c) /\
  2 * words$INT_MAX (:'w) + 2 * dimindex (:'t) + 5 <=
    dimindex (:'d) ==>
  smtfp_word_rem sx (ex : 'w word) (fx : 't word)
    sy ey fy (ARB : ('m # 's # 'd # 'h # 'c) itself) =
  smtfp_rem (smtfp_bits sx ex fx) (smtfp_bits sy ey fy)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `smtfp_word_rem sx ex fx sy ey fy
      (ARB : ('m # 's # 'd # 'h # 'c) itself) =
   smtfp_word_rem_wide sx ex fx sy ey fy
      (ARB : ('m # 's # 'd # 'h # 'c) itself)` by
    (irule smtfp_word_rem_fast_eq_wide >> asm_rewrite_tac []) >>
  asm_rewrite_tac [] >>
  irule smtfp_word_rem_wide_exact >> asm_rewrite_tac []
QED

(* The special divisor cases avoid the wide quotient circuit at every
   format. They also give checked replay symbolic special-value rules. *)
Theorem smtfp_rem_pzero:
  smtfp_rem x (smtfp_pzero : ('t,'w) smtfp) = smtfp_nan
Proof
  qspec_then `x` strip_assume_tac smtfp_bits_surjective >>
  `(smtfp_pzero : ('t,'w) smtfp) = smtfp_bits 0w 0w 0w` by
    (irule smtfp_pzero_bits >> simp []) >>
  asm_simp_tac (srw_ss())
    [smtfp_rem_bits_cases, LET_THM, smtfp_nan_pattern_def,
     smtfp_bits_nan]
QED

Theorem smtfp_rem_pinf:
  smtfp_rem x (smtfp_pinf : ('t,'w) smtfp) =
    if smtfp_is_nan x \/ smtfp_is_infinite x then smtfp_nan else x
Proof
  qspec_then `x` strip_assume_tac smtfp_bits_surjective >>
  `(smtfp_pinf : ('t,'w) smtfp) = smtfp_bits 0w UINT_MAXw 0w` by
    (irule smtfp_pinf_bits >> simp []) >>
  asm_simp_tac (srw_ss())
    [smtfp_rem_bits_cases, LET_THM, smtfp_is_nan_bits,
     smtfp_is_infinite_bits, smtfp_nan_pattern_def] >>
  Cases_on `e = UINT_MAXw` >> Cases_on `m = 0w` >>
  fs [smtfp_bits_nan]
QED
