(* Copyright (c) 2026 The HOL4 contributors. *)

(* The unpacked operands of the floating-point operations as word circuits, in
   the shape of those of Z3's [fpa2bv_converter]. *)
Theory smtfloatWordMul
Ancestors
  integer integer_word real binary_ieee smtfloat smtfloatReplay
  smtfloatReplayWord smtfloatReplayEncodeWord smtfloatRound
  smtfloatWordRound words bit arithmetic
Libs
  wordsLib intLib realLib

val _ = intLib.deprecate_int ();

(* The significand, with [t + 1] bits and the top bit set unless the operand is
   zero, and the unbiased signed exponent of a finite operand.  A subnormal
   significand is shifted up by its leading zeros. *)
Definition smtfp_word_unpack_def:
  smtfp_word_unpack (e : 'w word) (f : 't word) : 'm word # 'c word =
    let significand =
      (w2w f : 'm word) ||
      (if e = 0w then 0w else 1w << dimindex (:'t)) in
    let lz = smtfp_word_leading_zeros significand : 'c word in
    let exponent =
      (if e = 0w then 1w else w2w e) - n2w (INT_MAX (:'w)) : 'c word in
      (smtfp_word_lsl_bv significand lz, exponent - lz)
End

(* The value of an unpacked operand, with the powers of two as variables *)
Theorem smtfp_real_unpack_denormal[local]:
  (p:real) <> 0 /\ q <> 0 ==>
  p * q * (2 * (m * inv p * inv q * c)) = m * 2 * c
Proof
  ACCEPT_TAC (RealField.REAL_FIELD
    ``(p:real) <> 0 /\ q <> 0 ==>
      p * q * (2 * (m * inv p * inv q * c)) = m * 2 * c``)
QED

Theorem smtfp_real_unpack_normal[local]:
  (p:real) <> 0 /\ q <> 0 ==>
  p * q * (inv p * x * (1 + m / q) * c) = (q + m) * x * c
Proof
  ACCEPT_TAC (RealField.REAL_FIELD
    ``(p:real) <> 0 /\ q <> 0 ==>
      p * q * (inv p * x * (1 + m / q) * c) = (q + m) * x * c``)
QED

Theorem smtfp_real_cancel_scale[local]:
  (y:real) <> 0 /\ k <> 0 ==> x * k * z / (y * k) = x * z / y
Proof
  ACCEPT_TAC (RealField.REAL_FIELD
    ``(y:real) <> 0 /\ k <> 0 ==> x * k * z / (y * k) = x * z / y``)
QED

(* The unpacked operand is normalised and has the value of the operand: its
   exponent is the difference of two numbers within the bounds below. *)
Theorem smtfp_word_unpack_exact:
  2 <= dimindex (:'w) /\ dimindex (:'m) = dimindex (:'t) + 1 /\
  INT_MAX (:'w) + dimindex (:'t) <= INT_MAX (:'c) /\
  e <> UINT_MAXw /\ ~(e = 0w /\ f = 0w) /\
  smtfp_word_unpack (e : 'w word) (f : 't word) =
    (sig : 'm word, exp : 'c word) ==>
  2 ** dimindex (:'t) <= w2n sig /\
  ?a b.
    w2i exp = &a - &b /\ a <= 2 * INT_MAX (:'w) /\ INT_MAX (:'w) <= b /\
    b <= INT_MAX (:'w) + dimindex (:'t) /\ 0 < a /\
    float_to_real <| Sign := s; Exponent := e; Significand := f |> =
    (if s = 0w then 1 else -1) *
      (&(w2n sig) * 2 pow a / 2 pow (b + dimindex (:'t)))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `B = words$INT_MAX (:'w)` >>
  `0 < t` by simp [Abbr `t`] >>
  `w2n f < 2 ** t` by
    simp [Abbr `t`, GSYM dimword_def, w2n_lt] >>
  qabbrev_tac `n = if e = 0w then w2n f else 2 ** t + w2n f` >>
  `(w2w f : 'm word) || (if e = 0w then 0w else 1w << t) = n2w n` by
    (Cases_on `e = 0w` >> asm_simp_tac bool_ss [Abbr `n`, WORD_OR_CLAUSES]
     >- simp_tac bool_ss [w2w_def] >>
     `((w2w f : 'm word) && 1w << t) = 0w` by
       (srw_tac [wordsLib.WORD_BIT_EQ_ss] [Abbr `t`] >>
        Cases_on `i < dimindex (:'t)` >> asm_simp_tac arith_ss []) >>
     `((w2w f : 'm word) || 1w << t) = w2w f + 1w << t` by
       asm_simp_tac bool_ss [WORD_ADD_OR] >>
     asm_simp_tac bool_ss [w2w_def, WORD_MUL_LSL, MULT_CLAUSES, word_mul_n2w,
       word_add_n2w, Once ADD_COMM]) >>
  `0 < n /\ n < 2 ** (t + 1)` by
    (`2 ** (t + 1) = 2 * 2 ** t` by simp [EXP_ADD] >>
     `0 < 2 ** t` by simp [] >>
     Cases_on `e = 0w` >> asm_simp_tac bool_ss [Abbr `n`]
     >- (`w2n f <> 0` by (simp [] >> metis_tac []) >> decide_tac) >>
     decide_tac) >>
  `n < dimword (:'m)` by asm_simp_tac bool_ss [dimword_def] >>
  qabbrev_tac `L = LOG2 n` >>
  `2 ** L <= n /\ n < 2 ** (L + 1)` by
    (mp_tac (Q.SPEC `n` logrootTheory.LOG_MOD) >>
     mp_tac (Q.SPECL [`2`, `n`] logrootTheory.LOG) >>
     simp [Abbr `L`, bitTheory.LOG2_def, ADD1]) >>
  `L <= t` by
    (`2 ** L < 2 ** (t + 1)` by decide_tac >> fs [EXP_BASE_LT_MONO]) >>
  `e <> 0w ==> L = t` by
    (strip_tac >> `2 ** t <= n` by simp [Abbr `n`] >>
     `2 ** t < 2 ** (L + 1)` by decide_tac >> fs [EXP_BASE_LT_MONO]) >>
  `0 < words$INT_MIN (:'c) /\ dimword (:'c) = 2 * words$INT_MIN (:'c) /\
   words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1` by
    rewrite_tac [ZERO_LT_INT_MIN, dimword_IS_TWICE_INT_MIN,
      wordsTheory.INT_MAX_def] >>
  `0 < B /\ 2 * B + 2 = dimword (:'w)` by
    (`dimword (:'w) = 2 * words$INT_MIN (:'w) /\
      B = words$INT_MIN (:'w) - 1` by
       simp [Abbr `B`, dimword_IS_TWICE_INT_MIN, wordsTheory.INT_MAX_def] >>
     `2 <= words$INT_MIN (:'w)` by
       (`2 ** 1 <= 2 ** (dimindex (:'w) - 1)` by
          simp [EXP_BASE_LE_MONO] >> fs [INT_MIN_def]) >>
     decide_tac) >>
  `(smtfp_word_leading_zeros (n2w n : 'm word) : 'c word) = n2w (t - L)` by
    (`(n2w n : 'm word) <> 0w` by (simp [] >> decide_tac) >>
     asm_simp_tac bool_ss [smtfp_word_leading_zeros_value, w2n_n2w,
       LESS_MOD, Abbr `L`] >>
     AP_TERM_TAC >> decide_tac) >>
  `t - L < dimword (:'c)` by decide_tac >>
  `smtfp_word_lsl_bv (n2w n : 'm word) (n2w (t - L) : 'c word) =
   n2w (n * 2 ** (t - L))` by
    asm_simp_tac bool_ss [smtfp_word_lsl_bv_exact, w2n_n2w, LESS_MOD,
      WORD_MUL_LSL, word_mul_n2w, Once MULT_COMM] >>
  `2 ** t <= n * 2 ** (t - L) /\ n * 2 ** (t - L) < 2 ** (t + 1)` by
    (`2 ** t = 2 ** L * 2 ** (t - L) /\
      2 ** (t + 1) = 2 ** (L + 1) * 2 ** (t - L)` by
       (rewrite_tac [GSYM EXP_ADD] >> conj_tac >> AP_TERM_TAC >>
        decide_tac) >>
     asm_rewrite_tac [LE_MULT_RCANCEL, LT_MULT_RCANCEL, ZERO_LT_EXP] >>
     simp []) >>
  `n * 2 ** (t - L) < dimword (:'m)` by
    asm_simp_tac bool_ss [dimword_def] >>
  qabbrev_tac `A = if e = 0w then 1 else w2n e` >>
  `0 < A /\ A <= 2 * B` by
    (`w2n e <> dimword (:'w) - 1` by
       (strip_tac >> qpat_x_assum `e <> UINT_MAXw` mp_tac >>
        rewrite_tac [word_T_def, UINT_MAX_def] >>
        pop_assum (SUBST1_TAC o SYM) >> rewrite_tac [n2w_w2n]) >>
     `w2n e < dimword (:'w)` by MATCH_ACCEPT_TAC w2n_lt >>
     Cases_on `e = 0w` >> asm_simp_tac bool_ss [Abbr `A`] >- decide_tac >>
     `w2n e <> 0` by simp [] >> decide_tac) >>
  qabbrev_tac `b = B + (t - L)` >>
  `(if e = 0w then 1w else w2w e : 'c word) = n2w A` by
    (simp [Abbr `A`] >> rw [w2w_def]) >>
  `exp = n2w A - n2w B - n2w (t - L) /\ sig = n2w (n * 2 ** (t - L))` by
    (qpat_x_assum `smtfp_word_unpack e f = _` mp_tac >>
     simp_tac bool_ss [smtfp_word_unpack_def, LET_THM] >> BETA_TAC >>
     `dimindex (:'t) = t /\ words$INT_MAX (:'w) = B` by
       simp [Abbr `t`, Abbr `B`] >>
     asm_rewrite_tac [pairTheory.PAIR_EQ] >> strip_tac >>
     qpat_x_assum `_ = exp` (SUBST1_TAC o SYM) >>
     qpat_x_assum `_ = sig` (SUBST1_TAC o SYM) >> asm_rewrite_tac []) >>
  `w2n sig = n * 2 ** (t - L)` by
    asm_simp_tac bool_ss [w2n_n2w, LESS_MOD] >>
  `exp = i2w (&A - &b)` by
    (`exp = n2w A - n2w b` by
       (qpat_x_assum `Abbrev (b = _)`
          (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        rewrite_tac [GSYM word_add_n2w, WORD_SUB_PLUS] >>
        first_assum ACCEPT_TAC) >>
     Cases_on `b <= A`
     >- (`(&A - &b : int) = &(A - b)` by simp [INT_SUB] >>
         `n2w (A - b) = (n2w A - n2w b : 'c word)` by
           asm_simp_tac bool_ss [n2w_sub] >>
         asm_rewrite_tac [i2w_pos]) >>
     `(&A - &b : int) = -&(b - A)` by
       (`(&(b - A) : int) = &b - &A` by
          (irule (GSYM INT_SUB) >> decide_tac) >>
        pop_assum SUBST1_TAC >> intLib.ARITH_TAC) >>
     `n2w (b - A) = (n2w b - n2w A : 'c word)` by
       (`A <= b` by decide_tac >> asm_simp_tac bool_ss [n2w_sub]) >>
     `(&A - &b : int) < 0` by
       (pop_assum kall_tac >>
        `(&A : int) < &b` by (simp [] >> decide_tac) >>
        pop_assum mp_tac >> intLib.ARITH_TAC) >>
     `Num (-(&A - &b)) = b - A` by
       (qpat_x_assum `_ - _ = -&_` SUBST1_TAC >>
        simp [INT_NEG_NEG, NUM_OF_INT]) >>
     asm_simp_tac bool_ss [integer_wordTheory.i2w_def, WORD_NEG_SUB]) >>
  `w2i exp = &A - &b` by
    (asm_rewrite_tac [] >> irule integer_wordTheory.w2i_i2w >>
     `A <= 2 * B /\ B <= b /\ b <= B + t` by simp [Abbr `b`] >>
     rewrite_tac [integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def] >>
     `B + t <= words$INT_MIN (:'c) - 1 /\ 0 < words$INT_MIN (:'c)` by
       decide_tac >>
     rpt (qpat_x_assum `_ <= _` mp_tac) >>
     qpat_x_assum `0 < words$INT_MIN (:'c)` mp_tac >>
     intLib.ARITH_TAC) >>
  conj_tac >- asm_rewrite_tac [] >>
  qexistsl_tac [`A`, `b`] >>
  `A <= 2 * B /\ B <= b /\ b <= B + t /\ 0 < A` by simp [Abbr `b`] >>
  asm_rewrite_tac [] >>
  `float_to_real <|Sign := s; Exponent := e; Significand := f|> =
   (if s = 0w then 1 else -1) * (&n * 2 pow A / 2 pow (B + t))` by
    (`fsign <|Sign := s; Exponent := e; Significand := f|> =
      if s = 0w then 1 else -1` by
       (wordsLib.Cases_on_word_value `s` >> EVAL_TAC) >>
     rewrite_tac [float_to_real_def] >>
     asm_simp_tac (srw_ss()) [] >>
     `words$INT_MAX (:'w) = B /\ dimindex (:'t) = t` by
       simp [Abbr `t`, Abbr `B`] >>
     asm_rewrite_tac [realTheory.REAL_POW_ADD] >>
     `(2 : real) pow B <> 0 /\ (2 : real) pow t <> 0` by simp [] >>
     Cases_on `e = 0w` >>
     asm_simp_tac bool_ss [smtfp_real_unpack_denormal,
       smtfp_real_unpack_normal]
     >- (`A = 1 /\ n = w2n f` by simp [Abbr `A`, Abbr `n`] >>
         asm_rewrite_tac [realTheory.POW_1]) >>
     `A = w2n e /\ (&n : real) = 2 pow t + &w2n f` by
       simp [Abbr `A`, Abbr `n`, realTheory.REAL_OF_NUM_POW,
         realTheory.REAL_OF_NUM_ADD] >>
     asm_rewrite_tac []) >>
  `(&(n * 2 ** (t - L)) : real) * 2 pow A / 2 pow (b + t) =
   &n * 2 pow A / 2 pow (B + t)` by
    (`b + t = (B + t) + (t - L)` by simp [Abbr `b`] >>
     pop_assum SUBST1_TAC >>
     rewrite_tac [GSYM realTheory.REAL_OF_NUM_MUL,
       GSYM realTheory.REAL_OF_NUM_POW, realTheory.REAL_POW_ADD] >>
     `(2 : real) pow B * 2 pow t <> 0 /\ (2 : real) pow (t - L) <> 0` by
       simp [] >>
     asm_simp_tac bool_ss [smtfp_real_cancel_scale]) >>
  asm_rewrite_tac []
QED
