(* Copyright (c) 2026 The HOL4 contributors. *)

(* Floating-point multiplication as a word circuit with the shape of the one
   of Z3's [fpa2bv_converter]: the special cases, the unpacked operands, one
   product of the significands and the rounder of [smtfloatWordRound].  The
   unpacking of an operand and the cutting of a significand to the width of
   the rounder serve every operation. *)
Theory smtfloatWordMul
Ancestors
  integer integer_word real binary_ieee smtfloat smtfloatReplay
  smtfloatReplayWord smtfloatReplayEncodeWord smtfloatRound
  smtfloatWordRound words bit arithmetic
Libs
  wordsLib intLib realLib

val _ = intLib.deprecate_int ();

(* [significand] with its leading bit moved to the top, and [exponent] lowered
   accordingly; [lz] is the number of leading zeros of [significand]. *)
Definition smtfp_word_normalise_def:
  smtfp_word_normalise (significand : 'm word) (exponent : 'c word)
      (lz : 'c word) =
    (smtfp_word_lsl_bv significand lz, exponent - lz)
End

(* A significand without a hidden bit, normalised. *)
Definition smtfp_word_unpack_significand_def:
  smtfp_word_unpack_significand (exponent : 'c word) (significand : 'm word) =
    smtfp_word_normalise significand exponent
      (smtfp_word_leading_zeros significand)
End

(* The significand, with [t + 1] bits and the top bit set unless the operand is
   zero, and the unbiased signed exponent of a finite operand.  As in Z3's
   circuit, the significand of an exponent of all zeros or all ones is shifted
   up by its leading zeros and takes the least exponent, so that the operands
   of an operation are those of Z3's circuit for every input, and the unbiased
   exponent is computed at the width of the format. *)
Definition smtfp_word_unpack_def:
  smtfp_word_unpack (e : 'w word) (f : 't word) : 'm word # 'c word =
    if e = 0w \/ e = UINT_MAXw then
      smtfp_word_unpack_significand
        (sw2sw (1w - n2w (INT_MAX (:'w)) : 'w word)) (w2w f : 'm word)
    else
      ((w2w f : 'm word) || 1w << dimindex (:'t),
       sw2sw (e - n2w (INT_MAX (:'w)) : 'w word))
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

Theorem smtfp_word_sub_i2w[local]:
  (n2w A - n2w B : 'a word) = i2w (&A - &B)
Proof
  `(i2w (-&B) : 'a word) = -n2w B` by
    (Cases_on `B = 0` >> simp [integer_wordTheory.i2w_def]) >>
  asm_rewrite_tac [integerTheory.int_sub, GSYM integer_wordTheory.word_i2w_add,
    integer_wordTheory.i2w_pos, word_sub_def]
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
  `(sw2sw (n2w A - n2w B : 'w word) : 'c word) = n2w A - n2w B` by
    (`(&A : int) <= 2 * &B` by
       (simp_tac std_ss [INT_MUL, INT_LE] >> first_assum ACCEPT_TAC) >>
     `(&A - &B : int) <= &B /\ -&B <= (&A - &B : int)` by
       (pop_assum mp_tac >> intLib.ARITH_TAC) >>
     `integer_word$INT_MAX (:'w) = &B /\
      integer_word$INT_MIN (:'w) = -&B - 1` by
       (rewrite_tac [integer_wordTheory.INT_MAX_def,
          integer_wordTheory.INT_MIN_def] >>
        `words$INT_MIN (:'w) = B + 1` by
          (`0 < words$INT_MIN (:'w)` by rewrite_tac [ZERO_LT_INT_MIN] >>
           `B = words$INT_MIN (:'w) - 1` by
             simp [Abbr `B`, wordsTheory.INT_MAX_def] >> decide_tac) >>
        asm_rewrite_tac [GSYM INT_ADD] >> intLib.ARITH_TAC) >>
     `w2i (i2w (&A - &B) : 'w word) = &A - &B` by
       (irule integer_wordTheory.w2i_i2w >> asm_rewrite_tac [] >>
        qpat_x_assum `_ <= &B` mp_tac >>
        qpat_x_assum `-&B <= _` mp_tac >> intLib.ARITH_TAC) >>
     `(sw2sw (i2w (&A - &B) : 'w word) : 'c word) = i2w (&A - &B)` by
       (irule integer_wordTheory.sw2sw_i2w >> asm_rewrite_tac [] >>
        `dimindex (:'w) <= dimindex (:'c)` by
          (CCONTR_TAC >>
           `words$INT_MIN (:'c) < words$INT_MIN (:'w)` by
             (`dimindex (:'c) - 1 < dimindex (:'w) - 1` by
                (`0 < dimindex (:'c)` by rewrite_tac [DIMINDEX_GT_0] >>
                 decide_tac) >>
              asm_simp_tac bool_ss [INT_MIN_def, EXP_BASE_LT_MONO,
                DECIDE ``1 < 2n``]) >>
           `0 < words$INT_MIN (:'c)` by rewrite_tac [ZERO_LT_INT_MIN] >>
           `words$INT_MAX (:'w) = words$INT_MIN (:'w) - 1 /\
            words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1` by
             rewrite_tac [wordsTheory.INT_MAX_def] >>
           qpat_x_assum `B + t <= _` mp_tac >>
           qpat_x_assum `Abbrev (B = _)`
             (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
           qpat_x_assum `0 < t` mp_tac >>
           asm_rewrite_tac [] >> decide_tac) >>
        asm_rewrite_tac [] >>
        qpat_x_assum `_ <= &B` mp_tac >>
        qpat_x_assum `-&B <= _` mp_tac >> intLib.ARITH_TAC) >>
     asm_rewrite_tac [smtfp_word_sub_i2w]) >>
  `exp = n2w A - n2w B - n2w (t - L) /\ sig = n2w (n * 2 ** (t - L))` by
    (qpat_x_assum `smtfp_word_unpack e f = _` mp_tac >>
     `dimindex (:'t) = t /\ words$INT_MAX (:'w) = B` by
       simp [Abbr `t`, Abbr `B`] >>
     Cases_on `e = 0w`
     >- (`(1w : 'w word) = n2w A` by simp [Abbr `A`] >>
         `(w2w f : 'm word) = n2w n` by simp [Abbr `n`, w2w_def] >>
         asm_simp_tac bool_ss [smtfp_word_unpack_def,
           smtfp_word_unpack_significand_def, smtfp_word_normalise_def,
           pairTheory.PAIR_EQ] >>
         strip_tac >> asm_rewrite_tac [] >> metis_tac []) >>
     `(e : 'w word) = n2w A` by simp [Abbr `A`, n2w_w2n] >>
     `t - L = 0` by
       (`L = t` by metis_tac [] >> decide_tac) >>
     `(w2w f : 'm word) || 1w << t = n2w n` by metis_tac [] >>
     asm_rewrite_tac [smtfp_word_unpack_def, pairTheory.PAIR_EQ,
       MULT_CLAUSES, EXP, WORD_SUB_RZERO] >>
     strip_tac >> metis_tac []) >>
  `w2n sig = n * 2 ** (t - L)` by
    asm_simp_tac bool_ss [w2n_n2w, LESS_MOD] >>
  `exp = i2w (&A - &b)` by
    (`exp = n2w A - n2w b` by
       (qpat_x_assum `Abbrev (b = _)`
          (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
        rewrite_tac [GSYM word_add_n2w, WORD_SUB_PLUS] >>
        first_assum ACCEPT_TAC) >>
     asm_rewrite_tac [smtfp_word_sub_i2w]) >>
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

(* A significand at the width of [:'s]: the top bit stays the top bit; a
   narrower one is padded with zeros, and the bits of a wider one that do not
   fit are gathered in the lowest bit. *)
Definition smtfp_word_fit_def:
  smtfp_word_fit (w : 'a word) : 's word =
    if dimindex (:'a) <= dimindex (:'s) then
      (w2w w : 's word) << (dimindex (:'s) - dimindex (:'a))
    else
      w2w (w >>> (dimindex (:'a) - dimindex (:'s))) ||
      (if (dimindex (:'a) - dimindex (:'s) - 1 -- 0) w = 0w then 0w else 1w)
End

Theorem smtfp_real_cancel_factor[local]:
  (y:real) <> 0 ==> x * (y * z) / y = x * z
Proof
  ACCEPT_TAC (RealField.REAL_FIELD
    ``(y:real) <> 0 ==> x * (y * z) / y = x * z``)
QED

Theorem smtfp_real_cancel_lead[local]:
  (y:real) <> 0 /\ z <> 0 ==> x * y / (y * z) = x / z
Proof
  ACCEPT_TAC (RealField.REAL_FIELD
    ``(y:real) <> 0 /\ z <> 0 ==> x * y / (y * z) = x / z``)
QED

(* A fitted significand is the value itself or its round-to-odd at the width of
   the rounder, if the bits that fit are enough for the precision. *)
Theorem smtfp_word_fit_round_to_odd:
  (dimindex (:'s) < dimindex (:'a) ==>
   2 ** (t + 2 + (dimindex (:'a) - dimindex (:'s))) <= w2n (w : 'a word)) ==>
  smtfp_round_to_odd t (w2n (smtfp_word_fit w : 's word))
    (&(w2n w) * 2 pow dimindex (:'s) / 2 pow dimindex (:'a))
Proof
  strip_tac >> rewrite_tac [smtfp_word_fit_def] >>
  `w2n w < 2 ** dimindex (:'a)` by simp [GSYM dimword_def, w2n_lt] >>
  Cases_on `dimindex (:'a) <= dimindex (:'s)` >> asm_rewrite_tac []
  >- (qabbrev_tac `k = dimindex (:'s) - dimindex (:'a)` >>
      `dimindex (:'s) = dimindex (:'a) + k` by simp [Abbr `k`] >>
      `w2n w * 2 ** k < 2 ** dimindex (:'s)` by
        (asm_simp_tac bool_ss [EXP_ADD, LT_MULT_RCANCEL, ZERO_LT_EXP] >>
         disj1_tac >> decide_tac) >>
      `w2n ((w2w w : 's word) << k) = w2n w * 2 ** k` by
        (`(w2n w * 2 ** k) MOD dimword (:'s) = w2n w * 2 ** k` by
           (MATCH_MP_TAC LESS_MOD >> rewrite_tac [dimword_def] >>
            first_assum ACCEPT_TAC) >>
         asm_simp_tac bool_ss [w2w_def, WORD_MUL_LSL, word_mul_n2w, w2n_n2w,
           Once MULT_COMM]) >>
      asm_rewrite_tac [smtfp_round_to_odd_def] >> disj1_tac >>
      rewrite_tac [realTheory.REAL_POW_ADD, GSYM realTheory.REAL_OF_NUM_MUL,
        GSYM realTheory.REAL_OF_NUM_POW] >>
      `(2 : real) pow dimindex (:'a) <> 0` by simp [] >>
      asm_simp_tac bool_ss [smtfp_real_cancel_factor]) >>
  qabbrev_tac `k = dimindex (:'a) - dimindex (:'s)` >>
  `0 < k /\ k < dimindex (:'a) /\ dimindex (:'a) = dimindex (:'s) + k` by
    (`0 < dimindex (:'s)` by simp [] >> simp [Abbr `k`]) >>
  `smtfp_jam (w2n w) k < 2 ** dimindex (:'s)` by
    (`w2n w DIV 2 ** k < 2 ** dimindex (:'s)` by
       (simp [DIV_LT_X, GSYM EXP_ADD] >> metis_tac [ADD_COMM]) >>
     `EVEN (2 ** dimindex (:'s))` by simp [EVEN_EXP] >>
     simp_tac bool_ss [smtfp_jam_def, LET_THM] >> BETA_TAC >>
     COND_CASES_TAC >- (
       `w2n w DIV 2 ** k + 1 <> 2 ** dimindex (:'s)` by
         (strip_tac >>
          `EVEN (w2n w DIV 2 ** k + 1)` by asm_rewrite_tac [] >>
          fs [GSYM ADD1, EVEN]) >>
       decide_tac) >>
     decide_tac) >>
  `(w2w (w >>> k) || (if (k - 1 -- 0) w = 0w then 0w else 1w) : 's word) =
   w2w (w >>> k || (if (k - 1 -- 0) w = 0w then 0w else 1w) : 'a word)` by
    (rewrite_tac [GSYM (CONJUNCT1 (CONJUNCT2 WORD_w2w_OVER_BITWISE))] >>
     `(w2w (1w : 'a word) : 's word) = 1w` by simp [w2w_n2w, BITS_ZERO3] >>
     COND_CASES_TAC >> asm_rewrite_tac [w2w_0]) >>
  pop_assum SUBST1_TAC >>
  `w2n (w2w (w >>> k || (if (k - 1 -- 0) w = 0w then 0w else 1w) : 'a word)
        : 's word) = smtfp_jam (w2n w) k` by
    (rewrite_tac [w2w_def, w2n_n2w] >>
     `w2n (w >>> k || (if (k - 1 -- 0) w = 0w then 0w else 1w)) =
      smtfp_jam (w2n w) k` by
       (irule smtfp_word_sticky_shift >> asm_rewrite_tac []) >>
     asm_simp_tac bool_ss [dimword_def, LESS_MOD]) >>
  asm_rewrite_tac [] >> irule smtfp_round_to_odd_jam >> reverse conj_tac
  >- (disj2_tac >> first_x_assum irule >> decide_tac) >>
  rewrite_tac [realTheory.REAL_POW_ADD] >>
  `(2 : real) pow dimindex (:'s) <> 0 /\ (2 : real) pow k <> 0` by simp [] >>
  asm_simp_tac bool_ss [smtfp_real_cancel_lead]
QED

(* The product of the two significands. *)
Definition smtfp_word_multiply_def:
  smtfp_word_multiply (a : 'a word) b = a * b
End

(* The sum of the copies of [a] shifted to the set bits of [b], for the [n]
   lowest bits of [b].  Bit-blasting has no circuit for a product of two
   unknown words, so it takes the product in this form. *)
Definition smtfp_word_shift_add_def:
  (smtfp_word_shift_add 0 (a : 'a word) (b : 'a word) = 0w) /\
  (smtfp_word_shift_add (SUC n) a b =
    smtfp_word_shift_add n a b + if word_bit n b then a << n else 0w)
End

Theorem smtfp_mod_double[local]:
  !x p. 0 < p ==> x MOD (p * 2) = x MOD p + p * ((x DIV p) MOD 2)
Proof
  rpt strip_tac >>
  `(x DIV p) MOD 2 = x MOD (p * 2) DIV p` by
    (irule DIV_MOD_MOD_DIV >> simp []) >>
  `x MOD p = x MOD (p * 2) MOD p` by
    (mp_tac (Q.SPECL [`2`, `p`] MOD_MULT_MOD) >> simp []) >>
  asm_rewrite_tac [] >>
  mp_tac (Q.SPEC `p` DIVISION) >> asm_rewrite_tac [] >>
  disch_then (mp_tac o Q.SPEC `x MOD (p * 2)`) >>
  disch_then (fn th =>
    CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CONJUNCT1 th]))) >>
  simp []
QED

Theorem smtfp_word_shift_add_prefix[local]:
  !n. n <= dimindex (:'a) ==>
      smtfp_word_shift_add n (a : 'a word) b = a * n2w (w2n b MOD 2 ** n)
Proof
  Induct >- simp [smtfp_word_shift_add_def] >>
  strip_tac >>
  `n < dimindex (:'a) /\ n <= dimindex (:'a)` by decide_tac >>
  `word_bit n b <=> (w2n b DIV 2 ** n) MOD 2 = 1` by
    (`n <= dimindex (:'a) - 1` by decide_tac >>
     Cases_on `b` >>
     full_simp_tac (srw_ss()) [word_bit_n2w, bitTheory.BIT_def,
       bitTheory.BITS_THM, w2n_n2w, LESS_MOD]) >>
  `w2n b MOD 2 ** SUC n =
   w2n b MOD 2 ** n + 2 ** n * ((w2n b DIV 2 ** n) MOD 2)` by
    (mp_tac (Q.SPECL [`w2n (b : 'a word)`, `2 ** n`] smtfp_mod_double) >>
     simp [EXP]) >>
  Cases_on `word_bit n b` >>
  `(w2n b DIV 2 ** n) MOD 2 < 2` by simp [] >>
  `(w2n b DIV 2 ** n) MOD 2 = if word_bit n b then 1 else 0` by
    (full_simp_tac bool_ss [] >> decide_tac) >>
  `n <= dimindex (:'a)` by decide_tac >>
  `smtfp_word_shift_add n a b = a * n2w (w2n b MOD 2 ** n)` by fs [] >>
  rewrite_tac [smtfp_word_shift_add_def] >>
  qpat_x_assum `w2n b MOD 2 ** SUC n = _` SUBST1_TAC >>
  asm_rewrite_tac [] >>
  asm_simp_tac (srw_ss()) [GSYM word_add_n2w, WORD_LEFT_ADD_DISTRIB,
    WORD_MUL_LSL, AC WORD_MULT_ASSOC WORD_MULT_COMM]
QED

Theorem smtfp_word_multiply_shift_add:
  smtfp_word_multiply (a : 'a word) b =
  smtfp_word_shift_add (dimindex (:'a)) a b
Proof
  `w2n b MOD 2 ** dimindex (:'a) = w2n b` by
    simp [GSYM dimword_def, w2n_lt] >>
  simp [smtfp_word_multiply_def, smtfp_word_shift_add_prefix]
QED

(* The sign, exponent and fraction fields of the product.  [widths] gives the
   widths of the unpacked significand ([t + 1] bits), of the product, of the
   significand of the rounder ([t + 5] bits), of its double and of the
   exponent word. *)
Definition smtfp_word_mul_fields_def:
  smtfp_word_mul_fields mode (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('m # 'p # 's # 'd # 'c) itself) :
      word1 # 'w word # 't word =
    let sign = sx ?? sy in
    let xzero = (ex = 0w /\ fx = 0w) in
    let yzero = (ey = 0w /\ fy = 0w) in
      if smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy then
        (0w, UINT_MAXw, 1w)
      else if ex = UINT_MAXw then
        if yzero then (0w, UINT_MAXw, 1w) else (sign, UINT_MAXw, 0w)
      else if ey = UINT_MAXw then
        if xzero then (0w, UINT_MAXw, 1w) else (sign, UINT_MAXw, 0w)
      else if xzero \/ yzero then (sign, 0w, 0w)
      else
        let (sigx, expx) =
          smtfp_word_unpack ex fx : 'm word # 'c word in
        let (sigy, expy) =
          smtfp_word_unpack ey fy : 'm word # 'c word in
        let product =
          smtfp_word_multiply (w2w sigx : 'p word) (w2w sigy) in
        let (exponent, fraction) =
          smtfp_word_round_fields mode sign
            (smtfp_word_fit product : 's word) (expx + expy)
            (ARB : 'd word) in
          (sign, exponent, fraction)
End

Definition smtfp_word_mul_def:
  smtfp_word_mul mode (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('m # 'p # 's # 'd # 'c) itself) : ('t,'w) smtfp =
    let (sign, exponent, fraction) =
      smtfp_word_mul_fields mode sx ex fx sy ey fy widths in
      smtfp_bits sign exponent fraction
End

(* Cancellations in the values of the operands and of their product *)
Theorem smtfp_real_cancel_common[local]:
  (y:real) <> 0 /\ k <> 0 ==> x * (z * k) / (y * k) = x * z / y
Proof
  ACCEPT_TAC (RealField.REAL_FIELD
    ``(y:real) <> 0 /\ k <> 0 ==> x * (z * k) / (y * k) = x * z / y``)
QED

Theorem smtfp_real_mul_fractions[local]:
  (b:real) <> 0 /\ c <> 0 /\ t <> 0 ==>
  m * x / (b * t) * (n * y / (c * t)) = m * n * (x * y) / (b * c * (t * t))
Proof
  ACCEPT_TAC (RealField.REAL_FIELD
    ``(b:real) <> 0 /\ c <> 0 /\ t <> 0 ==>
      m * x / (b * t) * (n * y / (c * t)) =
      m * n * (x * y) / (b * c * (t * t))``)
QED

Theorem smtfp_real_scale_back[local]:
  (p:real) <> 0 /\ q <> 0 /\ r <> 0 ==>
  m * p / (q * r) * (q * s) / p = m * s / r
Proof
  ACCEPT_TAC (RealField.REAL_FIELD
    ``(p:real) <> 0 /\ q <> 0 /\ r <> 0 ==>
      m * p / (q * r) * (q * s) / p = m * s / r``)
QED

(* The product of two unpacked significands is exact, so that the fitted
   significand is its round-to-odd; [w + 2] bits of exponent hold the exponent
   of the product for the formats in use. *)
Theorem smtfp_word_mul_exact:
  2 <= dimindex (:'w) /\ dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\ dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * (INT_MAX (:'w) + dimindex (:'t)) <= 2 ** (dimindex (:'c) - 1) /\
  dimindex (:'w) + 2 <= dimindex (:'c) ==>
  smtfp_word_mul mode sx (ex : 'w word) (fx : 't word) sy ey fy
    (:'m # 'p # 's # 'd # 'c) =
  smtfp_mul mode (smtfp_bits sx ex fx) (smtfp_bits sy ey fy)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `B = words$INT_MAX (:'w)` >>
  `0 < t` by simp [Abbr `t`] >>
  `0 < B` by
    (`dimword (:'w) = 2 * words$INT_MIN (:'w) /\
      B = words$INT_MIN (:'w) - 1` by
       simp [Abbr `B`, dimword_IS_TWICE_INT_MIN, wordsTheory.INT_MAX_def] >>
     `2 <= words$INT_MIN (:'w)` by
       (`2 ** 1 <= 2 ** (dimindex (:'w) - 1)` by
          simp [EXP_BASE_LE_MONO] >> fs [INT_MIN_def]) >>
     decide_tac) >>
  `smtfp_mul mode (smtfp_bits sx ex fx) (smtfp_bits sy ey fy) =
   SND (smtfp_mul_circuit mode (smtfp_bits sx ex fx) (smtfp_bits sy ey fy))`
    by (irule smtfp_mul_circuit_correspondence >> first_assum ACCEPT_TAC) >>
  `(sx ?? sy) = if sx = sy then 0w else 1w` by
    (map_every wordsLib.Cases_on_word_value [`sx`, `sy`] >> EVAL_TAC) >>
  rewrite_tac [smtfp_word_mul_def, smtfp_word_mul_fields_def] >>
  simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  Cases_on `smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy`
  >- (asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF] >> BETA_TAC >>
      `smtfp_bits 0w (UINT_MAXw : 'w word) (1w : 't word) = smtfp_nan` by
        (irule smtfp_bits_nan >> simp []) >>
      asm_rewrite_tac [] >>
      asm_simp_tac (srw_ss()) [smtfp_mul_circuit_def, smtfp_rep_bits,
        canon_def, float_canon_qnan_def, LET_THM] >>
      fs [smtfp_nan_pattern_def]) >>
  `smtfp_rep (smtfp_bits sx ex fx) =
     <|Sign := sx; Exponent := ex; Significand := fx|> /\
   smtfp_rep (smtfp_bits sy ey fy) =
     <|Sign := sy; Exponent := ey; Significand := fy|>` by
    fs [smtfp_rep_bits, canon_def] >>
  Cases_on `ex = UINT_MAXw \/ ey = UINT_MAXw`
  >- (`(ex = UINT_MAXw ==> fx = 0w) /\ (ey = UINT_MAXw ==> fy = 0w)` by
        fs [smtfp_nan_pattern_def] >>
      `smtfp_bits 0w (UINT_MAXw : 'w word) (1w : 't word) = smtfp_nan` by
        (irule smtfp_bits_nan >> simp []) >>
      qpat_x_assum `smtfp_mul mode _ _ = _` SUBST1_TAC >>
      asm_simp_tac (srw_ss()) [smtfp_mul_circuit_def, LET_THM,
        smtfp_circuit_infinity_def] >>
      Cases_on `ex = UINT_MAXw` >> Cases_on `ey = UINT_MAXw` >> fs [] >>
      rw [] >> fs []) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
  `smtfp_mul mode (smtfp_bits sx ex fx) (smtfp_bits sy ey fy) =
   SmtFp (canon (smt_float_round mode (sx <> sy)
     (float_to_real <|Sign := sx; Exponent := ex; Significand := fx|> *
      float_to_real <|Sign := sy; Exponent := ey; Significand := fy|>)))` by
    (rewrite_tac [smtfp_mul_def] >> asm_rewrite_tac [] >>
     AP_TERM_TAC >> AP_TERM_TAC >>
     mp_tac (INST
       [``x:('t,'w) float`` |->
          ``<|Sign := sx; Exponent := ex; Significand := fx|>
            : ('t,'w) float``,
        ``y:('t,'w) float`` |->
          ``<|Sign := sy; Exponent := ey; Significand := fy|>
            : ('t,'w) float``]
       smt_float_mul_finite_round) >>
     asm_simp_tac (srw_ss()) [] >>
     disch_then irule >> asm_rewrite_tac [WORD_NEG_1]) >>
  qpat_x_assum `smtfp_mul mode _ _ = SND _` kall_tac >>
  asm_rewrite_tac [] >>
  Cases_on `ex = 0w /\ fx = 0w \/ ey = 0w /\ fy = 0w`
  >- (asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF] >> BETA_TAC >>
      `float_to_real <|Sign := sx; Exponent := ex; Significand := fx|> *
       float_to_real <|Sign := sy; Exponent := ey; Significand := fy|> = 0` by
        (pop_assum strip_assume_tac >> asm_rewrite_tac [] >>
         simp [float_to_real_def]) >>
      asm_rewrite_tac [smt_float_round_zero] >>
      simp_tac bool_ss [pairTheory.UNCURRY_DEF] >> BETA_TAC >>
      rewrite_tac [smtfp_bits_def] >> AP_TERM_TAC >> AP_TERM_TAC >>
      Cases_on `sx = sy` >> asm_rewrite_tac [] >>
      simp [float_plus_zero_def, float_minus_zero_def, float_negate_def,
        float_component_equality]) >>
  pop_assum (MAP_EVERY assume_tac o CONJUNCTS o
             REWRITE_RULE [Once (CONJUNCT2 (SPEC_ALL DE_MORGAN_THM))]) >>
  `?sigx expa. smtfp_word_unpack ex fx = (sigx : 'm word, expa : 'c word)` by
    metis_tac [pairTheory.PAIR] >>
  `?sigy expb. smtfp_word_unpack ey fy = (sigy : 'm word, expb : 'c word)` by
    metis_tac [pairTheory.PAIR] >>
  `0 < words$INT_MIN (:'c) /\ dimword (:'c) = 2 * words$INT_MIN (:'c) /\
   words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1 /\
   words$INT_MIN (:'c) = 2 ** (dimindex (:'c) - 1)` by
    rewrite_tac [ZERO_LT_INT_MIN, dimword_IS_TWICE_INT_MIN,
      wordsTheory.INT_MAX_def, INT_MIN_def] >>
  `2 * (B + t) <= words$INT_MIN (:'c)` by asm_rewrite_tac [] >>
  `B + t <= words$INT_MAX (:'c)` by decide_tac >>
  mp_tac (Q.INST [`e` |-> `ex`, `f` |-> `fx`, `sig` |-> `sigx`,
     `exp` |-> `expa`, `s` |-> `sx`] (SPEC_ALL smtfp_word_unpack_exact)) >>
  impl_tac
  >- (fs [Abbr `t`, Abbr `B`]) >>
  strip_tac >>
  rename [`w2i _ = &ax - &bx`] >>
  mp_tac (Q.INST [`e` |-> `ey`, `f` |-> `fy`, `sig` |-> `sigy`,
     `exp` |-> `expb`, `s` |-> `sy`] (SPEC_ALL smtfp_word_unpack_exact)) >>
  impl_tac
  >- (fs [Abbr `t`, Abbr `B`]) >>
  strip_tac >>
  rename [`w2i _ = &ay - &cy`] >>
  `2 ** t <= w2n sigx /\ 2 ** t <= w2n sigy` by
    (qunabbrev_tac `t` >> conj_tac >> first_assum ACCEPT_TAC) >>
  `ax <= 2 * B /\ B <= bx /\ bx <= B + t /\
   ay <= 2 * B /\ B <= cy /\ cy <= B + t` by
    (qunabbrev_tac `B` >> qunabbrev_tac `t` >> rpt conj_tac >>
     first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF] >> BETA_TAC >>
  qabbrev_tac `nx = w2n sigx` >>
  qabbrev_tac `ny = w2n sigy` >>
  `nx < 2 ** (t + 1) /\ ny < 2 ** (t + 1)` by
    (`dimword (:'m) = 2 ** (t + 1)` by asm_simp_tac bool_ss [dimword_def] >>
     metis_tac [w2n_lt]) >>
  `2 ** (2 * t) <= nx * ny /\ nx * ny < 2 ** (2 * t + 2)` by
    (`2 ** (2 * t) = 2 ** t * 2 ** t /\
      2 ** (2 * t + 2) = 2 ** (t + 1) * 2 ** (t + 1)` by
       (rewrite_tac [GSYM EXP_ADD] >> conj_tac >> AP_TERM_TAC >>
        decide_tac) >>
     asm_rewrite_tac [] >> conj_tac
     >- (irule LESS_MONO_MULT2 >> asm_rewrite_tac []) >>
     irule LESS_EQ_LESS_TRANS >> qexists_tac `nx * 2 ** (t + 1)` >>
     asm_simp_tac (srw_ss()) [LE_MULT_LCANCEL, LT_MULT_RCANCEL] >>
     decide_tac) >>
  rewrite_tac [smtfp_word_multiply_def] >>
  qabbrev_tac `p = (w2w sigx : 'p word) * w2w sigy` >>
  `dimindex (:'p) = 2 * t + 2 /\ dimindex (:'s) = t + 5` by
    simp [Abbr `t`] >>
  `w2n p = nx * ny` by
    (`w2n sigx = nx /\ w2n sigy = ny` by simp [Abbr `nx`, Abbr `ny`] >>
     asm_simp_tac bool_ss [Abbr `p`, w2w_def, word_mul_n2w, w2n_n2w,
       dimword_def, LESS_MOD]) >>
  qabbrev_tac `sig = smtfp_word_fit p : 's word` >>
  qabbrev_tac `n = w2n sig` >>
  `smtfp_round_to_odd t n
     (&(nx * ny) * 2 pow (t + 5) / 2 pow (2 * t + 2))` by
    (mp_tac (Q.INST [`w` |-> `p`]
       (SPEC_ALL (INST_TYPE [``:'a`` |-> ``:'p``]
          smtfp_word_fit_round_to_odd))) >>
     impl_tac
     >- (asm_rewrite_tac [] >> strip_tac >>
         irule LESS_EQ_TRANS >> qexists_tac `2 ** (2 * t)` >>
         asm_rewrite_tac [] >> simp [EXP_BASE_LE_MONO]) >>
     `dimindex (:'s) = t + 5` by simp [Abbr `t`] >>
     asm_rewrite_tac [] >> simp_tac bool_ss [Abbr `n`, Abbr `sig`]) >>
  `&(nx * ny) * (2 : real) pow (t + 5) / 2 pow (2 * t + 2) =
   &(nx * ny) * 2 pow (t + 3) / 2 pow (2 * t)` by
    (`t + 5 = (t + 3) + 2 /\ (2 : real) pow (2 * t + 2) =
        2 pow (2 * t) * 2 pow 2` by
       (conj_tac >- decide_tac >> rewrite_tac [realTheory.REAL_POW_ADD]) >>
     asm_rewrite_tac [] >> rewrite_tac [Once realTheory.REAL_POW_ADD] >>
     `(2 : real) pow (2 * t) <> 0 /\ (2 : real) pow 2 <> 0` by simp [] >>
     asm_simp_tac bool_ss [smtfp_real_cancel_common]) >>
  `2 pow (t + 3) <= &(nx * ny) * (2 : real) pow (t + 3) / 2 pow (2 * t)` by
    (`(0 : real) < 2 pow (2 * t)` by simp [] >>
     asm_simp_tac bool_ss [realTheory.REAL_LE_RDIV_EQ] >>
     ONCE_REWRITE_TAC [Q.SPECL [`2 pow (t + 3)`, `2 pow (2 * t)`]
       realTheory.REAL_MUL_COMM] >>
     irule realTheory.REAL_LE_RMUL_IMP >> conj_tac >- (
       rewrite_tac [realTheory.REAL_OF_NUM_POW, realTheory.REAL_OF_NUM_LE] >>
       first_assum ACCEPT_TAC) >>
     simp []) >>
  `2 ** (t + 3) <= n` by
    (`2 ** (t + 3) < n + 1` by
       (rewrite_tac [GSYM realTheory.REAL_OF_NUM_LT,
          GSYM realTheory.REAL_OF_NUM_POW, GSYM realTheory.REAL_OF_NUM_ADD] >>
        qpat_x_assum `smtfp_round_to_odd _ _ _` mp_tac >>
        asm_rewrite_tac [smtfp_round_to_odd_def] >>
        qpat_x_assum `2 pow (t + 3) <= _` mp_tac >>
        realLib.REAL_ARITH_TAC) >>
     decide_tac) >>
  `n < 2 ** (t + 5)` by
    (`dimword (:'s) = 2 ** (t + 5)` by asm_simp_tac bool_ss [dimword_def] >>
     metis_tac [w2n_lt]) >>
  `0 < 2 ** (t + 3)` by simp [] >>
  `sig <> 0w` by
    (strip_tac >> `n = 0` by simp [Abbr `n`] >> decide_tac) >>
  `dimindex (:'s) - 1 - LOG2 n <= 1` by
    (`0 < n` by decide_tac >>
     `n < 2 ** (LOG2 n + 1)` by
       (mp_tac (Q.SPEC `n` logrootTheory.LOG_MOD) >>
        mp_tac (Q.SPECL [`2`, `n`] logrootTheory.LOG) >>
        simp [bitTheory.LOG2_def, ADD1]) >>
     `2 ** (t + 3) < 2 ** (LOG2 n + 1)` by decide_tac >>
     fs [EXP_BASE_LT_MONO]) >>
  `w2i (expa + expb) = &(ax + ay) - &(bx + cy)` by
    (`expa = i2w (&ax - &bx) /\ expb = i2w (&ay - &cy)` by
       metis_tac [integer_wordTheory.i2w_w2i] >>
     asm_rewrite_tac [integer_wordTheory.word_i2w_add] >>
     `(&ax - &bx) + (&ay - &cy) : int = &(ax + ay) - &(bx + cy)` by
       (rewrite_tac [GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
     asm_rewrite_tac [] >> irule integer_wordTheory.w2i_i2w >>
     rewrite_tac [integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def] >>
     `ax + ay < bx + cy + words$INT_MIN (:'c) /\
      bx + cy <= ax + ay + words$INT_MIN (:'c) /\
      0 < words$INT_MIN (:'c)` by decide_tac >>
     `&(ax + ay) < &(bx + cy) + &(words$INT_MIN (:'c)) : int /\
      &(bx + cy) <= &(ax + ay) + &(words$INT_MIN (:'c)) : int /\
      0 < &(words$INT_MIN (:'c)) : int` by
       (rewrite_tac [integerTheory.INT_ADD, integerTheory.INT_LT,
         integerTheory.INT_LE] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     ntac 3 (pop_assum mp_tac) >>
     qabbrev_tac `l = &(ax + ay) : int` >>
     qabbrev_tac `r = &(bx + cy) : int` >>
     qabbrev_tac `m = &(words$INT_MIN (:'c)) : int` >>
     rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
  qabbrev_tac `v = &(nx * ny) * 2 pow (ax + ay) /
                   (2 : real) pow (bx + cy + 2 * t)` >>
  `0 <= v` by
    (qunabbrev_tac `v` >> irule realTheory.REAL_LE_DIV >>
     rewrite_tac [realTheory.REAL_OF_NUM_POW, realTheory.REAL_OF_NUM_MUL,
       realTheory.REAL_POS]) >>
  `(if sx = 0w then 1 else -1) * (&nx * 2 pow ax / 2 pow (bx + t)) *
   ((if sy = 0w then 1 else -1) * (&ny * 2 pow ay / 2 pow (cy + t))) =
   if (sx ?? sy) = 0w then v else -v : real` by
    (`&nx * 2 pow ax / 2 pow (bx + t) * (&ny * 2 pow ay / 2 pow (cy + t)) =
      v` by
       (`(2 : real) pow (2 * t) = 2 pow t * 2 pow t` by
          rewrite_tac [TIMES2, realTheory.REAL_POW_ADD] >>
        asm_simp_tac bool_ss [Abbr `v`, GSYM realTheory.REAL_OF_NUM_MUL,
          realTheory.REAL_POW_ADD] >>
        `(2 : real) pow bx <> 0 /\ (2 : real) pow cy <> 0 /\
         (2 : real) pow t <> 0` by simp [] >>
        asm_simp_tac bool_ss [smtfp_real_mul_fractions]) >>
     pop_assum (fn th => rewrite_tac [GSYM th]) >>
     map_every wordsLib.Cases_on_word_value [`sx`, `sy`] >>
     simp [] >> EVAL_TAC >>
     simp [realTheory.REAL_NEG_LMUL, realTheory.REAL_NEG_RMUL]) >>
  `(sx <> sy) <=> ((sx ?? sy) = 1w)` by
    (map_every wordsLib.Cases_on_word_value [`sx`, `sy`] >> EVAL_TAC) >>
  asm_rewrite_tac [] >>
  qpat_x_assum `(sx ?? sy) = if sx = sy then _ else _`
    (SUBST1_TAC o SYM) >>
  qpat_x_assum `(sx <> sy) <=> _` kall_tac >>
  qabbrev_tac `sign = sx ?? sy` >>
  `!shape : 'd word.
     (\(s,e,f). smtfp_bits s e f : ('t,'w) smtfp)
       ((\(e,f). (sign,e,f))
          (smtfp_word_round_fields mode sign sig (expa + expb) shape)) =
     smtfp_word_round mode sign sig (expa + expb) shape` by
    (gen_tac >> rewrite_tac [smtfp_word_round_def] >>
     Cases_on `smtfp_word_round_fields mode sign sig (expa + expb) shape :
               'w word # 't word` >>
     simp []) >>
  asm_rewrite_tac [] >>
  `(n2w B : 'c word) < expa + expb <=> &B < &(ax + ay) - &(bx + cy) : int` by
    (`B < words$INT_MIN (:'c)` by decide_tac >>
     asm_simp_tac bool_ss [integer_wordTheory.WORD_LTi,
       integer_wordTheory.w2i_n2w_pos]) >>
  Cases_on `&B < &(ax + ay) - &(bx + cy) : int`
  >- (`(n2w B : 'c word) < expa + expb` by asm_rewrite_tac [] >>
      `2 pow (B + 1) <= v` by
        (`B + 1 + bx + cy <= ax + ay` by
           (qpat_x_assum `&B < _ - _` mp_tac >>
            rewrite_tac [GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
         `(0 : real) < 2 pow (bx + cy + 2 * t)` by simp [] >>
         asm_simp_tac bool_ss [Abbr `v`, realTheory.REAL_LE_RDIV_EQ] >>
         `2 pow (B + 1) * 2 pow (bx + cy + 2 * t) =
          2 pow (2 * t) * (2 : real) pow (B + 1 + bx + cy)` by
           (rewrite_tac [GSYM realTheory.REAL_POW_ADD] >> AP_TERM_TAC >>
            decide_tac) >>
         asm_rewrite_tac [] >> irule realTheory.REAL_LE_MUL2 >>
         rpt conj_tac
         >- (rewrite_tac [realTheory.REAL_OF_NUM_POW,
               realTheory.REAL_OF_NUM_LE] >> first_assum ACCEPT_TAC)
         >- (irule realTheory.REAL_POW_MONO >> simp [])
         >- simp []
         >- simp []) >>
      `words$INT_MAX (:'w) = B` by simp [Abbr `B`] >>
      mp_tac (Q.INST [`x` |-> `v`] (SPEC_ALL smtfp_round_overflow)) >>
      asm_rewrite_tac [] >> disch_then (fn th => rewrite_tac [th]) >>
      `!format : ('t,'w) smtfp.
         smtfp_word_round mode sign sig (expa + expb) (ARB : 'd word) =
         smtfp_circuit_overflow mode format sign` by
        (gen_tac >> irule smtfp_word_round_overflow >>
         qpat_x_assum `Abbrev (B = _)`
           (rewrite_tac o single o SYM o
            REWRITE_RULE [markerTheory.Abbrev_def]) >>
         first_assum ACCEPT_TAC) >>
      asm_rewrite_tac [] >> simp [canon_def, smtfp_rep_canonical]) >>
  `w2i (expa + expb) <= &B : int` by
    (asm_rewrite_tac [] >> qpat_x_assum `~(&B < _ - _)` mp_tac >>
     intLib.ARITH_TAC) >>
  `smtfp_word_round mode sign sig (expa + expb) (ARB : 'd word) =
   (SmtFp (canon (smt_float_round mode (sign = 1w)
     (if sign = 0w then &n * 2 pow (ax + ay) / 2 pow (bx + cy + t + 3)
      else -(&n * 2 pow (ax + ay) / 2 pow (bx + cy + t + 3)))
     : ('t,'w) float)) : ('t,'w) smtfp)` by
    (mp_tac (Q.INST [`exp_in` |-> `expa + expb`, `a` |-> `ax + ay`,
       `b` |-> `bx + cy`, `shape` |-> `ARB : 'd word`]
       (SPEC_ALL smtfp_word_round_exact)) >>
     impl_tac
     >- (rewrite_tac [smtfp_word_round_capacity_def] >>
         `dimindex (:'t) = t /\ words$INT_MAX (:'w) = B` by
           simp [Abbr `t`, Abbr `B`] >>
         `w2n sig = n` by simp [Abbr `n`] >>
         asm_rewrite_tac [] >>
         `t + 3 < 2 * words$INT_MIN (:'c)` by decide_tac >>
         asm_rewrite_tac [integer_wordTheory.INT_MIN_def] >>
         rpt conj_tac >| [
           decide_tac,
           qpat_x_assum `words$INT_MIN (:'c) = 2 ** _`
             (fn th => rewrite_tac [GSYM th]) >> first_assum ACCEPT_TAC,
           `t + 5 - 1 - LOG2 n <= 1` by
             (qpat_x_assum `_ - LOG2 n <= 1` mp_tac >> asm_rewrite_tac []) >>
           `&(bx + cy) + &(t + 5 - 1 - LOG2 n) <=
            &(ax + ay) + &B + &(words$INT_MIN (:'c)) : int` by
             (rewrite_tac [integerTheory.INT_ADD, integerTheory.INT_LE] >>
              decide_tac) >>
           rewrite_tac [integer_wordTheory.INT_MAX_def] >>
           pop_assum mp_tac >>
           qabbrev_tac `l = &(ax + ay) : int` >>
           qabbrev_tac `r = &(bx + cy) : int` >>
           qabbrev_tac `m = &(words$INT_MIN (:'c)) : int` >>
           qabbrev_tac `z = &(t + 5 - 1 - LOG2 n) : int` >>
           qabbrev_tac `h = &B : int` >>
           rpt (pop_assum kall_tac) >> intLib.ARITH_TAC,
           qpat_x_assum `~(&B < _ - _)` mp_tac >> intLib.ARITH_TAC]) >>
     `dimindex (:'t) = t /\ w2n sig = n` by simp [Abbr `t`, Abbr `n`] >>
     asm_rewrite_tac []) >>
  `smtfp_round_to_odd (dimindex (:'t)) n
     (v * 2 pow (bx + cy + t + 3) / 2 pow (ax + ay))` by
    (`v * 2 pow (bx + cy + t + 3) / 2 pow (ax + ay) =
      &(nx * ny) * 2 pow (t + 3) / 2 pow (2 * t)` by
       (`bx + cy + t + 3 = (bx + cy) + (t + 3)` by decide_tac >>
        asm_simp_tac bool_ss [Abbr `v`] >>
        `(2 : real) pow (bx + cy + 2 * t) =
           2 pow (bx + cy) * 2 pow (2 * t) /\
         (2 : real) pow (bx + cy + (t + 3)) =
           2 pow (bx + cy) * 2 pow (t + 3)` by
          rewrite_tac [GSYM realTheory.REAL_POW_ADD] >>
        `(2 : real) pow (ax + ay) <> 0 /\ (2 : real) pow (bx + cy) <> 0 /\
         (2 : real) pow (2 * t) <> 0` by simp [] >>
        asm_simp_tac bool_ss [smtfp_real_scale_back]) >>
     `dimindex (:'t) = t` by simp [Abbr `t`] >>
     asm_rewrite_tac [] >>
     qpat_x_assum `&(nx * ny) * 2 pow (t + 5) / _ = _`
       (fn th => rewrite_tac [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`x` |-> `v`, `a` |-> `ax + ay`,
       `b` |-> `bx + cy + t + 3`] (SPEC_ALL smtfp_round_alike)) >>
  asm_rewrite_tac [] >> disch_then (fn th => rewrite_tac [th])
QED

Theorem smtfp_mul_nan_left:
  smtfp_mul mode (smtfp_nan : ('t,'w) smtfp) x = smtfp_nan
Proof
  simp [smtfp_mul_def] >>
  irule smtfp_op_nan >>
  Cases_on `mode` >>
  simp [smtfp_nan_def, smtfp_canonical_def, canon_def, smt_float_mul_def,
        to_binary_rounding_def, binary_ieeeTheory.float_mul_def,
        binary_ieeeTheory.float_is_nan_def,
        binary_ieeeTheory.some_nan_properties]
QED

Theorem smtfp_mul_nan_right:
  smtfp_mul mode x (smtfp_nan : ('t,'w) smtfp) = smtfp_nan
Proof
  once_rewrite_tac [smtfp_mul_comm] >>
  MATCH_ACCEPT_TAC smtfp_mul_nan_left
QED
