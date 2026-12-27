(* Copyright (c) 2026 The HOL4 contributors. *)

Theory smtfloatWordDiv
Ancestors
  smtfloatWordMul integer integer_word real binary_ieee smtfloat
  smtfloatReplay smtfloatReplayWord smtfloatReplayEncodeWord smtfloatRound
  smtfloatWordRound words bit arithmetic
Libs
  wordsLib intLib realLib

val _ = intLib.deprecate_int ();

(* A nonzero remainder of a scaled division is visible in the low quotient
   bits, provided their range is at least as large as the divisor. *)
Theorem smtfp_div_sticky:
  j <= k /\ 0 < b /\ b <= 2 ** j /\ (a * 2 ** k) MOD b <> 0 ==>
  ((a * 2 ** k) DIV b) MOD 2 ** j <> 0
Proof
  strip_tac >>
  qabbrev_tac `n = a * 2 ** k` >>
  qabbrev_tac `r = n MOD b` >>
  strip_tac >>
  `k = k - j + j` by decide_tac >>
  `n MOD 2 ** j = 0` by
    (qunabbrev_tac `n` >>
     qpat_x_assum `k = _` (fn th => once_rewrite_tac [th]) >>
     simp [EXP_ADD, MULT_ASSOC, MOD_EQ_0]) >>
  `r < 2 ** j /\ n = n DIV b * b + r` by
    (`n = n DIV b * b + n MOD b /\ n MOD b < b` by simp [DIVISION] >>
     fs [Abbr `r`] >> decide_tac) >>
  `(n DIV b * b) MOD 2 ** j = 0` by
    (irule MOD_MULTIPLE_ZERO >> simp []) >>
  `(n DIV b * b + r) MOD 2 ** j = r` by
    (once_rewrite_tac [GSYM MOD_PLUS] >>
     asm_simp_tac bool_ss [LESS_MOD, ADD_CLAUSES, MOD_MOD, ZERO_LT_EXP]) >>
  metis_tac []
QED

(* The low quotient bits form the sticky bit of the significand. *)
Definition smtfp_word_div_quotient_def:
  smtfp_word_div_quotient (sigx : 'm word) (sigy : 'm word)
      (shape : 'p word) : 'p word =
    ((w2w sigx : 'p word) << (2 * dimindex (:'m) + 2)) // w2w sigy
End

Definition smtfp_word_div_significand_def:
  smtfp_word_div_significand (quotient : 'p word)
      (format : 't itself) : 's word =
    (w2w (quotient >>> (dimindex (:'t) + 1)) : 's word) ||
    if (dimindex (:'t) -- 0) quotient = 0w then 0w else 1w
End

(* Before rounding, move the leading bit to the units position. *)
Definition smtfp_word_div_shift_def:
  smtfp_word_div_shift (sig : 's word) : 's word =
    let lz = smtfp_word_leading_zeros sig : 's word in
    if lz <=+ 1w then 0w else lz - 1w
End

Definition smtfp_word_div_round_def:
  smtfp_word_div_round mode sign (sig : 's word) (exponent : 'c word)
      (shift : 's word) (shape : 'd word) : 'w word # 't word =
    smtfp_word_round_fields mode sign (smtfp_word_lsl_bv sig shift)
      (exponent - w2w shift) shape
End

Definition smtfp_word_div_finite_def:
  smtfp_word_div_finite mode sign (x : 'm word # 'c word)
      (y : 'm word # 'c word)
      (widths : ('p # 's # 'd) itself) : 'w word # 't word =
    let (sigx, expx) = x in
    let (sigy, expy) = y in
    let q = smtfp_word_div_quotient sigx sigy (ARB : 'p word) in
    if q >>> (2 * dimindex (:'t) + 6) <> 0w then
      (UINT_MAXw, 0w)
    else
      let sig = smtfp_word_div_significand q (:'t) : 's word in
      smtfp_word_div_round mode sign sig (expx - expy)
        (smtfp_word_div_shift sig) (ARB : 'd word)
End

Definition smtfp_word_div_fields_def:
  smtfp_word_div_fields mode (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('m # 'p # 's # 'd # 'c) itself) :
      word1 # 'w word # 't word =
    let sign = sx ?? sy in
    let xinf = (ex = UINT_MAXw) in
    let yinf = (ey = UINT_MAXw) in
    let xzero = (ex = 0w /\ fx = 0w) in
    let yzero = (ey = 0w /\ fy = 0w) in
      if smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy \/
         xinf /\ yinf \/ xzero /\ yzero then (0w, UINT_MAXw, 1w)
      else if xinf \/ yzero then (sign, UINT_MAXw, 0w)
      else if yinf \/ xzero then (sign, 0w, 0w)
      else
        let (exponent, fraction) =
          smtfp_word_div_finite mode sign
            (smtfp_word_unpack ex fx : 'm word # 'c word)
            (smtfp_word_unpack ey fy) (:'p # 's # 'd) in
          (sign, exponent, fraction)
End

Definition smtfp_word_div_def:
  smtfp_word_div mode (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('m # 'p # 's # 'd # 'c) itself) : ('t,'w) smtfp =
    let (sign, exponent, fraction) =
      smtfp_word_div_fields mode sx ex fx sy ey fy widths in
      smtfp_bits sign exponent fraction
End

Theorem smtfp_div_scaled_div[local]:
  0 < b /\ 0 < d ==> (m * d DIV (b * d) = m DIV b)
Proof
  strip_tac >>
  `0 < b * d` by simp [] >>
  asm_simp_tac bool_ss [DIV_EQ_X, MULT_ASSOC, LE_MULT_RCANCEL,
    LT_MULT_RCANCEL] >>
  metis_tac [DIV_EQ_X]
QED

Theorem smtfp_div_floor[local]:
  0 < b ==>
  let r = (&m / &b : real) in
  let h = m DIV b in
    0 <= r /\ (r = &h <=> m MOD b = 0) /\ h = NUM_FLOOR r
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  qabbrev_tac `h = m DIV b` >>
  `(0 : real) < &b` by simp [] >>
  `0 <= (&m / &b : real)` by simp [REAL_LE_DIV] >>
  `m = h * b <=> m MOD b = 0` by
    (qpat_assum `0 < b` (mp_tac o CONJUNCT1 o Q.SPEC `m` o
       MATCH_MP (Q.SPEC `b` DIVISION)) >>
     simp_tac bool_ss [Abbr `h`] >>
     disch_then (fn th => CONV_TAC (LAND_CONV (LAND_CONV (REWR_CONV th)))) >>
     REWRITE_TAC [ADD_INV_0_EQ]) >>
  `h * b <= m /\ m < (h + 1) * b` by
    (qpat_assum `0 < b` (fn positive =>
       mp_tac (MATCH_MP (Q.SPECL [`m DIV b`, `m`, `b`] DIV_EQ_X)
         positive)) >>
     simp_tac bool_ss [Abbr `h`, ADD1]) >>
  `h = NUM_FLOOR (&m / &b)` by
    (irule LESS_EQUAL_ANTISYM >>
     asm_simp_tac bool_ss [NUM_FLOOR_LE2, NUM_FLOOR_LET, REAL_OF_NUM_ADD,
       REAL_LE_RDIV_EQ, REAL_LT_LDIV_EQ, REAL_OF_NUM_MUL, REAL_OF_NUM_LE,
       REAL_OF_NUM_LT]) >>
  qpat_x_assum `h = NUM_FLOOR _` (fn th => rewrite_tac [GSYM th]) >>
  asm_simp_tac bool_ss [REAL_EQ_LDIV_EQ, REAL_OF_NUM_MUL, REAL_OF_NUM_EQ]
QED

(* The jam of the wide quotient is the round-to-odd of the exact quotient
   scaled to the units of the rounder. *)
Theorem smtfp_div_jam[local]:
  2 ** t <= a /\ a < 2 ** (t + 1) /\
  2 ** t <= b /\ b < 2 ** (t + 1) ==>
  let q = (a * 2 ** (2 * t + 4)) DIV b in
  let n = smtfp_jam q (t + 1) in
    2 ** (t + 2) <= n /\ n < 2 ** (t + 4) /\
    smtfp_round_to_odd t n (&a * 2 pow (t + 3) / &b)
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  qabbrev_tac `d = 2 ** (t + 1)` >>
  qabbrev_tac `m = a * 2 ** (t + 3)` >>
  qabbrev_tac `q = a * 2 ** (2 * t + 4) DIV b` >>
  qabbrev_tac `h = m DIV b` >>
  `0 < b /\ 0 < d /\ b <= d` by
    (`0 < 2 ** t` by simp [ZERO_LT_EXP] >>
     conj_tac >- decide_tac >>
     simp [Abbr `d`, ZERO_LT_EXP] >> decide_tac) >>
  `a * 2 ** (2 * t + 4) = m * d` by
    (simp_tac bool_ss [Abbr `m`, Abbr `d`, GSYM MULT_ASSOC] >>
     AP_TERM_TAC >>
     `2 * t + 4 = (t + 3) + (t + 1)` by decide_tac >>
     pop_assum (fn th => CONV_TAC (LHS_CONV (RAND_CONV (REWR_CONV th)))) >>
     REWRITE_TAC [EXP_ADD]) >>
  `q = m * d DIV b` by asm_simp_tac bool_ss [Abbr `q`] >>
  `q DIV d = h` by
    (qpat_assum `q = _ DIV _` (fn th => rewrite_tac [th]) >>
     asm_simp_tac bool_ss [Abbr `h`, DIV_DIV_DIV_MULT,
       smtfp_div_scaled_div]) >>
  `m = h * b + m MOD b /\ m MOD b < b` by
    (qpat_assum `0 < b` (mp_tac o Q.SPEC `m` o MATCH_MP
       (Q.SPEC `b` DIVISION)) >>
     simp_tac bool_ss [Abbr `h`]) >>
  `m * d = q * b + (m * d) MOD b` by
    (qpat_assum `0 < b` (mp_tac o CONJUNCT1 o Q.SPEC `m * d` o
       MATCH_MP (Q.SPEC `b` DIVISION)) >>
     asm_simp_tac bool_ss [Abbr `q`]) >>
  `q = h * d + q MOD d` by
    (qpat_assum `0 < d` (mp_tac o CONJUNCT1 o Q.SPEC `q` o
       MATCH_MP (Q.SPEC `d` DIVISION)) >>
     qpat_assum `q DIV d = h` (fn th => simp_tac bool_ss [th])) >>
  `m MOD b = 0 <=> q MOD d = 0` by
    (eq_tac >> strip_tac
     >- (`m = h * b` by
           (qpat_assum `m MOD b = 0` (fn rem =>
              qpat_assum `m = h * b + m MOD b`
                (ACCEPT_TAC o REWRITE_RULE [rem, ADD_CLAUSES]))) >>
         `m * d = (h * d) * b` by
           (qpat_assum `m = h * b` SUBST1_TAC >>
            CONV_TAC (AC_CONV (MULT_ASSOC, MULT_COMM))) >>
         qpat_assum `q = m * d DIV b` (fn th => once_rewrite_tac [th]) >>
         qpat_assum `m * d = (h * d) * b` (fn th => once_rewrite_tac [th]) >>
         asm_simp_tac bool_ss [MULT_DIV, MOD_EQ_0]) >>
     `(m * d) MOD b = 0` by
       (spose_not_then assume_tac >>
        mp_tac (Q.INST [`j` |-> `t + 1`, `k` |-> `2 * t + 4`]
          (SPEC_ALL smtfp_div_sticky)) >>
        qpat_assum `Abbrev (q = _)` (fn th =>
          rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
        `t + 1 <= 2 * t + 4` by decide_tac >>
        fs [Abbr `d`]) >>
     `m * d = q * b` by
       (qpat_assum `(m * d) MOD b = 0` (fn rem =>
          qpat_assum `m * d = q * b + _`
            (ACCEPT_TAC o REWRITE_RULE [rem, ADD_CLAUSES]))) >>
     `q = h * d` by
       (qpat_assum `q MOD d = 0` (fn rem =>
          qpat_assum `q = h * d + _`
            (ACCEPT_TAC o REWRITE_RULE [rem, ADD_CLAUSES]))) >>
     `m = h * b` by
       (`m * d = (h * b) * d` by
          (qpat_assum `m * d = q * b` (fn th => once_rewrite_tac [th]) >>
           qpat_assum `q = h * d` SUBST1_TAC >>
           CONV_TAC (AC_CONV (MULT_ASSOC, MULT_COMM))) >>
        pop_assum mp_tac >> simp [EQ_MULT_RCANCEL]) >>
     asm_simp_tac bool_ss [MOD_EQ_0]) >>
  qabbrev_tac `r = (&a * 2 pow (t + 3) / &b : real)` >>
  `r = &m / &b` by
    (qunabbrev_tac `r` >> qunabbrev_tac `m` >>
     REWRITE_TAC [REAL_OF_NUM_POW, REAL_OF_NUM_MUL]) >>
  `0 <= r /\ (r = &h <=> m MOD b = 0) /\ h = NUM_FLOOR r` by
    (qpat_assum `0 < b` (mp_tac o MATCH_MP
       (Q.INST [`m` |-> `m`, `b` |-> `b`] smtfp_div_floor)) >>
     simp_tac bool_ss [LET_THM] >> BETA_TAC >>
     qpat_assum `r = &m / &b` (fn th => rewrite_tac [GSYM th]) >>
     qpat_assum `Abbrev (h = _)` (fn th =>
       rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)])) >>
  `2 ** (t + 2) <= h /\ h < 2 ** (t + 4)` by
    (simp_tac bool_ss [Abbr `h`, Abbr `m`] >>
     qpat_assum `0 < b` (fn th => rewrite_tac
       [MATCH_MP (Q.SPECL [`2 ** (t + 2)`, `a * 2 ** (t + 3)`, `b`]
          X_LE_DIV) th,
        MATCH_MP (Q.SPECL [`2 ** (t + 4)`, `a * 2 ** (t + 3)`, `b`]
          DIV_LT_X) th]) >>
     `2 ** (t + 3) = 2 ** (t + 2) * 2 /\
      2 ** (t + 4) = 2 ** (t + 3) * 2 /\
      2 ** (t + 1) = 2 ** t * 2` by
       (simp_tac bool_ss [EXP_ADD, GSYM MULT_ASSOC] >> EVAL_TAC) >>
     `b <= 2 * a /\ a < 2 * b` by
       (qpat_assum `a < d` mp_tac >> qpat_assum `b < d` mp_tac >>
        simp_tac bool_ss [Abbr `d`] >>
        qpat_assum `2 ** (t + 1) = _` (fn th => rewrite_tac [th]) >>
        decide_tac) >>
     conj_tac
     >- (`a * 2 ** (t + 3) = 2 ** (t + 2) * (2 * a)` by
           (qpat_assum `2 ** (t + 3) = _` (fn th => once_rewrite_tac [th]) >>
            CONV_TAC (AC_CONV (MULT_ASSOC, MULT_COMM))) >>
         pop_assum (fn th => once_rewrite_tac [th]) >>
         asm_simp_tac bool_ss [LE_MULT_LCANCEL] >> decide_tac) >>
     `2 ** (t + 4) * b = 2 ** (t + 3) * (2 * b)` by
       (qpat_assum `2 ** (t + 4) = _` (fn th => once_rewrite_tac [th]) >>
        CONV_TAC (AC_CONV (MULT_ASSOC, MULT_COMM))) >>
     pop_assum (fn th => once_rewrite_tac [th]) >>
     once_rewrite_tac [Q.SPECL [`a`, `2 ** (t + 3)`] MULT_COMM] >>
     asm_simp_tac bool_ss [LT_MULT_LCANCEL, ZERO_LT_EXP] >> decide_tac) >>
  `smtfp_jam q (t + 1) = if r = &h \/ ODD h then h else h + 1` by
    (simp_tac bool_ss [smtfp_jam_def, LET_THM] >> BETA_TAC >>
     qpat_x_assum `Abbrev (d = _)` (fn th =>
       rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_assum `q DIV d = h` (fn th => rewrite_tac [th]) >>
     qpat_assum `r = &h <=> _` (fn th => rewrite_tac [th]) >>
     qpat_assum `m MOD b = 0 <=> _` (fn th => rewrite_tac [th]) >>
     Cases_on `q MOD d = 0` >> Cases_on `ODD h` >> simp [EVEN_ODD]) >>
  qpat_assum `smtfp_jam _ _ = _` (fn th => rewrite_tac [th]) >>
  rpt conj_tac
  >- (COND_CASES_TAC >> decide_tac)
  >- (COND_CASES_TAC >- first_assum ACCEPT_TAC >>
      `EVEN (2 ** (t + 4))` by simp [EVEN_EXP] >>
      `~ODD h` by metis_tac [] >>
      `ODD (h + 1)` by simp [ODD_ADD] >>
      `h + 1 <> 2 ** (t + 4)` by metis_tac [ODD_EVEN] >>
      decide_tac) >>
  irule smtfp_round_to_odd_floor >> simp []
QED

Theorem smtfp_word_div_quotient_value[local]:
  dimindex (:'p) = 3 * dimindex (:'m) + 2 ==>
  w2n (smtfp_word_div_quotient (sigx : 'm word) sigy (ARB : 'p word)) =
  (w2n sigx * 2 ** (2 * dimindex (:'m) + 2)) DIV w2n sigy
Proof
  strip_tac >>
  qabbrev_tac `m = dimindex (:'m)` >>
  qabbrev_tac `k = 2 * m + 2` >>
  `dimword (:'p) = 2 ** m * 2 ** k` by
    (asm_rewrite_tac [dimword_def, GSYM EXP_ADD] >>
     simp [Abbr `k`]) >>
  `w2n sigx < 2 ** m /\ w2n sigy < 2 ** m` by
    simp [Abbr `m`, GSYM dimword_def, w2n_lt] >>
  `2 ** k * w2n sigx < dimword (:'p)` by
    (qpat_assum `dimword (:'p) = _` (fn th => once_rewrite_tac [th]) >>
     once_rewrite_tac [Q.SPECL [`2 ** m`, `2 ** k`] MULT_COMM] >>
     asm_simp_tac bool_ss [LT_MULT_LCANCEL, ZERO_LT_EXP] >> decide_tac) >>
  `m <= 3 * m + 2` by decide_tac >>
  `w2n ((w2w sigx : 'p word) << k) = w2n sigx * 2 ** k` by
    (asm_simp_tac bool_ss [WORD_MUL_LSL, w2w_def, word_mul_n2w,
       w2n_n2w, LESS_MOD] >> irule MULT_COMM) >>
  `w2n (w2w sigy : 'p word) = w2n sigy` by
    (simp_tac bool_ss [w2n_w2w] >>
     `dimindex (:'m) = m` by simp [Abbr `m`] >>
     asm_rewrite_tac []) >>
  `(w2n sigx * 2 ** k) DIV w2n sigy < dimword (:'p)` by
    (irule LESS_EQ_LESS_TRANS >>
     qexists_tac `w2n sigx * 2 ** k` >>
     `w2n sigx * 2 ** k < dimword (:'p)` by metis_tac [MULT_COMM] >>
     Cases_on `w2n sigy = 0` >> simp [DIV_LESS_EQ]) >>
  `2 * dimindex (:'m) + 2 = k` by simp [Abbr `m`, Abbr `k`] >>
  asm_simp_tac bool_ss [smtfp_word_div_quotient_def, word_div_def, w2n_n2w,
    LESS_MOD]
QED

Theorem smtfp_word_div_significand_value[local]:
  0 < dimindex (:'t) + 1 /\ dimindex (:'t) + 1 < dimindex (:'p) /\
  smtfp_jam (w2n (q : 'p word)) (dimindex (:'t) + 1) < dimword (:'s) ==>
  w2n (smtfp_word_div_significand q (:'t) : 's word) =
  smtfp_jam (w2n q) (dimindex (:'t) + 1)
Proof
  strip_tac >> rewrite_tac [smtfp_word_div_significand_def] >>
  qabbrev_tac `d = dimindex (:'t) + 1` >>
  `d - 1 = dimindex (:'t)` by simp [Abbr `d`] >>
  `w2w (q >>> d) ||
      (if (d - 1 -- 0) q = 0w then 0w else 1w) =
    (w2w (q >>> d || (if (d - 1 -- 0) q = 0w then 0w else 1w)) :
       's word)` by
    (rewrite_tac [GSYM (CONJUNCT1 (CONJUNCT2 WORD_w2w_OVER_BITWISE))] >>
     `(w2w (1w : 'p word) : 's word) = 1w` by
       simp [w2w_n2w, BITS_ZERO3] >>
     COND_CASES_TAC >> asm_rewrite_tac [w2w_0]) >>
  `w2n (q >>> d || (if (d - 1 -- 0) q = 0w then 0w else 1w)) =
    smtfp_jam (w2n q) d` by
    (irule smtfp_word_sticky_shift >> asm_rewrite_tac []) >>
  qpat_assum `d - 1 = _` (fn th => rewrite_tac [GSYM th]) >>
  qpat_assum `w2w _ || _ = _` (fn th => rewrite_tac [th]) >>
  asm_simp_tac bool_ss [w2w_def, w2n_n2w, LESS_MOD]
QED

Theorem smtfp_div_quotient_high[local]:
  2 ** t <= b /\ a < 2 ** (t + 1) ==>
  a * 2 ** (2 * t + 4) DIV b < 2 ** (2 * t + 6)
Proof
  strip_tac >>
  `0 < 2 ** t` by simp [ZERO_LT_EXP] >>
  `0 < b` by decide_tac >>
  `a < 4 * b` by
    (`2 ** (t + 1) = 2 * 2 ** t` by simp [EXP_ADD] >> decide_tac) >>
  asm_simp_tac bool_ss [DIV_LT_X] >>
  `2 ** (2 * t + 6) = 2 ** (2 * t + 4) * 4` by
    (`2 * t + 6 = (2 * t + 4) + 2` by decide_tac >>
     pop_assum (fn th => once_rewrite_tac [th]) >> simp [EXP_ADD]) >>
  `2 ** (2 * t + 6) * b = (4 * b) * 2 ** (2 * t + 4)` by
    (qpat_assum `2 ** (2 * t + 6) = _` (fn th => once_rewrite_tac [th]) >>
     CONV_TAC (AC_CONV (MULT_ASSOC, MULT_COMM))) >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  asm_simp_tac bool_ss [LT_MULT_RCANCEL, ZERO_LT_EXP] >> decide_tac
QED

Theorem smtfp_word_div_normalise[local]:
  dimindex (:'s) = t + 5 /\
  2 ** (t + 2) <= w2n (sig : 's word) /\ w2n sig < 2 ** (t + 4) ==>
  let k = if w2n sig < 2 ** (t + 3) then 1 else 0 in
  let z = sig << k in
    smtfp_word_div_shift sig = n2w k /\
    w2n z = w2n sig * 2 ** k /\ 2 ** (t + 3) <= w2n z /\
    dimindex (:'s) - 1 - LOG2 (w2n z) = 1
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  qabbrev_tac `n = w2n sig` >>
  `2 ** (t + 3) = 2 * 2 ** (t + 2) /\
   2 ** (t + 4) = 2 * 2 ** (t + 3) /\
   dimword (:'s) = 2 * 2 ** (t + 4)` by
    (asm_simp_tac bool_ss [dimword_def] >>
     rpt conj_tac >> CONV_TAC (RHS_CONV (REWR_CONV MULT_COMM)) >>
     simp_tac bool_ss [EXP_ADD, GSYM MULT_ASSOC] >> EVAL_TAC) >>
  `sig <> 0w` by
    (strip_tac >> `n = 0` by asm_simp_tac bool_ss [Abbr `n`, w2n_eq_0] >>
     `0 < 2 ** (t + 2)` by (simp_tac bool_ss [ZERO_LT_EXP] >> decide_tac) >>
     decide_tac) >>
  `(smtfp_word_leading_zeros sig : 's word) =
    n2w (dimindex (:'s) - 1 - LOG2 n)` by
    (simp_tac bool_ss [Abbr `n`] >> irule smtfp_word_leading_zeros_value >>
     first_assum ACCEPT_TAC) >>
  `SUC (t + 2) = t + 3 /\ SUC (t + 3) = t + 4` by decide_tac >>
  Cases_on `n < 2 ** (t + 3)` >> asm_simp_tac bool_ss []
  >- (`LOG2 n = t + 2` by
        (irule LOG2_UNIQUE >> asm_simp_tac bool_ss [] >> decide_tac) >>
      `dimindex (:'s) - 1 - LOG2 n = 2` by decide_tac >>
      `w2n (sig << 1) = 2 * n` by
        (`sig = n2w n` by simp [Abbr `n`] >>
         `2 * n < dimword (:'s)` by decide_tac >>
         asm_simp_tac bool_ss [WORD_MUL_LSL, word_mul_n2w, w2n_n2w,
           LESS_MOD, EXP_1]) >>
      `LOG2 (2 * n) = t + 3` by
        (irule LOG2_UNIQUE >> asm_simp_tac bool_ss [] >> decide_tac) >>
      `(2w : 's word) - 1w = 1w /\ ~((2w : 's word) <=+ 1w)` by
        (conj_tac
         >- (mp_tac (Q.SPECL [`2`, `1`] n2w_sub |> INST_TYPE
               [alpha |-> ``:'s``]) >> simp []) >>
         `2 ** 1 < 2 ** dimindex (:'s)` by
           simp [EXP_BASE_LT_MONO] >>
         `2 < dimword (:'s)` by
           (rewrite_tac [dimword_def] >>
            qpat_assum `2 ** 1 < _` (ACCEPT_TAC o REWRITE_RULE [EXP_1])) >>
         `1 < dimword (:'s)` by decide_tac >>
         asm_simp_tac bool_ss [WORD_LS, w2n_n2w, LESS_MOD] >> decide_tac) >>
      asm_simp_tac bool_ss [smtfp_word_div_shift_def, LET_THM, EXP_1,
        MULT_COMM] >> decide_tac) >>
  `LOG2 n = t + 3` by
    (irule LOG2_UNIQUE >> asm_simp_tac bool_ss [] >> decide_tac) >>
  `dimindex (:'s) - 1 - LOG2 n = 1` by decide_tac >>
  simp [smtfp_word_div_shift_def, LET_THM]
QED

Theorem smtfp_word_div_exponent[local]:
  w2i (expx : 'c word) = &ax - &bx /\
  w2i (expy : 'c word) = &ay - &by /\
  0 < ax /\ ax <= 2 * B /\ 0 < ay /\ ay <= 2 * B /\
  B <= bx /\ bx <= B + t /\ B <= by /\ by <= B + t /\
  k <= 1 /\ 2 * (B + t) <= words$INT_MIN (:'c) ==>
  w2i (expx - expy - n2w k) = &(ax + by) - &(bx + ay + k)
Proof
  strip_tac >>
  `expx = i2w (&ax - &bx) /\ expy = i2w (&ay - &by)` by
    metis_tac [i2w_w2i] >>
  `expx - expy - n2w k = i2w (&(ax + by) - &(bx + ay + k))` by
    (asm_rewrite_tac [GSYM i2w_pos] >>
     simp_tac bool_ss [word_sub_def, WORD_NEG_MUL, MULT_MINUS_ONE,
       word_i2w_add, int_sub, GSYM INT_ADD] >>
     AP_TERM_TAC >> intLib.ARITH_TAC) >>
  qpat_assum `expx - expy - n2w k = _` (fn th => once_rewrite_tac [th]) >>
  irule w2i_i2w >>
  `0 < words$INT_MIN (:'c)` by simp [] >>
  `bx + ay + k <= ax + by + words$INT_MIN (:'c) /\
   ax + by < bx + ay + k + words$INT_MIN (:'c)` by decide_tac >>
  ntac 2 (pop_assum mp_tac) >>
  rewrite_tac [GSYM INT_ADD, GSYM INT_LE, GSYM INT_LT,
    integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def] >>
  intLib.ARITH_TAC
QED

(* Both rounds have the same value after scaling back to quotient units. *)
Theorem smtfp_div_rescale[local]:
  0 < (y : real) ==>
  x * 2 pow a / (y * 2 pow b) * 2 pow (b + k + t + 3) / 2 pow (a + k) =
  x * 2 pow (t + 3) / y
Proof
  strip_tac >>
  `(2 : real) pow (b + k + t + 3) =
    2 pow b * 2 pow k * 2 pow (t + 3)` by
    (`b + k + t + 3 = (b + k) + (t + 3)` by decide_tac >>
     pop_assum (fn th => CONV_TAC (LHS_CONV (RAND_CONV (REWR_CONV th)))) >>
     CONV_TAC (LHS_CONV (REWR_CONV REAL_POW_ADD)) >>
     CONV_TAC (LHS_CONV (LAND_CONV (REWR_CONV REAL_POW_ADD))) >>
     REFL_TAC) >>
  `(2 : real) pow (a + k) = 2 pow a * 2 pow k` by
    MATCH_ACCEPT_TAC REAL_POW_ADD >>
  `y <> 0` by realLib.REAL_ASM_ARITH_TAC >>
  `(2 : real) pow a <> 0 /\ (2 : real) pow b <> 0 /\
    (2 : real) pow k <> 0` by simp [] >>
  asm_simp_tac bool_ss [] >>
  irule (RealField.REAL_FIELD
    ``(y:real) <> 0 /\ p <> 0 /\ q <> 0 /\ u <> 0 ==>
      x * p / (y * q) * (q * u * s) / (p * u) = x * s / y``) >>
  asm_simp_tac bool_ss []
QED

Theorem smtfp_word_div_finite_exact[local]:
  2 <= dimindex (:'w) /\ dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 3 * dimindex (:'m) + 2 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * (INT_MAX (:'w) + dimindex (:'t)) <= words$INT_MIN (:'c) /\
  dimindex (:'w) + 2 <= dimindex (:'c) /\
  2 ** dimindex (:'t) <= w2n (sigx : 'm word) /\
  2 ** dimindex (:'t) <= w2n (sigy : 'm word) /\
  w2i (expx : 'c word) = &ax - &bx /\
  w2i (expy : 'c word) = &ay - &by /\
  0 < ax /\ ax <= 2 * INT_MAX (:'w) /\
  0 < ay /\ ay <= 2 * INT_MAX (:'w) /\
  INT_MAX (:'w) <= bx /\ bx <= INT_MAX (:'w) + dimindex (:'t) /\
  INT_MAX (:'w) <= by /\ by <= INT_MAX (:'w) + dimindex (:'t) ==>
  let (e,f) = smtfp_word_div_finite mode sign (sigx, expx) (sigy, expy)
    (:'p # 's # 'd) in
  let v = &(w2n sigx) * 2 pow (ax + by) / (&(w2n sigy) * 2 pow (bx + ay)) in
    smtfp_bits sign (e : 'w word) (f : 't word) =
    SmtFp (canon (smt_float_round mode (sign = 1w)
      (if sign = 0w then v else -v)))
Proof
  strip_tac >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `B = words$INT_MAX (:'w)` >>
  qabbrev_tac `M = words$INT_MIN (:'c)` >>
  qabbrev_tac `x = w2n sigx` >>
  qabbrev_tac `y = w2n sigy` >>
  qabbrev_tac `q = smtfp_word_div_quotient sigx sigy (ARB : 'p word)` >>
  qabbrev_tac `sig = smtfp_word_div_significand q (:'t) : 's word` >>
  `0 < t /\ 0 < M /\ words$INT_MAX (:'c) = M - 1 /\
    dimword (:'c) = 2 * M` by
    simp [Abbr `t`, Abbr `M`, ZERO_LT_INT_MIN, wordsTheory.INT_MAX_def,
      dimword_IS_TWICE_INT_MIN] >>
  `w2n sigx = x /\ w2n sigy = y` by simp [Abbr `x`, Abbr `y`] >>
  `w2n q = x * 2 ** (2 * t + 4) DIV y` by
    (asm_simp_tac bool_ss [Abbr `q`, smtfp_word_div_quotient_value] >>
     `2 * (t + 1) + 2 = 2 * t + 4` by decide_tac >> simp []) >>
  `x < 2 ** (t + 1) /\ y < 2 ** (t + 1)` by
    (`dimword (:'m) = 2 ** (t + 1)` by asm_simp_tac bool_ss [dimword_def] >>
     metis_tac [w2n_lt]) >>
  qabbrev_tac `n = smtfp_jam (w2n q) (t + 1)` >>
  `2 ** (t + 2) <= n /\ n < 2 ** (t + 4) /\
    smtfp_round_to_odd t n (&x * 2 pow (t + 3) / &y)` by
    (mp_tac (Q.INST [`a` |-> `x`, `b` |-> `y`]
       (SPEC_ALL smtfp_div_jam)) >>
     asm_simp_tac bool_ss [LET_THM, Abbr `n`]) >>
  `w2n sig = n` by
    (qunabbrev_tac `n` >> qunabbrev_tac `sig` >>
     `dimindex (:'t) = t` by simp [Abbr `t`] >>
     pop_assum (fn th => once_rewrite_tac [GSYM th]) >>
     irule smtfp_word_div_significand_value >>
     `dimindex (:'t) = t` by simp [Abbr `t`] >>
     `dimindex (:'p) = 3 * t + 5` by (simp [] >> decide_tac) >>
     `2 ** (t + 4) < dimword (:'s)` by simp [dimword_def, EXP_BASE_LT_MONO] >>
     qpat_assum `dimindex (:'t) = t` (fn th => rewrite_tac [th]) >>
     qpat_assum `dimindex (:'p) = 3 * t + 5`
       (fn th => rewrite_tac [th]) >>
     decide_tac) >>
  qabbrev_tac `k = if n < 2 ** (t + 3) then (1 : num) else 0` >>
  qabbrev_tac `z = sig << k` >>
  qabbrev_tac `e = expx - expy - n2w k` >>
  qabbrev_tac `a = ax + by` >>
  qabbrev_tac `b = bx + ay` >>
  `k <= 1` by simp [Abbr `k`] >>
  `smtfp_word_div_shift sig = n2w k /\
    w2n z = n * 2 ** k /\ 2 ** (t + 3) <= w2n z /\
    dimindex (:'s) - 1 - LOG2 (w2n z) = 1` by
    (mp_tac (Q.INST [`sig` |-> `sig`] (SPEC_ALL
       smtfp_word_div_normalise)) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM] >> BETA_TAC >>
     qpat_assum `w2n sig = n` (fn th => rewrite_tac [th]) >>
     qpat_assum `Abbrev (k = _)` (fn th =>
       rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_assum `Abbrev (z = _)` (fn th =>
       rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `q >>> (2 * t + 6) = 0w` by
    (`w2n q < 2 ** (2 * t + 6)` by
       (asm_rewrite_tac [] >> irule smtfp_div_quotient_high >>
        asm_rewrite_tac []) >>
     simp_tac bool_ss [GSYM w2n_eq_0, w2n_lsr] >>
     irule LESS_DIV_EQ_ZERO >> first_assum ACCEPT_TAC) >>
  `w2i e = &a - &(b + k)` by
    (simp_tac bool_ss [Abbr `e`, Abbr `a`, Abbr `b`, ADD_ASSOC] >>
     MATCH_MP_TAC (Q.INST [`t` |-> `t`, `B` |-> `B`]
       (SPEC_ALL smtfp_word_div_exponent)) >>
     asm_simp_tac bool_ss [Abbr `M`]) >>
  `z <> 0w` by
    (`0 < 2 ** (t + 3)` by simp [] >>
     rewrite_tac [GSYM w2n_eq_0] >> decide_tac) >>
  `(w2w (n2w k : 's word) : 'c word) = n2w k` by
    (`k = 0 \/ k = 1` by decide_tac >>
     pop_assum strip_assume_tac >> simp [w2w_n2w, BITS_ZERO3]) >>
  `(\(ex,fx). smtfp_bits sign ex fx : ('t,'w) smtfp)
      (smtfp_word_div_finite mode sign (sigx, expx) (sigy, expy)
        (:'p # 's # 'd)) =
    smtfp_word_round mode sign z e (ARB : 'd word)` by
    (simp_tac bool_ss [smtfp_word_div_finite_def, smtfp_word_round_def,
       LET_THM, pairTheory.UNCURRY, pairTheory.FST, pairTheory.SND] >>
     BETA_TAC >>
     `dimindex (:'t) = t` by simp [Abbr `t`] >>
     qpat_assum `Abbrev (q = _)` (fn th =>
       rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_assum `Abbrev (sig = _)` (fn th =>
       rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     asm_simp_tac bool_ss [smtfp_word_div_round_def, LET_THM,
       smtfp_word_lsl_bv_exact] >>
     `w2n (n2w k : 's word) = k` by
       (`k = 0 \/ k = 1` by decide_tac >> pop_assum strip_assume_tac >>
        simp []) >>
     simp [Abbr `e`, Abbr `z`]) >>
  simp_tac bool_ss [LET_THM, pairTheory.UNCURRY] >> BETA_TAC >>
  qpat_assum `_ = smtfp_word_round _ _ _ _ _` (fn th =>
    rewrite_tac [SIMP_RULE bool_ss [pairTheory.UNCURRY] th]) >>
  qabbrev_tac `v : real = &x * 2 pow a / (&y * 2 pow b)` >>
  qabbrev_tac `u : real = &(w2n z) * 2 pow a / 2 pow (b + k + t + 3)` >>
  `0 < 2 ** t` by simp [] >>
  `0 < (&y : real) /\ 0 <= v` by
    simp [REAL_LE_DIV, REAL_LE_MUL, Abbr `v`] >>
  `smtfp_round_to_odd t n (v * 2 pow (b + k + t + 3) / 2 pow (a + k))` by
    asm_simp_tac bool_ss [Abbr `v`, smtfp_div_rescale] >>
  `smt_float_round mode (sign = 1w) (if sign = 0w then v else -v) =
    (smt_float_round mode (sign = 1w) (if sign = 0w then u else -u) :
      ('t,'w) float)` by
    (qunabbrev_tac `u` >>
     qpat_x_assum `w2n z = _` SUBST1_TAC >>
     irule smtfp_round_alike_scaled >>
     asm_simp_tac bool_ss [ADD_ASSOC]) >>
  qpat_assum `smt_float_round _ _ _ = smt_float_round _ _ _`
    (fn th => rewrite_tac [th]) >>
  Cases_on `&B < w2i e`
  >- (`(n2w B : 'c word) < e` by
        (`B < M` by decide_tac >>
         `w2i (n2w B : 'c word) = &B` by
           (irule w2i_n2w_pos >> simp [Abbr `M`]) >>
         pop_assum (fn th => rewrite_tac [WORD_LTi, th]) >>
         first_assum ACCEPT_TAC) >>
      `2 pow (B + 1) <= u` by
        (`B + 1 + b + k <= a` by
           (qpat_x_assum `&B < w2i e` mp_tac >>
            asm_rewrite_tac [GSYM INT_ADD] >> intLib.ARITH_TAC) >>
         `(0 : real) < 2 pow (b + k + t + 3)` by simp [] >>
         `2 pow (B + 1) * 2 pow (b + k + t + 3) =
          (2 : real) pow (t + 3) * 2 pow (B + 1 + b + k)` by
           (rewrite_tac [GSYM REAL_POW_ADD] >> AP_TERM_TAC >>
            decide_tac) >>
         `(2 : real) pow (t + 3) <= &(w2n z)` by
           (rewrite_tac [REAL_OF_NUM_POW, REAL_OF_NUM_LE] >>
            first_assum ACCEPT_TAC) >>
         `(2 : real) pow (B + 1 + b + k) <= 2 pow a` by
           (irule REAL_POW_MONO >> simp []) >>
         simp_tac bool_ss [Abbr `u`] >>
         qpat_assum `0 < (2 : real) pow (b + k + t + 3)` (fn th =>
           rewrite_tac [MATCH_MP (SPEC_ALL REAL_LE_RDIV_EQ) th]) >>
         qpat_assum `2 pow (B + 1) * _ = _` (fn th => rewrite_tac [th]) >>
         irule REAL_LE_MUL2 >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         simp []) >>
      `words$INT_MAX (:'w) = B` by simp [Abbr `B`] >>
      `smtfp_word_round mode sign z e (ARB : 'd word) =
        smtfp_circuit_overflow mode (ARB : ('t,'w) smtfp) sign` by
        (irule smtfp_word_round_overflow >> asm_rewrite_tac []) >>
      `(smt_float_round mode (sign = 1w)
          (if sign = 0w then u else -u) : ('t,'w) float) =
        smtfp_rep (smtfp_circuit_overflow mode (ARB : ('t,'w) smtfp)
          sign)` by
        (irule smtfp_round_overflow >> asm_rewrite_tac []) >>
      asm_simp_tac bool_ss [canon_smtfp_rep, SmtFp_smtfp_rep]) >>
  `smtfp_word_round_capacity (:'t # 'w) e
      (dimindex (:'s) - 1 - LOG2 (w2n z))` by
    (simp_tac bool_ss [smtfp_word_round_capacity_def] >>
     `dimindex (:'t) = t /\ words$INT_MAX (:'w) = B` by
       simp [Abbr `B`, Abbr `t`] >>
     asm_rewrite_tac [integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def] >>
     conj_tac >- decide_tac >>
     conj_tac >- decide_tac >>
     qpat_assum `Abbrev (M = _)` (fn th =>
       rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     `b + k + 1 <= a + B + M` by
       (qunabbrev_tac `a` >> qunabbrev_tac `b` >> decide_tac) >>
     pop_assum mp_tac >> rewrite_tac [GSYM INT_ADD, GSYM INT_LE] >>
     intLib.ARITH_TAC) >>
  `w2i e <= &B` by
    (qpat_assum `~(&B < w2i e)` (ACCEPT_TAC o REWRITE_RULE [INT_NOT_LT])) >>
  mp_tac (Q.INST [`exp_in` |-> `e`, `sig` |-> `z`, `a` |-> `a`,
    `b` |-> `b + k`, `shape` |-> `ARB : 'd word`]
    (SPEC_ALL smtfp_word_round_exact)) >>
  impl_tac
  >- (`dimindex (:'t) = t /\ words$INT_MAX (:'w) = B` by
        simp [Abbr `B`, Abbr `t`] >>
      qpat_assum `dimindex (:'t) = t` (fn th => rewrite_tac [th]) >>
      qpat_assum `words$INT_MAX (:'w) = B` (fn th => rewrite_tac [th]) >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [Abbr `u`, Abbr `t`]
QED

Theorem smtfp_div_canon_value[local]:
  float_value (canon <|Sign := s; Exponent := e; Significand := f|>) =
  if smtfp_nan_pattern e f then NaN
  else if e = UINT_MAXw then Infinity
  else Float (float_to_real <|Sign := s; Exponent := e; Significand := f|>)
Proof
  Cases_on `smtfp_nan_pattern e f` >> simp [canon_def] >>
  Cases_on `e = UINT_MAXw` >> gvs [float_value_def, smtfp_nan_pattern_def]
QED

Theorem smtfp_div_binary_round[local]:
  SND (float_round_with_flags roundTiesToEven s x) =
    smt_float_round RNE s x /\
  SND (float_round_with_flags roundTowardPositive s x) =
    smt_float_round RTP s x /\
  SND (float_round_with_flags roundTowardNegative s x) =
    smt_float_round RTN s x /\
  SND (float_round_with_flags roundTowardZero s x) =
    smt_float_round RTZ s x
Proof
  simp [float_round_with_flags_def, float_round_def, smt_float_round_def,
    smt_round_def]
QED

Theorem smtfp_div_bits_cases[local]:
  smtfp_div mode (smtfp_bits sx (ex : 'w word) (fx : 't word))
                 (smtfp_bits sy ey fy) =
    let sign = sx ?? sy in
    let xinf = (ex = UINT_MAXw) in
    let yinf = (ey = UINT_MAXw) in
    let xzero = (ex = 0w /\ fx = 0w) in
    let yzero = (ey = 0w /\ fy = 0w) in
    if smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy \/
       xinf /\ yinf \/ xzero /\ yzero then smtfp_bits 0w UINT_MAXw 1w
    else if xinf \/ yzero then smtfp_bits sign UINT_MAXw 0w
    else if yinf \/ xzero then smtfp_bits sign 0w 0w
    else SmtFp (canon (smt_float_round mode (sign = 1w) (
      float_to_real <|Sign := sx; Exponent := ex; Significand := fx|> /
      float_to_real <|Sign := sy; Exponent := ey; Significand := fy|>)))
Proof
  qabbrev_tac `x = <|Sign := sx; Exponent := ex; Significand := fx|>` >>
  qabbrev_tac `y = <|Sign := sy; Exponent := ey; Significand := fy|>` >>
  `float_value (canon x) =
    if smtfp_nan_pattern ex fx then NaN
    else if ex = UINT_MAXw then Infinity else Float (float_to_real x)` by
    simp_tac bool_ss [Abbr `x`, smtfp_div_canon_value] >>
  `float_value (canon y) =
    if smtfp_nan_pattern ey fy then NaN
    else if ey = UINT_MAXw then Infinity else Float (float_to_real y)` by
    simp_tac bool_ss [Abbr `y`, smtfp_div_canon_value] >>
  `(float_to_real x = 0 <=> ex = 0w /\ fx = 0w) /\
   (float_to_real y = 0 <=> ey = 0w /\ fy = 0w)` by
    (qunabbrev_tac `x` >> qunabbrev_tac `y` >>
     map_every wordsLib.Cases_on_word_value [`sx`, `sy`] >>
     simp [float_to_real_EQ0, float_plus_zero_def, float_minus_zero_def,
       float_negate_def, float_component_equality]) >>
  `smtfp_bits 0w (UINT_MAXw : 'w word) (1w : 't word) = smtfp_nan` by
    (irule smtfp_bits_nan >> simp []) >>
  `(sx ?? sy = 1w) <=> sx <> sy` by
    (map_every wordsLib.Cases_on_word_value [`sx`, `sy`] >> EVAL_TAC) >>
  `(-1w : word1) = 1w` by EVAL_TAC >>
  `smtfp_bits (sx ?? sy) (UINT_MAXw : 'w word) (0w : 't word) =
    SmtFp (canon (if sx = sy then float_plus_infinity (:'t # 'w)
                             else float_minus_infinity (:'t # 'w))) /\
   smtfp_bits (sx ?? sy) (0w : 'w word) (0w : 't word) =
    SmtFp (canon (if sx = sy then float_plus_zero (:'t # 'w)
                             else float_minus_zero (:'t # 'w)))` by
    (map_every wordsLib.Cases_on_word_value [`sx`, `sy`] >>
     simp [smtfp_bits_def, float_plus_zero_def, float_minus_zero_def,
       float_plus_infinity_def, float_minus_infinity_def, float_negate_def]) >>
  rewrite_tac [smtfp_div_def, smtfp_rep_bits, LET_THM] >> BETA_TAC >>
  qpat_assum `Abbrev (x = _)` (fn th =>
    rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (y = _)` (fn th =>
    rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  `!op. canon (float_some_qnan op : ('t,'w) float) =
      canon float_canon_qnan` by
    simp [canon_def, some_nan_properties] >>
  Cases_on `smtfp_nan_pattern ex fx` >>
  Cases_on `smtfp_nan_pattern ey fy` >>
  TRY (Cases_on `mode` >> Cases_on `ex = UINT_MAXw` >>
    Cases_on `ey = UINT_MAXw` >>
    asm_rewrite_tac [smt_float_div_def, to_binary_rounding_def,
      float_div_def, smtfp_nan_def] >> simp [] >> NO_TAC) >>
  `(canon x).Sign = sx /\ (canon y).Sign = sy` by
    simp [Abbr `x`, Abbr `y`, canon_def] >>
  Cases_on `ex = UINT_MAXw` >> Cases_on `ey = UINT_MAXw` >>
  Cases_on `ex = 0w /\ fx = 0w` >> Cases_on `ey = 0w /\ fy = 0w` >>
  Cases_on `mode` >>
  asm_simp_tac (srw_ss()) [smt_float_div_def, to_binary_rounding_def,
    float_div_def, smtfp_div_binary_round, smt_float_round_zero,
    smtfp_nan_def] >>
  `float_to_real x = 0` by asm_rewrite_tac [] >>
  asm_simp_tac bool_ss [smt_float_round_zero, REAL_DIV_LZERO] >>
  Cases_on `sx = sy` >> asm_rewrite_tac []
QED

Theorem smtfp_div_signed_quotient[local]:
  (0 < (y : real)) ==>
  (if (sx : word1) = 0w then 1 else -1) * (x * 2 pow ax / 2 pow (bx + t)) /
  ((if sy = 0w then 1 else -1) * (y * 2 pow ay / 2 pow (by + t))) =
  let v = x * 2 pow (ax + by) / (y * 2 pow (bx + ay)) in
    if sx ?? sy = 0w then v else -v
Proof
  strip_tac >>
  `y <> 0` by realLib.REAL_ASM_ARITH_TAC >>
  `x * 2 pow ax / 2 pow (bx + t) / (y * 2 pow ay / 2 pow (by + t)) =
    x * 2 pow (ax + by) / (y * 2 pow (bx + ay))` by
    (rewrite_tac [REAL_POW_ADD] >>
     irule (RealField.REAL_FIELD
       ``(y : real) <> 0 /\ b <> 0 /\ c <> 0 /\ d <> 0 /\ k <> 0 ==>
         (x * a / (b * k)) / (y * c / (d * k)) =
         x * (a * d) / (y * (b * c))``) >>
     simp []) >>
  map_every wordsLib.Cases_on_word_value [`sx`, `sy`] >>
  asm_simp_tac bool_ss [LET_THM, WORD_XOR_CLAUSES,
    EQT_ELIM (EVAL ``(1w : word1) <> 0w``), REAL_MUL_LID,
    GSYM REAL_NEG_MINUS1, REAL_DIV_LNEG, REAL_DIV_RNEG,
    REAL_NEG_NEG] >> BETA_TAC >> first_assum ACCEPT_TAC
QED

Theorem smtfp_word_div_exact:
  2 <= dimindex (:'w) /\ dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 3 * dimindex (:'m) + 2 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * (INT_MAX (:'w) + dimindex (:'t)) <= 2 ** (dimindex (:'c) - 1) /\
  dimindex (:'w) + 2 <= dimindex (:'c) ==>
  smtfp_word_div mode sx (ex : 'w word) (fx : 't word) sy ey fy
    (:'m # 'p # 's # 'd # 'c) =
  smtfp_div mode (smtfp_bits sx ex fx) (smtfp_bits sy ey fy)
Proof
  strip_tac >>
  rewrite_tac [smtfp_word_div_def, smtfp_word_div_fields_def,
    smtfp_div_bits_cases, LET_THM] >> BETA_TAC >>
  Cases_on `smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy \/
             ex = UINT_MAXw /\ ey = UINT_MAXw \/
             (ex = 0w /\ fx = 0w) /\ (ey = 0w /\ fy = 0w)` >>
  asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF] >> BETA_TAC >>
  Cases_on `ex = UINT_MAXw \/ ey = 0w /\ fy = 0w` >>
  asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF] >> BETA_TAC >>
  Cases_on `ey = UINT_MAXw \/ ex = 0w /\ fx = 0w` >>
  asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF] >> BETA_TAC >>
  `ex <> UINT_MAXw /\ ey <> UINT_MAXw /\
   ~(ex = 0w /\ fx = 0w) /\ ~(ey = 0w /\ fy = 0w)` by metis_tac [] >>
  `?sigx expx. smtfp_word_unpack ex fx =
     (sigx : 'm word, expx : 'c word)` by metis_tac [pairTheory.PAIR] >>
  `?sigy expy. smtfp_word_unpack ey fy =
     (sigy : 'm word, expy : 'c word)` by metis_tac [pairTheory.PAIR] >>
  `2 * (words$INT_MAX (:'w) + dimindex (:'t)) <= words$INT_MIN (:'c)` by
    asm_rewrite_tac [INT_MIN_def] >>
  `words$INT_MAX (:'w) + dimindex (:'t) <= words$INT_MAX (:'c)` by
    (CONV_TAC (RAND_CONV (REWR_CONV wordsTheory.INT_MAX_def)) >>
     `0 < words$INT_MIN (:'c)` by simp [] >> decide_tac) >>
  mp_tac (Q.INST [`e` |-> `ex`, `f` |-> `fx`, `sig` |-> `sigx`,
      `exp` |-> `expx`, `s` |-> `sx`]
    (SPEC_ALL smtfp_word_unpack_exact)) >>
  impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  rename [`w2i expx = &ax - &bx`] >>
  mp_tac (Q.INST [`e` |-> `ey`, `f` |-> `fy`, `sig` |-> `sigy`,
      `exp` |-> `expy`, `s` |-> `sy`]
    (SPEC_ALL smtfp_word_unpack_exact)) >>
  impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  rename [`w2i expy = &ay - &by`] >>
  `(0 : real) < &w2n sigy` by
    (`0 < 2 ** dimindex (:'t)` by simp [] >> simp [] >> decide_tac) >>
  asm_simp_tac bool_ss [smtfp_div_signed_quotient, LET_THM] >> BETA_TAC >>
  mp_tac (Q.INST [`ax` |-> `ax`, `bx` |-> `bx`, `ay` |-> `ay`,
      `by` |-> `by`, `sign` |-> `sx ?? sy`]
    (SPEC_ALL smtfp_word_div_finite_exact)) >>
  asm_simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  Cases_on `smtfp_word_div_finite mode (sx ?? sy) (sigx,expx) (sigy,expy)
    (:'p # 's # 'd) : 'w word # 't word` >> simp []
QED
