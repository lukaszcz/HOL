(* Copyright (c) 2026 The HOL4 contributors. *)

(* The rounder of a floating-point operation as a word circuit, with the steps
   of the function [round] of Z3's [fpa2bv_converter].  An operation gives it
   the sign, a significand of [t + 5] bits read as [2 bits].[t + 3 bits], whose
   lowest bit is sticky, and a signed unbiased exponent.  It returns the
   correctly rounded float for every format and every width of the exponent
   word that can hold the intermediate values. *)
Theory smtfloatWordRound
Ancestors
  integer integer_word real binary_ieee smtfloat smtfloatReplay
  smtfloatReplayWord smtfloatReplayEncodeWord smtfloatRound words bit
  arithmetic
Libs
  wordsLib intLib realLib

val _ = intLib.deprecate_int ();

Definition smtfp_word_leading_zeros_def:
  smtfp_word_leading_zeros (sig : 's word) : 'c word =
    n2w (dimindex (:'s) - 1) - smtfp_word_priority (dimindex (:'s)) sig
End

(* Whether rounding goes away from zero, from the lowest bit of the kept
   significand, the round bit and the sticky bit. *)
Definition smtfp_word_round_increment_def:
  smtfp_word_round_increment mode (sign : word1) last round sticky <=>
    case mode of
      RNE => round /\ (last \/ sticky)
    | RNA => round
    | RTP => sign = 0w /\ (round \/ sticky)
    | RTN => sign = 1w /\ (round \/ sticky)
    | RTZ => F
End

(* The steps of Z3's [round], in its order:

     ovf1     the exponent is too large before rounding
     lz       the leading zeros of the significand
     tiny     the normalised exponent is below the least one
     sigma    the normalisation shift
     shifted  the significand, extended by as many zero bits, shifted by
              [sigma]; to the right by at most [t + 3] bits
     kept     the upper [t + 3] bits, with the other bits in the sticky bit
     inc      the rounding decision
     sum      the upper [t + 1] bits of [kept] plus [inc]
     carry    a carry out of [sum], which shifts it by one bit and increments
              the exponent
     ovf2     the carry gives the biased exponent of an infinity

   followed by the choice between overflow, a subnormal result and a normal
   one.  [shape] only gives the width of the extended significand. *)
Definition smtfp_word_round_fields_def:
  smtfp_word_round_fields mode (sign : word1) (sig : 's word)
      (exp_in : 'c word) (shape : 'd word) : 'w word # 't word =
    let emax = n2w (INT_MAX (:'w)) : 'c word in
    let emin = 1w - emax in
    let ovf1 = (emax < exp_in \/ exp_in = emax /\ word_msb sig) in
    let lz = smtfp_word_leading_zeros sig : 'c word in
    let tiny = (exp_in + 1w - lz - emin < 0w) in
    let sigma = if tiny then exp_in - emin + 1w else lz in
    let cap = n2w (dimindex (:'t) + 3) : 'c word in
    let extended = (w2w sig : 'd word) << dimindex (:'s) in
    let shifted =
      if sigma < 0w then
        smtfp_word_lsr_bv extended (if -sigma <=+ cap then -sigma else cap)
      else smtfp_word_lsl_bv extended sigma in
    let kept =
      shifted >>> (dimindex (:'s) + 2) ||
      (if (dimindex (:'s) + 1 -- 0) shifted = 0w then 0w else 1w) in
    let inc =
      smtfp_word_round_increment mode sign (word_bit 2 kept)
        (word_bit 1 kept) (word_bit 0 kept) in
    let sum = (kept >>> 2) + (if inc then 1w else 0w) in
    let carry = word_bit (dimindex (:'t) + 1) sum in
    let significand = if carry then sum >>> 1 else sum in
    let exponent = if tiny then emin else exp_in + 1w - lz in
    let rounded_exponent = if carry then exponent + 1w else exponent in
    let biased = (w2w rounded_exponent : 'w word) + n2w (INT_MAX (:'w)) in
    let ovf2 = (carry /\ biased = UINT_MAXw) in
      if ovf1 \/ ovf2 then
        smtfp_word_overflow_fields mode sign (ARB : ('t,'w) smtfp)
      else if ~word_bit (dimindex (:'t)) significand then
        (0w, w2w significand)
      else (biased, w2w significand)
End

Definition smtfp_word_round_def:
  smtfp_word_round mode (sign : word1) (sig : 's word) (exp_in : 'c word)
      (shape : 'd word) : ('t,'w) smtfp =
    let (exponent, fraction) =
      smtfp_word_round_fields mode sign sig exp_in shape in
      smtfp_bits sign (exponent : 'w word) (fraction : 't word)
End

(* The signed range of [:'c] holds the largest exponent, the largest right
   shift, the leading zeros and the value whose sign says that the result is
   tiny; [lz] is the number of leading zeros of the significand. *)
Definition smtfp_word_round_capacity_def:
  smtfp_word_round_capacity (:'t # 'w) (exp_in : 'c word) (lz : num) <=>
    INT_MAX (:'w) <= INT_MAX (:'c) /\
    dimindex (:'t) + 3 <= INT_MAX (:'c) /\
    lz <= INT_MAX (:'c) /\
    integer_word$INT_MIN (:'c) <= w2i exp_in + &INT_MAX (:'w) - &lz /\
    w2i exp_in + &INT_MAX (:'w) - &lz <= integer_word$INT_MAX (:'c)
End

(* leading zeros *)

Theorem smtfp_word_leading_zeros_value:
  sig <> 0w ==>
  (smtfp_word_leading_zeros (sig : 's word) : 'c word) =
  n2w (dimindex (:'s) - 1 - LOG2 (w2n sig))
Proof
  strip_tac >>
  `LOG2 (w2n sig) < dimindex (:'s)` by
    (`w2n sig < dimword (:'s)` by MATCH_ACCEPT_TAC w2n_lt >>
     `0 < w2n sig` by (Cases_on `sig` >> fs []) >>
     `w2n sig <> 0` by decide_tac >>
     fs [dimword_def, bitTheory.LT_TWOEXP]) >>
  asm_simp_tac bool_ss [smtfp_word_leading_zeros_def, smtfp_word_priority] >>
  `LOG2 (w2n sig) <= dimindex (:'s) - 1` by decide_tac >>
  simp [n2w_sub]
QED

(* the shift *)

(* The shifted word with its lower [k] bits gathered into the sticky bit. *)
Theorem smtfp_word_sticky_shift[local]:
  0 < k /\ k < dimindex (:'a) ==>
  w2n ((w : 'a word) >>> k || (if (k - 1 -- 0) w = 0w then 0w else 1w)) =
  smtfp_jam (w2n w) k
Proof
  strip_tac >>
  `(k - 1 -- 0) w = 0w <=> w2n w MOD 2 ** k = 0` by
    (`(k - 1 -- 0) w = (n2w (w2n w MOD 2 ** k) : 'a word)` by
       (`MIN (k - 1) (dimindex (:'a) - 1) = k - 1 /\ SUC (k - 1) = k` by
          (simp [MIN_DEF] >> decide_tac) >>
        `(k - 1 -- 0) (n2w (w2n w) : 'a word) = n2w (w2n w MOD 2 ** k)` by
          asm_simp_tac bool_ss [word_bits_n2w, BITS_ZERO3] >>
        metis_tac [n2w_w2n]) >>
     `w2n w MOD 2 ** k < dimword (:'a)` by
       (`w2n w MOD 2 ** k <= w2n w` by simp [MOD_LESS_EQ] >>
        metis_tac [w2n_lt, LESS_EQ_LESS_TRANS]) >>
     simp []) >>
  `w2n (w >>> k) = w2n w DIV 2 ** k` by simp [w2n_lsr] >>
  Cases_on `w2n w MOD 2 ** k = 0`
  >- asm_simp_tac bool_ss [WORD_OR_CLAUSES, smtfp_jam_def, LET_THM,
       ADD_CLAUSES] >>
  `(w >>> k) || 1w =
   if ODD (w2n (w >>> k)) then w >>> k else w >>> k + 1w` by
    (`word_lsb (w >>> k) <=> ODD (w2n (w >>> k))` by
       (`word_lsb (n2w (w2n (w >>> k)) : 'a word) = ODD (w2n (w >>> k))` by
          rewrite_tac [word_lsb_n2w] >>
        metis_tac [n2w_w2n]) >>
     IF_CASES_TAC
     >- (rw [fcpTheory.CART_EQ, word_or_def, fcpTheory.FCP_BETA] >>
         Cases_on `i = 0` >> fs [word_lsb_def, word_index] >>
         fs [word_index]) >>
     `(w >>> k) && 1w = 0w` by
       (rw [fcpTheory.CART_EQ, word_and_def, fcpTheory.FCP_BETA,
          word_0, word_index] >>
        Cases_on `i = 0` >> fs [word_lsb_def, word_index]) >>
     asm_simp_tac bool_ss [WORD_ADD_OR]) >>
  `w2n w DIV 2 ** k <= w2n w DIV 2` by
    (`0 < 2 ** (k - 1) /\ 0 < 2n` by simp [] >>
     `2 * 2 ** (k - 1) = 2 ** k` by
       (`SUC (k - 1) = k` by decide_tac >> metis_tac [EXP]) >>
     `w2n w DIV 2 DIV 2 ** (k - 1) = w2n w DIV 2 ** k` by
       metis_tac [DIV_DIV_DIV_MULT] >>
     metis_tac [DIV_LESS_EQ]) >>
  `w2n w DIV 2 ** k + 1 < dimword (:'a)` by
    (`w2n w < dimword (:'a)` by MATCH_ACCEPT_TAC w2n_lt >>
     `1 < dimword (:'a)` by MATCH_ACCEPT_TAC ONE_LT_dimword >>
     `dimword (:'a) = 2 * INT_MIN (:'a)` by
       MATCH_ACCEPT_TAC dimword_IS_TWICE_INT_MIN >>
     `w2n w DIV 2 < INT_MIN (:'a)` by
       (simp_tac bool_ss [DIV_LT_X, DECIDE ``0 < 2n``] >> decide_tac) >>
     decide_tac) >>
  `w2n (w >>> k + 1w) = w2n w DIV 2 ** k + 1` by
    (`w2n (1w : 'a word) = 1` by simp [] >>
     `w2n (w >>> k) + w2n (1w : 'a word) < dimword (:'a)` by
       asm_rewrite_tac [] >>
     imp_res_tac w2n_add_2 >> asm_rewrite_tac []) >>
  Cases_on `ODD (w2n w DIV 2 ** k)` >>
  asm_simp_tac bool_ss [smtfp_jam_def, LET_THM, EVEN_ODD, ADD_CLAUSES] >>
  asm_simp_tac std_ss [smtfp_jam_def, LET_THM, EVEN_ODD]
QED

Theorem smtfp_jam_mult[local]:
  smtfp_jam (n * 2 ** k) (d + k) = smtfp_jam n d
Proof
  `0 < 2 ** k /\ 0 < 2 ** d` by simp [] >>
  `n * 2 ** k DIV (2 ** d * 2 ** k) = n DIV 2 ** d` by
    (once_rewrite_tac [MULT_COMM] >>
     asm_simp_tac bool_ss [GSYM DIV_DIV_DIV_MULT] >>
     once_rewrite_tac [MULT_COMM] >> asm_simp_tac bool_ss [MULT_DIV]) >>
  `n * 2 ** k MOD (2 ** d * 2 ** k) = n MOD 2 ** d * 2 ** k` by
    (mp_tac (Q.SPECL [`2 ** k`, `n`, `2 ** d`] MOD_COMMON_FACTOR) >>
     asm_rewrite_tac [] >> disch_then (mp_tac o SYM) >>
     simp_tac bool_ss [AC MULT_ASSOC MULT_COMM]) >>
  `n MOD 2 ** d * 2 ** k = 0 <=> n MOD 2 ** d = 0` by
    (rewrite_tac [MULT_EQ_0, EXP_EQ_0] >> simp []) >>
  simp_tac bool_ss [smtfp_jam_def, LET_THM] >> BETA_TAC >>
  asm_rewrite_tac [EXP_ADD]
QED

Theorem smtfp_jam_small[local]:
  0 < n /\ n < 2 ** d ==> smtfp_jam n d = 1
Proof
  strip_tac >>
  simp [smtfp_jam_def, LESS_DIV_EQ_ZERO]
QED

(* The kept significand for the shift [u - d]: the extended significand
   shifted left by [u] or right by [d]. *)
Theorem smtfp_word_round_shift[local]:
  dimindex (:'d) = 2 * dimindex (:'s) /\ dimindex (:'s) = t + 5 /\
  sig <> 0w /\ (u = 0 \/ d = 0) /\
  w2n (sig : 's word) * 2 ** u < 2 ** dimindex (:'s) /\
  u <= INT_MAX (:'c) /\ d <= INT_MIN (:'c) /\ t + 3 <= INT_MAX (:'c) /\
  sigma = (i2w (&u - &d) : 'c word) /\ cap = (n2w (t + 3) : 'c word) /\
  extended = (w2w sig : 'd word) << dimindex (:'s) /\
  shifted =
    (if sigma < 0w then
       smtfp_word_lsr_bv extended (if -sigma <=+ cap then -sigma else cap)
     else smtfp_word_lsl_bv extended sigma) ==>
  w2n (shifted >>> (dimindex (:'s) + 2) ||
       (if (dimindex (:'s) + 1 -- 0) shifted = 0w then 0w else 1w)) =
  smtfp_jam (w2n sig * 2 ** u) (d + 2)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `n = w2n sig` >>
  `n < 2 ** dimindex (:'s)` by
    (simp [Abbr `n`, GSYM dimword_def, w2n_lt]) >>
  `w2n extended = n * 2 ** dimindex (:'s)` by
    (`extended = (n2w (n * 2 ** dimindex (:'s)) : 'd word)` by
       (qpat_x_assum `extended = _` (fn th => rewrite_tac [th]) >>
        simp [w2w_def, WORD_MUL_LSL, word_mul_n2w, Abbr `n`]) >>
     `n * 2 ** dimindex (:'s) < dimword (:'d)` by
       (`dimword (:'d) = 2 ** dimindex (:'s) * 2 ** dimindex (:'s)` by
          simp [dimword_def, GSYM EXP_ADD] >>
        qpat_x_assum `dimword (:'d) = _` (fn th => rewrite_tac [th]) >>
        rewrite_tac [EXP_2, LT_MULT_RCANCEL, ZERO_LT_EXP] >>
        conj_tac >- simp [] >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `extended = n2w _` (fn th =>
       rewrite_tac [th, w2n_n2w]) >>
     MATCH_MP_TAC LESS_MOD >> first_assum ACCEPT_TAC) >>
  `0 < INT_MIN (:'c) /\ dimword (:'c) = 2 * INT_MIN (:'c) /\
   words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1` by
    rewrite_tac [ZERO_LT_INT_MIN, dimword_IS_TWICE_INT_MIN,
      wordsTheory.INT_MAX_def] >>
  `integer_word$INT_MIN (:'c) <= &u - &d /\
   &u - &d <= integer_word$INT_MAX (:'c)` by
    (rewrite_tac [integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def] >>
     rpt (qpat_x_assum `_ <= INT_MAX (:'c)` mp_tac) >>
     rpt (qpat_x_assum `_ <= INT_MIN (:'c)` mp_tac) >>
     qpat_x_assum `words$INT_MAX (:'c) = _` (fn th => rewrite_tac [th]) >>
     qpat_x_assum `0 < INT_MIN (:'c)` mp_tac >> intLib.ARITH_TAC) >>
  `w2i sigma = &u - &d` by
    (qpat_x_assum `sigma = _` (fn th => rewrite_tac [th]) >>
     MATCH_MP_TAC integer_wordTheory.w2i_i2w >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `sigma < 0w <=> d <> 0` by
    (rewrite_tac [GSYM integer_wordTheory.w2i_lt_0] >>
     qpat_x_assum `w2i sigma = _` (fn th => rewrite_tac [th]) >>
     qpat_x_assum `u = 0 \/ d = 0` mp_tac >> intLib.ARITH_TAC) >>
  Cases_on `d = 0`
  >- (`sigma = n2w u` by simp [i2w_pos] >>
      `w2n sigma = u` by simp [] >>
      `n * 2 ** u * 2 ** dimindex (:'s) < dimword (:'d)` by
        (`dimword (:'d) = 2 ** dimindex (:'s) * 2 ** dimindex (:'s)` by
           simp [dimword_def, GSYM EXP_ADD] >>
         qpat_x_assum `dimword (:'d) = _` (fn th => rewrite_tac [th]) >>
        rewrite_tac [EXP_2, LT_MULT_RCANCEL, ZERO_LT_EXP] >> simp []) >>
      `w2n shifted = n * 2 ** u * 2 ** dimindex (:'s)` by
        (`shifted = (n2w (n * 2 ** u * 2 ** dimindex (:'s)) : 'd word)` by
           (`~(sigma < 0w)` by
              (qpat_x_assum `sigma < 0w <=> d <> 0` (fn th =>
                 rewrite_tac [th]) >>
               qpat_x_assum `d = 0` mp_tac >> decide_tac) >>
            `shifted = extended << u` by
              (qpat_x_assum `shifted = _` (fn th => rewrite_tac [th]) >>
               qpat_x_assum `~(sigma < 0w)` (fn th => rewrite_tac [th]) >>
               rewrite_tac [smtfp_word_lsl_bv_exact] >>
               qpat_x_assum `w2n sigma = u` (fn th => rewrite_tac [th])) >>
            `extended = n2w (n * 2 ** dimindex (:'s))` by
              (qpat_x_assum `w2n extended = _` (fn th =>
                 rewrite_tac [GSYM th, n2w_w2n])) >>
            qpat_x_assum `shifted = extended << u` (fn th =>
              rewrite_tac [th]) >>
            qpat_x_assum `extended = n2w _` (fn th => rewrite_tac [th]) >>
            rewrite_tac [WORD_MUL_LSL, word_mul_n2w] >>
            AP_TERM_TAC >> CONV_TAC (AC_CONV (MULT_ASSOC, MULT_COMM))) >>
         qpat_x_assum `shifted = n2w _` (fn th =>
           rewrite_tac [th, w2n_n2w]) >>
         MATCH_MP_TAC LESS_MOD >> first_assum ACCEPT_TAC) >>
      `0 < dimindex (:'s) + 2 /\ dimindex (:'s) + 2 < dimindex (:'d) /\
       dimindex (:'s) + 2 - 1 = dimindex (:'s) + 1` by decide_tac >>
      `w2n (shifted >>> (dimindex (:'s) + 2) ||
            (if (dimindex (:'s) + 1 -- 0) shifted = 0w then 0w else 1w)) =
       smtfp_jam (w2n shifted) (dimindex (:'s) + 2)` by
        (qpat_x_assum `_ - 1 = _` (fn th => rewrite_tac [GSYM th]) >>
         MATCH_MP_TAC smtfp_word_sticky_shift >>
         conj_tac >> first_assum ACCEPT_TAC) >>
      `dimindex (:'s) + 2 = 2 + dimindex (:'s)` by decide_tac >>
      qpat_x_assum `w2n (_ >>> _ || _) = _` (fn th => rewrite_tac [th]) >>
      qpat_x_assum `w2n shifted = _` (fn th => rewrite_tac [th]) >>
      qpat_x_assum `_ + 2 = 2 + _` (fn th => once_rewrite_tac [th]) >>
      simp_tac bool_ss [smtfp_jam_mult, ADD_CLAUSES] >>
      qpat_x_assum `d = 0` (fn th => rewrite_tac [th, ADD_CLAUSES])) >>
  `u = 0` by
    (qpat_x_assum `u = 0 \/ d = 0` mp_tac >> decide_tac) >>
  `sigma = -(n2w d)` by
    (`(&u : int) - &d = -&d` by
       (qpat_x_assum `u = 0` (fn th => rewrite_tac [th]) >>
        intLib.ARITH_TAC) >>
     asm_rewrite_tac [] >> rw [integer_wordTheory.i2w_def] >> gs []) >>
  `t + 3 < dimword (:'c) /\ d < dimword (:'c)` by decide_tac >>
  qabbrev_tac `a = MIN d (t + 3)` >>
  `shifted = extended >>> a` by
    (`(if -sigma <=+ cap then -sigma else cap) = (n2w a : 'c word)` by
       (`-sigma = (n2w d : 'c word)` by
          (qpat_x_assum `sigma = -(n2w d)` (fn th => rewrite_tac [th]) >>
           rewrite_tac [WORD_NEG_NEG]) >>
        asm_simp_tac bool_ss [WORD_LS, w2n_n2w, LESS_MOD] >>
        rw [Abbr `a`, MIN_DEF]) >>
     `w2n (n2w a : 'c word) = a` by
       (`a < dimword (:'c)` by (simp [Abbr `a`] >> decide_tac) >>
        simp []) >>
     qpat_x_assum `shifted = _` (fn th => rewrite_tac [th]) >>
     qpat_x_assum `sigma < 0w <=> d <> 0` (fn th => rewrite_tac [th]) >>
     qpat_x_assum `_ = (n2w a : 'c word)` (fn th =>
       qpat_x_assum `w2n (n2w a) = a` (fn th' =>
         qpat_x_assum `d <> 0` (fn d0 =>
           rewrite_tac [d0, th, smtfp_word_lsr_bv_exact, th'])))) >>
  `a <= dimindex (:'s)` by (simp [Abbr `a`] >> decide_tac) >>
  `w2n shifted = n * 2 ** (dimindex (:'s) - a)` by
    (`2 ** dimindex (:'s) = 2 ** (dimindex (:'s) - a) * 2 ** a` by
       simp [GSYM EXP_ADD] >>
     `0 < 2 ** a` by simp [] >>
     qpat_x_assum `shifted = _` (fn th => rewrite_tac [th]) >>
     rewrite_tac [w2n_lsr] >>
     qpat_x_assum `w2n extended = _` (fn th => rewrite_tac [th]) >>
     qpat_x_assum `2 ** dimindex (:'s) = _` (fn th => rewrite_tac [th]) >>
     rewrite_tac [MULT_ASSOC] >> MATCH_MP_TAC MULT_DIV >>
     first_assum ACCEPT_TAC) >>
  `0 < dimindex (:'s) + 2 /\ dimindex (:'s) + 2 < dimindex (:'d) /\
   dimindex (:'s) + 2 - 1 = dimindex (:'s) + 1` by decide_tac >>
  `w2n (shifted >>> (dimindex (:'s) + 2) ||
        (if (dimindex (:'s) + 1 -- 0) shifted = 0w then 0w else 1w)) =
   smtfp_jam (w2n shifted) (dimindex (:'s) + 2)` by
    (qpat_x_assum `_ - 1 = _` (fn th => rewrite_tac [GSYM th]) >>
     MATCH_MP_TAC smtfp_word_sticky_shift >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `dimindex (:'s) + 2 = (a + 2) + (dimindex (:'s) - a)` by decide_tac >>
  qpat_x_assum `w2n (_ >>> _ || _) = _` (fn th => rewrite_tac [th]) >>
  qpat_x_assum `w2n shifted = _` (fn th => rewrite_tac [th]) >>
  qpat_x_assum `_ + 2 = _ + 2 + _` (fn th => once_rewrite_tac [th]) >>
  `n * 2 ** u = n` by
    (qpat_x_assum `u = 0` (fn th => rewrite_tac [th, EXP, MULT_CLAUSES])) >>
  qpat_x_assum `n * 2 ** u = n` (fn th => rewrite_tac [th]) >>
  simp_tac bool_ss [smtfp_jam_mult] >>
  Cases_on `d <= t + 3`
  >- (`a = d` by simp [Abbr `a`, MIN_DEF] >>
      qpat_x_assum `a = d` (fn th => rewrite_tac [th])) >>
  `a + 2 = dimindex (:'s)` by (simp [Abbr `a`, MIN_DEF] >> decide_tac) >>
  `0 < n` by (Cases_on `sig` >> fs [Abbr `n`]) >>
  `n < 2 ** (d + 2)` by
    (`2 ** dimindex (:'s) <= 2 ** (d + 2)` by
       (simp [EXP_BASE_LE_MONO] >> decide_tac) >>
     decide_tac) >>
  qpat_x_assum `a + 2 = _` (fn th => rewrite_tac [th]) >>
  `smtfp_jam n (dimindex (:'s)) = 1 /\ smtfp_jam n (d + 2) = 1` by
    (conj_tac >> MATCH_MP_TAC smtfp_jam_small >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac []
QED

(* rounding *)

Theorem smtfp_word_round_sum[local]:
  3 <= dimindex (:'d) /\ w2n (kept : 'd word) + 1 < dimword (:'d) ==>
  w2n ((kept >>> 2) +
       (if smtfp_word_round_increment mode sign (word_bit 2 kept)
             (word_bit 1 kept) (word_bit 0 kept) then 1w else 0w)) =
  smtfp_circuit_round mode sign (w2n kept DIV 4) (w2n kept MOD 4) 4
Proof
  strip_tac >>
  qabbrev_tac `f = w2n kept` >>
  `kept = n2w f` by simp [Abbr `f`] >>
  `word_bit 0 kept = BIT 0 f /\ word_bit 1 kept = BIT 1 f /\
   word_bit 2 kept = BIT 2 f` by
    (asm_simp_tac bool_ss [word_bit_n2w] >> rpt conj_tac >>
     `0 <= dimindex (:'d) - 1 /\ 1 <= dimindex (:'d) - 1 /\
      2 <= dimindex (:'d) - 1` by decide_tac >>
     asm_rewrite_tac []) >>
  `smtfp_word_round_increment mode sign (BIT 2 f) (BIT 1 f) (BIT 0 f) <=>
   smtfp_circuit_round_up mode sign (f DIV 4) (f MOD 4) 4` by
    (`BIT 0 f = ODD (f MOD 4) /\ BIT 1 f = (2 <= f MOD 4) /\
      BIT 2 f = ODD (f DIV 4)` by
       (simp_tac std_ss [BIT_def, BITS_THM, ODD_MOD2_LEM] >>
        intLib.ARITH_TAC) >>
     `f MOD 4 < 4` by simp [] >>
     `f MOD 4 = 0 \/ f MOD 4 = 1 \/ f MOD 4 = 2 \/ f MOD 4 = 3` by
       decide_tac >>
     Cases_on `mode` >>
     asm_simp_tac bool_ss [smtfp_word_round_increment_def,
       smtfp_circuit_round_up_def, TypeBase.case_def_of ``:smt_rounding``] >>
     EVAL_TAC) >>
  `w2n (kept >>> 2) = f DIV 4` by
    (rewrite_tac [w2n_lsr] >> simp_tac arith_ss [Abbr `f`]) >>
  `f DIV 4 + 1 < dimword (:'d)` by
    (`f DIV 4 <= f` by simp [DIV_LESS_EQ] >> decide_tac) >>
  `w2n (kept >>> 2 + 1w) = f DIV 4 + 1` by
    (`w2n (1w : 'd word) = 1` by simp [] >>
     `w2n (kept >>> 2) + w2n (1w : 'd word) < dimword (:'d)` by
       asm_rewrite_tac [] >>
     imp_res_tac w2n_add_2 >> asm_rewrite_tac []) >>
  qpat_x_assum `_ <=> smtfp_circuit_round_up _ _ _ _ _` mp_tac >>
  qpat_x_assum `word_bit 0 kept = _` (fn th => rewrite_tac [th]) >>
  qpat_x_assum `word_bit 1 kept = _` (fn th => rewrite_tac [th]) >>
  qpat_x_assum `word_bit 2 kept = _` (fn th => rewrite_tac [th]) >>
  disch_then (fn th => rewrite_tac [th, smtfp_circuit_round_def]) >>
  qpat_x_assum `kept = n2w f` kall_tac >>
  IF_CASES_TAC >> asm_rewrite_tac [WORD_ADD_0, ADD_0]
QED

Theorem smtfp_circuit_round_scale[local]:
  0 < c ==>
  smtfp_circuit_round mode sign q r d =
  smtfp_circuit_round mode sign q (c * r) (c * d)
Proof
  strip_tac >>
  `2 * (c * r) = c * (2 * r)` by simp [] >>
  Cases_on `mode` >>
  asm_simp_tac bool_ss [smtfp_circuit_round_def,
    smtfp_circuit_round_up_def, TypeBase.case_def_of ``:smt_rounding``] >>
  simp []
QED

(* The scaled encoder rounds the same quotient, if its exponent [e] and
   divisor give the shift of the circuit. *)
Theorem smtfp_word_round_quotient[local]:
  off + e + u = scale + m ==>
  smtfp_mul_quotient off e scale n = n * 2 ** u DIV 2 ** m /\
  smtfp_circuit_round mode sign (smtfp_mul_quotient off e scale n)
    (smtfp_mul_remainder off e scale n) (smtfp_mul_divisor off e scale) =
  smtfp_circuit_round mode sign (n * 2 ** u DIV 2 ** m)
    (n * 2 ** u MOD 2 ** m) (2 ** m)
Proof
  strip_tac >>
  simp_tac bool_ss [smtfp_mul_quotient_def, smtfp_mul_remainder_def,
    smtfp_mul_divisor_def, smtfp_mul_shift_right_def] >>
  Cases_on `off + e <= scale` >> asm_simp_tac bool_ss []
  >- (`u = (scale - (off + e)) + m` by decide_tac >>
      `n * 2 ** u = (n * 2 ** (scale - (off + e))) * 2 ** m` by
        (qpat_x_assum `u = _` (fn th => CONV_TAC (LAND_CONV
           (RAND_CONV (RAND_CONV (REWR_CONV th))))) >>
         simp [EXP_ADD]) >>
      `0 < 2 ** m` by simp [] >>
      asm_simp_tac bool_ss [MULT_DIV, MOD_EQ_0, smtfp_circuit_round_exact]) >>
  qabbrev_tac `k = off + e - scale` >>
  `m = k + u` by (fs [Abbr `k`] >> decide_tac) >>
  `0 < 2 ** k /\ 0 < 2 ** u` by simp [] >>
  `2 ** (k + u) = 2 ** u * 2 ** k` by
    simp [EXP_ADD] >>
  `n * 2 ** u DIV (2 ** u * 2 ** k) = n DIV 2 ** k` by
    (asm_simp_tac bool_ss [GSYM DIV_DIV_DIV_MULT, MULT_DIV]) >>
  `n * 2 ** u MOD (2 ** u * 2 ** k) = 2 ** u * (n MOD 2 ** k)` by
    (mp_tac (Q.SPECL [`2 ** u`, `n`, `2 ** k`] MOD_COMMON_FACTOR) >>
     asm_rewrite_tac [] >> disch_then (mp_tac o SYM) >>
     simp_tac bool_ss [AC MULT_ASSOC MULT_COMM]) >>
  `2 ** m = 2 ** u * 2 ** k` by simp [EXP_ADD] >>
  `n * 2 ** u DIV 2 ** m = n DIV 2 ** k /\
   n * 2 ** u MOD 2 ** m = 2 ** u * (n MOD 2 ** k)` by
    (qpat_x_assum `2 ** m = _` (fn th => PURE_REWRITE_TAC [th]) >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  asm_simp_tac bool_ss [] >>
  MATCH_MP_TAC smtfp_circuit_round_scale >> first_assum ACCEPT_TAC
QED

(* words as integers *)

Theorem smtfp_i2w_sub[local]:
  (i2w i : 'a word) - i2w j = i2w (i - j)
Proof
  rewrite_tac [word_sub_def, WORD_NEG_MUL, MULT_MINUS_ONE, word_i2w_add,
    int_sub]
QED

Theorem smtfp_i2w_lt_0[local]:
  integer_word$INT_MIN (:'a) <= i /\ i <= integer_word$INT_MAX (:'a) ==>
  ((i2w i : 'a word) < 0w <=> i < 0)
Proof
  strip_tac >> rewrite_tac [GSYM w2i_lt_0] >> simp [w2i_i2w]
QED

(* the encoder on a number whose exponent is too large before rounding *)
Theorem smtfp_scaled_encode_too_large[local]:
  1 <= B /\ dimword (:'w) - 2 = 2 * B /\
  &off - &scale = 3 - &B - (E0 : int) /\ n < 2 ** (dimindex (:'t) + 5) /\
  (&B < E0 /\ 2 ** (dimindex (:'t) + 3) <= n \/
   E0 = &B /\ 2 ** (dimindex (:'t) + 4) <= n) ==>
  smtfp_scaled_encode mode (format : ('t,'w) smtfp) sign off scale n =
  smtfp_circuit_overflow mode format sign
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `t = dimindex (:'t)` >>
  `0 < 2 ** (t + 3) /\ 2 ** (t + 3) <= 2 ** (t + 4)` by
    simp [EXP_BASE_LE_MONO] >>
  `&B <= E0 /\ 2 ** (t + 3) <= n` by
    (qpat_x_assum `_ \/ _` strip_assume_tac
     >- (conj_tac
         >- (MATCH_MP_TAC integerTheory.INT_LT_IMP_LE >>
             first_assum ACCEPT_TAC) >>
         first_assum ACCEPT_TAC) >>
     conj_tac
     >- (qpat_x_assum `E0 = &B` (fn th =>
           rewrite_tac [th, integerTheory.INT_LE_REFL])) >>
     MATCH_MP_TAC LESS_EQ_TRANS >> qexists_tac `2 ** (t + 4)` >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  `0 < n` by decide_tac >>
  `t + 3 <= LOG2 n` by
    (`LOG2 (2 ** (t + 3)) <= LOG2 n` by
       (irule bitTheory.LOG2_LE_MONO >> simp []) >>
     fs [bitTheory.LOG2_TWOEXP]) >>
  `smtfp_mul_encoded_exponent (2 * B) t off scale n = 2 * B` by
    (simp [smtfp_mul_encoded_exponent_def, smtfp_mul_wanted_exponent_def,
       MIN_DEF, MAX_DEF] >>
     `2 * B <= LOG2 n + scale - off - t` by
       (rpt (qpat_x_assum `_ <= E0` mp_tac) >>
        rpt (qpat_x_assum `&off - &scale = _` mp_tac) >>
        rpt (qpat_x_assum `t + 3 <= LOG2 n` mp_tac) >>
        intLib.ARITH_TAC) >>
     rw [] >> decide_tac) >>
  `2 ** (t + 1) <= smtfp_mul_quotient off (2 * B) scale n` by
    (simp_tac bool_ss [smtfp_mul_quotient_def] >> IF_CASES_TAC
     >- (`2 ** (t + 1) <= 2 ** (t + 3)` by simp [EXP_BASE_LE_MONO] >>
         `n <= n * 2 ** (scale - (off + 2 * B))` by simp [] >>
         decide_tac) >>
     `2 ** (t + 1) * 2 ** (off + 2 * B - scale) <= n` by
       (rewrite_tac [GSYM EXP_ADD] >>
        qpat_x_assum `_ \/ _` strip_assume_tac
        >- (`t + 1 + (off + 2 * B - scale) <= t + 3` by
              (rpt (qpat_x_assum `&B < E0` mp_tac) >>
               rpt (qpat_x_assum `&off - &scale = _` mp_tac) >>
               intLib.ARITH_TAC) >>
            MATCH_MP_TAC LESS_EQ_TRANS >> qexists_tac `2 ** (t + 3)` >>
            conj_tac >- simp [EXP_BASE_LE_MONO] >>
            first_assum ACCEPT_TAC) >>
        `t + 1 + (off + 2 * B - scale) <= t + 4` by
          (rpt (qpat_x_assum `E0 = &B` mp_tac) >>
           rpt (qpat_x_assum `&off - &scale = _` mp_tac) >>
           intLib.ARITH_TAC) >>
        MATCH_MP_TAC LESS_EQ_TRANS >> qexists_tac `2 ** (t + 4)` >>
        conj_tac >- simp [EXP_BASE_LE_MONO] >>
        first_assum ACCEPT_TAC) >>
     `0 < 2 ** (off + 2 * B - scale)` by simp [] >>
     asm_simp_tac bool_ss [smtfp_mul_divisor_def, smtfp_mul_shift_right_def,
       X_LE_DIV]) >>
  `2 ** (t + 1) <=
   smtfp_circuit_round mode sign (smtfp_mul_quotient off (2 * B) scale n)
     (smtfp_mul_remainder off (2 * B) scale n)
     (smtfp_mul_divisor off (2 * B) scale)` by
    (simp_tac bool_ss [smtfp_circuit_round_def] >> decide_tac) >>
  `n <> 0 /\ 2 * B <> 0` by decide_tac >>
  asm_simp_tac bool_ss [smtfp_scaled_encode_def, LET_THM] >> BETA_TAC >>
  asm_simp_tac bool_ss [] >>
  irule smtfp_circuit_pack_overflow >>
  asm_simp_tac arith_ss []
QED

(* packing the rounded significand, held in a word, gives the fields of
   [smtfp_circuit_pack] *)
Theorem smtfp_word_round_pack[local]:
  dimindex (:'t) + 2 <= dimindex (:'d) /\
  dimindex (:'w) <= dimindex (:'c) /\ INT_MAX (:'w) = B /\ 0 < B /\
  dimword (:'w) = 2 * B + 2 /\
  w2n (acc : 'd word) <= 2 ** (dimindex (:'t) + 1) /\ E <= 2 * B /\
  x = (i2w (&E - &B) : 'c word) /\
  carry = word_bit (dimindex (:'t) + 1) acc /\
  significand = (if carry then acc >>> 1 else acc) /\
  biased = (w2w (if carry then x + 1w else x) : 'w word) + n2w B /\
  (if carry /\ biased = UINT_MAXw then
     smtfp_word_overflow_fields mode sign (format : ('t,'w) smtfp)
   else if ~word_bit (dimindex (:'t)) significand then
     (0w, w2w significand)
   else (biased, w2w significand)) =
  (exponent : 'w word, fraction : 't word) ==>
  smtfp_bits sign exponent fraction =
  smtfp_circuit_pack mode format sign (2 * B) (dimindex (:'t)) E (w2n acc)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `R = w2n acc` >>
  `!k. (w2w (i2w (&k - &B) : 'c word) : 'w word) + n2w B = n2w k` by
    (gen_tac >> `(n2w B : 'w word) = i2w (&B)` by rewrite_tac [i2w_pos] >>
     asm_simp_tac bool_ss [integer_wordTheory.w2w_i2w,
       integer_wordTheory.word_i2w_add] >>
     `&k - &B + &B = (&k : int)` by intLib.ARITH_TAC >>
     asm_rewrite_tac [i2w_pos]) >>
  `(x + 1w : 'c word) = i2w (&(E + 1) - &B)` by
    (`(1w : 'c word) = i2w 1` by rewrite_tac [i2w_pos] >>
     `&E - &B + 1 = (&(E + 1) - &B : int)` by intLib.ARITH_TAC >>
     qpat_x_assum `x = _` (fn th => rewrite_tac [th]) >>
     asm_rewrite_tac [integer_wordTheory.word_i2w_add]) >>
  `biased = n2w (if carry then E + 1 else E)` by
    (qpat_x_assum `biased = _` (fn th => rewrite_tac [th]) >>
     Cases_on `carry` >> rewrite_tac [] >>
     TRY (qpat_x_assum `x + 1w = _` (fn th => rewrite_tac [th])) >>
     TRY (qpat_x_assum `x = _` (fn th => rewrite_tac [th])) >>
     first_assum MATCH_ACCEPT_TAC) >>
  `t <= dimindex (:'d) - 1 /\ t + 1 <= dimindex (:'d) - 1` by decide_tac >>
  `!b. b <= dimindex (:'d) - 1 ==>
       (word_bit b acc <=> BIT b R)` by
    (rpt strip_tac >> `acc = n2w R` by simp [Abbr `R`] >>
     pop_assum (fn th => once_rewrite_tac [th]) >>
     asm_simp_tac bool_ss [word_bit_n2w]) >>
  `2 * B <> 0` by decide_tac >>
  `0 < 2 ** t /\ 2 ** (t + 1) = 2 * 2 ** t` by simp [EXP_ADD] >>
  `dimword (:'t) = 2 ** t` by simp [dimword_def, Abbr `t`] >>
  Cases_on `R = 2 ** (t + 1)`
  >- (`carry` by
        (`BIT (t + 1) R` by
           (qpat_x_assum `R = _` (fn th => rewrite_tac [th]) >>
            rewrite_tac [bitTheory.BIT_B]) >>
         `word_bit (t + 1) acc` by
           (qpat_x_assum `!b. b <= _ ==> _` (qspec_then `t + 1` mp_tac) >>
            disch_then (mp_tac o C MP (ASSUME
              ``t + 1 <= dimindex (:'d) - 1``)) >>
            disch_then (fn th => rewrite_tac [th]) >>
            first_assum ACCEPT_TAC) >>
         asm_rewrite_tac []) >>
      `w2n (acc >>> 1) = 2 ** t` by simp [w2n_lsr, Abbr `R`] >>
      `significand = acc >>> 1` by asm_rewrite_tac [] >>
      `word_bit t significand` by
        (`(acc >>> 1) = (n2w (2 ** t) : 'd word)` by
           (qpat_x_assum `w2n (acc >>> 1) = _` (fn th =>
              rewrite_tac [GSYM th, n2w_w2n])) >>
         `BIT t (2 ** t)` by rewrite_tac [bitTheory.BIT_B] >>
         asm_simp_tac bool_ss [word_bit_n2w]) >>
      `(w2w significand : 't word) = 0w` by
        (`w2n significand = dimword (:'t)` by
           (qpat_x_assum `significand = acc >>> 1` (fn th =>
              rewrite_tac [th]) >>
            qpat_x_assum `w2n (acc >>> 1) = _` (fn th => rewrite_tac [th]) >>
            qpat_x_assum `dimword (:'t) = _` (fn th => rewrite_tac [th])) >>
         rewrite_tac [w2w_def] >>
         qpat_x_assum `w2n significand = _` (fn th => rewrite_tac [th]) >>
         rewrite_tac [n2w_dimword]) >>
      `biased = UINT_MAXw <=> ~(E < 2 * B)` by
        (`(UINT_MAXw : 'w word) = n2w (2 * B + 1)` by
           (rewrite_tac [wordsTheory.word_T_def,
              wordsTheory.UINT_MAX_def] >>
            qpat_assum `dimword (:'w) = _` (fn th => rewrite_tac [th]) >>
            AP_TERM_TAC >> decide_tac) >>
         `E + 1 < dimword (:'w) /\ 2 * B + 1 < dimword (:'w)` by
           decide_tac >>
         `biased = n2w (E + 1)` by
           (qpat_assum `biased = n2w _` (fn th => rewrite_tac [th]) >>
            qpat_assum `carry` (fn th => rewrite_tac [th])) >>
         pop_assum (fn th => rewrite_tac [th]) >>
         qpat_assum `UINT_MAXw = _` (fn th => rewrite_tac [th]) >>
         rewrite_tac [n2w_11,
           MATCH_MP LESS_MOD (ASSUME ``E + 1 < dimword (:'w)``),
           MATCH_MP LESS_MOD (ASSUME ``2 * B + 1 < dimword (:'w)``)] >>
         decide_tac) >>
      `smtfp_circuit_pack mode format sign (2 * B) t E R =
       if E < 2 * B then smtfp_bits sign (n2w (E + 1)) 0w
       else smtfp_circuit_overflow mode format sign` by
        (qpat_x_assum `R = _` (fn th => rewrite_tac [th]) >>
         asm_simp_tac bool_ss [smtfp_circuit_pack_def,
           prim_recTheory.LESS_REFL]) >>
      qpat_x_assum `(if _ then _ else _) = (exponent,fraction)` mp_tac >>
      Cases_on `E < 2 * B`
      >- (asm_simp_tac bool_ss [pairTheory.PAIR_EQ] >>
          `biased = n2w (E + 1)` by
            (qpat_x_assum `biased = n2w _` (fn th => rewrite_tac [th]) >>
             qpat_x_assum `carry` (fn th => rewrite_tac [th])) >>
          disch_then (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
            (SUBST1_TAC o SYM)) >>
          qpat_x_assum `biased = n2w (E + 1)` (fn th => rewrite_tac [th]) >>
          qpat_x_assum `w2w significand = 0w` (fn th => rewrite_tac [th])) >>
      asm_simp_tac bool_ss [pairTheory.PAIR_EQ] >>
      disch_then (fn th =>
        mp_tac (INST_TYPE [``:'e`` |-> ``:'w``]
                  smtfp_word_overflow_fields_exact) >>
        rewrite_tac [th]) >>
      simp_tac bool_ss [pairTheory.pair_case_thm]) >>
  `R < 2 ** (t + 1)` by decide_tac >>
  `~carry` by
    (`~BIT (t + 1) R` by
       (MATCH_MP_TAC NOT_BIT_GT_TWOEXP >> first_assum ACCEPT_TAC) >>
     qpat_assum `!b. b <= _ ==> _` (mp_tac o Q.SPEC `t + 1`) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (fn th =>
       qpat_assum `carry <=> _` (fn c => rewrite_tac [c, th])) >>
     first_assum ACCEPT_TAC) >>
  `significand = acc` by asm_rewrite_tac [] >>
  `(w2w significand : 't word) = n2w R` by
    (qpat_assum `significand = acc` (fn th => rewrite_tac [th]) >>
     simp_tac bool_ss [w2w_def, Abbr `R`]) >>
  `biased = n2w E` by asm_rewrite_tac [] >>
  `word_bit t significand <=> 2 ** t <= R` by
    (`word_bit t significand <=> BIT t R` by
       (qpat_assum `significand = acc` (fn th => rewrite_tac [th]) >>
        qpat_assum `!b. b <= _ ==> _` (mp_tac o Q.SPEC `t`) >>
        (impl_tac >- first_assum ACCEPT_TAC) >> simp_tac bool_ss []) >>
     pop_assum (fn th => rewrite_tac [th]) >>
     Cases_on `2 ** t <= R` >> asm_rewrite_tac []
     >- (`R = 2 ** t + (R - 2 ** t) /\ R - 2 ** t < 2 ** t` by decide_tac >>
         `(1 * 2 ** t + (R - 2 ** t)) DIV 2 ** t = 1` by
           (MATCH_MP_TAC DIV_MULT >> first_assum ACCEPT_TAC) >>
         `1 * 2 ** t + (R - 2 ** t) = R` by decide_tac >>
         `R DIV 2 ** t = 1` by
           (qpat_x_assum `_ DIV _ = 1` mp_tac >>
            pop_assum (fn th => rewrite_tac [th])) >>
         asm_simp_tac bool_ss [BIT_def, BITS_THM] >>
         simp []) >>
     MATCH_MP_TAC NOT_BIT_GT_TWOEXP >> decide_tac) >>
  `smtfp_circuit_pack mode format sign (2 * B) t E R =
   if R < 2 ** t then smtfp_bits sign 0w (n2w R)
   else smtfp_bits sign (n2w E) (n2w (R - 2 ** t))` by
    (`~(2 ** (t + 1) < R)` by decide_tac >>
     asm_simp_tac bool_ss [smtfp_circuit_pack_def]) >>
  qpat_x_assum `(if _ then _ else _) = (exponent,fraction)` mp_tac >>
  Cases_on `R < 2 ** t`
  >- (`~(2 ** t <= R)` by decide_tac >>
      asm_simp_tac bool_ss [pairTheory.PAIR_EQ] >>
      disch_then (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
        (SUBST1_TAC o SYM)) >>
      qpat_x_assum `w2w significand = n2w R` (fn th => rewrite_tac [th])) >>
  `2 ** t <= R` by decide_tac >>
  `(n2w R : 't word) = n2w (R - 2 ** t)` by
    (`R = (R - 2 ** t) + dimword (:'t)` by
       (qpat_x_assum `dimword (:'t) = _` (fn th => rewrite_tac [th]) >>
        decide_tac) >>
     pop_assum (fn th =>
       CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >>
     rewrite_tac [GSYM word_add_n2w, n2w_dimword, WORD_ADD_0]) >>
  asm_simp_tac bool_ss [pairTheory.PAIR_EQ]
QED
