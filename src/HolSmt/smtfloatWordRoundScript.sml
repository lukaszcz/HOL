(* Copyright (c) 2026 The HOL4 contributors. *)

(* The rounder of a floating-point operation as a word circuit, with the steps
   of the function [round] of Z3's [fpa2bv_converter].  An operation gives it
   the sign, a significand of [t + 5] bits read as [2 bits].[t + 3 bits], whose
   lowest bit is sticky, and a signed unbiased exponent.

   The theorems give its result for every input: the correctly rounded value of
   the significand and exponent, an overflow if the exponent is too large, and
   a zero for a zero significand.  They hold for every format and every width
   of the exponent word that can hold the intermediate values.  The theorems
   [smtfp_round_alike], [smtfp_round_alike_scaled] and [smtfp_round_alike_fine]
   say when an exact result rounds like the value of the significand. *)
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
    if sig = 0w then n2w (dimindex (:'s))
    else n2w (dimindex (:'s) - 1) - smtfp_word_priority (dimindex (:'s)) sig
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
   one.  [shape] only gives the width of the extended significand.

   Each value that is used more than once is the argument of the next stage,
   not bound by [let]: the lowering to bits unfolds these definitions one at
   a time, so that an argument is lowered once however often it is used. *)
Definition smtfp_word_round_result_def:
  smtfp_word_round_result mode (sign : word1) ovf1 ovf2
      (significand : 'd word) (biased : 'w word) : 'w word # 't word =
    if ovf1 \/ ovf2 then
      smtfp_word_overflow_fields mode sign (ARB : ('t,'w) smtfp)
    else if ~word_bit (dimindex (:'t)) significand then
      (0w, w2w significand)
    else (biased, w2w significand)
End

(* [exponent] is the unbiased exponent before the carry out of [sum]. *)
Definition smtfp_word_round_carry_def:
  smtfp_word_round_carry mode (sign : word1) ovf1 (exponent : 'c word)
      (sum : 'd word) : 'w word # 't word =
    let carry = word_bit (dimindex (:'t) + 1) sum in
    let rounded_exponent = if carry then exponent + 1w else exponent in
    let biased = (w2w rounded_exponent : 'w word) + n2w (INT_MAX (:'w)) in
      smtfp_word_round_result mode sign ovf1
        (carry /\ biased = UINT_MAXw)
        (if carry then sum >>> 1 else sum) biased
End

Definition smtfp_word_round_add_def:
  smtfp_word_round_add mode (sign : word1) ovf1 (exponent : 'c word)
      (kept : 'd word) : 'w word # 't word =
    smtfp_word_round_carry mode sign ovf1 exponent
      ((kept >>> 2) +
       (if smtfp_word_round_increment mode sign (word_bit 2 kept)
             (word_bit 1 kept) (word_bit 0 kept) then 1w else 0w))
End

(* [n] is the width of the significand before the extension. *)
Definition smtfp_word_round_sticky_def:
  smtfp_word_round_sticky mode (sign : word1) ovf1 (exponent : 'c word)
      (shifted : 'd word) (n : num) : 'w word # 't word =
    smtfp_word_round_add mode sign ovf1 exponent
      (shifted >>> (n + 2) ||
       (if (n + 1 -- 0) shifted = 0w then 0w else 1w))
End

Definition smtfp_word_round_shift_def:
  smtfp_word_round_shift mode (sign : word1) ovf1 (exponent : 'c word)
      (sigma : 'c word) (extended : 'd word) (n : num) :
      'w word # 't word =
    let cap = n2w (dimindex (:'t) + 3) : 'c word in
      smtfp_word_round_sticky mode sign ovf1 exponent
        (if sigma < 0w then
           smtfp_word_lsr_bv extended
             (if -sigma <=+ cap then -sigma else cap)
         else smtfp_word_lsl_bv extended sigma) n
End

Definition smtfp_word_round_normalise_def:
  smtfp_word_round_normalise mode (sign : word1) (sig : 's word)
      (exp_in : 'c word) (lz : 'c word) (shape : 'd word) :
      'w word # 't word =
    let emax = n2w (INT_MAX (:'w)) : 'c word in
    let emin = 1w - emax in
    let ovf1 = (emax < exp_in \/ exp_in = emax /\ word_msb sig) in
    let tiny = (exp_in - lz + 1w - emin < 0w) in
      smtfp_word_round_shift mode sign ovf1
        (if tiny then emin else exp_in - lz + 1w)
        (if tiny then exp_in - emin + 1w else lz)
        ((w2w sig : 'd word) << dimindex (:'s)) (dimindex (:'s))
End

Definition smtfp_word_round_fields_def:
  smtfp_word_round_fields mode (sign : word1) (sig : 's word)
      (exp_in : 'c word) (shape : 'd word) : 'w word # 't word =
    smtfp_word_round_normalise mode sign sig exp_in
      (smtfp_word_leading_zeros sig) shape
End

Definition smtfp_word_round_def:
  smtfp_word_round mode (sign : word1) (sig : 's word) (exp_in : 'c word)
      (shape : 'd word) : ('t,'w) smtfp =
    let (exponent, fraction) =
      smtfp_word_round_fields mode sign sig exp_in shape in
      smtfp_bits sign (exponent : 'w word) (fraction : 't word)
End

(* The signed range of [:'c] holds twice the largest exponent and the value
   [exp_in + INT_MAX (:'w) - lz] whose sign says that the result is tiny, and
   its unsigned range holds the cap of the right shift; [lz] is the number of
   leading zeros of the significand.  Without the first condition that value
   can wrap around to a negative word. *)
Definition smtfp_word_round_capacity_def:
  smtfp_word_round_capacity (:'t # 'w) (exp_in : 'c word) (lz : num) <=>
    2 * INT_MAX (:'w) <= INT_MAX (:'c) /\
    dimindex (:'t) + 3 < dimword (:'c) /\
    integer_word$INT_MIN (:'c) <= w2i exp_in + &INT_MAX (:'w) - &lz
End

(* [smtfp_word_round_fields] and its stages *)
val round_stages =
  [smtfp_word_round_fields_def, smtfp_word_round_normalise_def,
   smtfp_word_round_shift_def, smtfp_word_round_sticky_def,
   smtfp_word_round_add_def, smtfp_word_round_carry_def,
   smtfp_word_round_result_def]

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
Theorem smtfp_word_sticky_shift:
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
  u <= INT_MAX (:'c) /\ d <= INT_MIN (:'c) /\ t + 3 < dimword (:'c) /\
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

(* the encoder on a number of at least 2.0 at the largest exponent *)
Theorem smtfp_scaled_encode_too_large[local]:
  1 <= B /\ dimword (:'w) - 2 = 2 * B /\
  &off - &scale = 3 - &B - (&B : int) /\
  2 ** (dimindex (:'t) + 4) <= n ==>
  smtfp_scaled_encode mode (format : ('t,'w) smtfp) sign off scale n =
  smtfp_circuit_overflow mode format sign
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `t = dimindex (:'t)` >>
  `0 < 2 ** (t + 4)` by simp [] >>
  `0 < n` by decide_tac >>
  `t + 4 <= LOG2 n` by
    (`LOG2 (2 ** (t + 4)) <= LOG2 n` by
       (irule bitTheory.LOG2_LE_MONO >> simp []) >>
     fs [bitTheory.LOG2_TWOEXP]) >>
  `t + 1 + off + 2 * B <= LOG2 n + scale` by
    (rpt (qpat_x_assum `&off - &scale = _` mp_tac) >>
     rpt (qpat_x_assum `t + 4 <= LOG2 n` mp_tac) >>
     intLib.ARITH_TAC) >>
  `smtfp_mul_encoded_exponent (2 * B) t off scale n = 2 * B` by
    (simp [smtfp_mul_encoded_exponent_def, smtfp_mul_wanted_exponent_def,
       MIN_DEF, MAX_DEF] >>
     `2 * B <= LOG2 n + scale - off - t` by decide_tac >>
     rw [] >> decide_tac) >>
  `2 ** (t + 1) <= smtfp_mul_quotient off (2 * B) scale n` by
    (`~(smtfp_mul_quotient off (2 * B) scale n < 2 ** (t + 1))` suffices_by
       decide_tac >>
     asm_simp_tac bool_ss [smtfp_mul_quotient_lt] >> decide_tac) >>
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

Theorem smtfp_word_round_fields_scaled[local]:
  2 <= dimindex (:'w) /\ dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\ sig <> 0w /\
  smtfp_word_round_capacity (:'t # 'w) (exp_in : 'c word)
    (dimindex (:'s) - 1 - LOG2 (w2n (sig : 's word))) /\
  w2i exp_in <= &INT_MAX (:'w) /\
  &off - &scale = 3 - &INT_MAX (:'w) - w2i exp_in /\
  smtfp_word_round_fields mode sign sig exp_in (shape : 'd word) =
    (exponent : 'w word, fraction : 't word) ==>
  smtfp_bits sign exponent fraction =
  smtfp_scaled_encode mode (format : ('t,'w) smtfp) sign off scale (w2n sig)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `?t. dimindex (:'t) = t` by (qexists_tac `dimindex (:'t)` >> REFL_TAC) >>
  `?B. words$INT_MAX (:'w) = B` by
    (qexists_tac `words$INT_MAX (:'w)` >> REFL_TAC) >>
  `?E0. w2i exp_in = E0` by (qexists_tac `w2i exp_in` >> REFL_TAC) >>
  `?n. w2n sig = n` by (qexists_tac `w2n sig` >> REFL_TAC) >>
  `?lz. dimindex (:'s) - 1 - LOG2 n = lz` by
    (qexists_tac `dimindex (:'s) - 1 - LOG2 n` >> REFL_TAC) >>
  `&off - &scale = 3 - &B - E0` by
    (qpat_x_assum `&off - &scale = _` mp_tac >>
     qpat_assum `words$INT_MAX (:'w) = B` (fn th => rewrite_tac [th]) >>
     qpat_assum `w2i exp_in = E0` (fn th => rewrite_tac [th])) >>
  qpat_x_assum `_ = 3 - &words$INT_MAX (:'w) - _` kall_tac >>
  `E0 <= &B` by
    (qpat_x_assum `w2i exp_in <= _` mp_tac >>
     qpat_assum `words$INT_MAX (:'w) = B` (fn th => rewrite_tac [th]) >>
     qpat_assum `w2i exp_in = E0` (fn th => rewrite_tac [th])) >>
  `n <> 0` by (Cases_on `sig` >> fs []) >>
  `0 < n` by decide_tac >>
  `n < 2 ** (t + 5)` by
    (`n < dimword (:'s)` by metis_tac [w2n_lt] >>
     `dimword (:'s) = 2 ** (t + 5)` by simp [dimword_def] >>
     decide_tac) >>
  `LOG2 n < t + 5` by
    (`2 ** LOG2 n <= n` by
       (mp_tac (Q.SPEC `n` logrootTheory.LOG2_PROPERTY) >>
          simp [bitTheory.LOG2_def]) >>
     CCONTR_TAC >>
     `2 ** (t + 5) <= 2 ** LOG2 n` by simp [EXP_BASE_LE_MONO] >>
     decide_tac) >>
  `lz + LOG2 n = t + 4` by decide_tac >>
  `0 < words$INT_MIN (:'w) /\ dimword (:'w) = 2 * words$INT_MIN (:'w) /\
   words$INT_MAX (:'w) = words$INT_MIN (:'w) - 1` by
    rewrite_tac [ZERO_LT_INT_MIN, dimword_IS_TWICE_INT_MIN,
      wordsTheory.INT_MAX_def] >>
  `2 <= words$INT_MIN (:'w)` by
    (`2 ** 1 <= 2 ** (dimindex (:'w) - 1)` by
       (simp_tac bool_ss [EXP_BASE_LE_MONO, DECIDE ``1 < (2:num)``] >>
        decide_tac) >>
     fs [wordsTheory.INT_MIN_def]) >>
  `1 <= B /\ dimword (:'w) - 2 = 2 * B /\ dimword (:'w) = 2 * B + 2` by
    (qpat_assum `words$INT_MAX (:'w) = B` mp_tac >>
     qpat_assum `2 <= words$INT_MIN (:'w)` mp_tac >>
     qpat_assum `dimword (:'w) = _` mp_tac >>
     qpat_assum `words$INT_MAX (:'w) = _` mp_tac >> decide_tac) >>
  qpat_x_assum `smtfp_word_round_capacity _ _ _` mp_tac >>
  simp_tac bool_ss [smtfp_word_round_capacity_def] >>
  qpat_assum `w2n sig = n` (fn th => rewrite_tac [th]) >>
  qpat_assum `dimindex (:'s) - 1 - LOG2 n = lz` (fn th => rewrite_tac [th]) >>
  qpat_assum `dimindex (:'t) = t` (fn th => rewrite_tac [th]) >>
  qpat_assum `words$INT_MAX (:'w) = B` (fn th => rewrite_tac [th]) >>
  qpat_assum `w2i exp_in = E0` (fn th => rewrite_tac [th]) >>
  strip_tac >>
  `0 < words$INT_MIN (:'c) /\ dimword (:'c) = 2 * words$INT_MIN (:'c) /\
   words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1` by
    rewrite_tac [ZERO_LT_INT_MIN, dimword_IS_TWICE_INT_MIN,
      wordsTheory.INT_MAX_def] >>
  `dimindex (:'w) <= dimindex (:'c)` by
    (`words$INT_MIN (:'w) <= words$INT_MIN (:'c)` by decide_tac >>
     `2 ** (dimindex (:'w) - 1) <= 2 ** (dimindex (:'c) - 1)` by
       fs [wordsTheory.INT_MIN_def] >>
     `dimindex (:'w) - 1 <= dimindex (:'c) - 1` by
       fs [EXP_BASE_LE_MONO] >>
     `0 < dimindex (:'c)` by simp [] >> decide_tac) >>
  `integer_word$INT_MAX (:'c) = &words$INT_MAX (:'c) /\
   integer_word$INT_MIN (:'c) = -&words$INT_MIN (:'c)` by
    (rewrite_tac [integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def] >>
     qpat_x_assum `words$INT_MAX (:'c) = _` (fn th => rewrite_tac [th]) >>
     qpat_x_assum `0 < words$INT_MIN (:'c)` mp_tac >> intLib.ARITH_TAC) >>
  `integer_word$INT_MIN (:'c) <= E0 /\ E0 <= integer_word$INT_MAX (:'c)` by
    metis_tac [integer_wordTheory.w2i_le, integer_wordTheory.w2i_ge] >>
  (* the shift *)
  `?u d. ~(0 < u /\ 0 < d) /\
         &u - &d = (if E0 + &B - &lz < 0 then E0 + &B else &lz)` by
    (qspec_then `if E0 + &B - &lz < 0 then E0 + &B else &lz`
       strip_assume_tac integerTheory.INT_NUM_CASES
     >- (MAP_EVERY qexists_tac [`n'`, `0`] >> asm_rewrite_tac [] >>
         intLib.ARITH_TAC)
     >- (MAP_EVERY qexists_tac [`0`, `n'`] >> asm_rewrite_tac [] >>
         intLib.ARITH_TAC) >>
     MAP_EVERY qexists_tac [`0`, `0`] >> asm_rewrite_tac [] >>
     intLib.ARITH_TAC) >>
  `&u - &d <= (&lz : int) /\ u <= lz` by
    (rpt (qpat_x_assum `~(_ /\ _)` mp_tac) >>
     rpt (qpat_x_assum `&u - &d = _` mp_tac) >>
     COND_CASES_TAC >> pop_assum mp_tac >> intLib.ARITH_TAC) >>
  `u <= words$INT_MAX (:'c)` by
    (`(&lz : int) <= E0 + &B \/ E0 + &B - &lz < 0` by
       (qpat_x_assum `E0 <= &B` kall_tac >> intLib.ARITH_TAC) >>
     `2 * B <= words$INT_MAX (:'c)` by decide_tac >>
     rpt (qpat_x_assum `~(_ /\ _)` mp_tac) >>
     rpt (qpat_x_assum `&u - &d = _` mp_tac) >>
     qpat_x_assum `E0 <= &B` mp_tac >>
     pop_assum mp_tac >> pop_assum mp_tac >>
     COND_CASES_TAC >> pop_assum mp_tac >> intLib.ARITH_TAC) >>
  `d <= words$INT_MIN (:'c)` by
    (rpt (qpat_x_assum `~(_ /\ _)` mp_tac) >>
     rpt (qpat_x_assum `&u - &d = _` mp_tac) >>
     qpat_x_assum `integer_word$INT_MIN (:'c) <= _ + _ - _` mp_tac >>
     qpat_x_assum `integer_word$INT_MIN (:'c) = _` (fn th =>
       rewrite_tac [th]) >>
     COND_CASES_TAC >> pop_assum mp_tac >> intLib.ARITH_TAC) >>
  `n * 2 ** u < 2 ** (LOG2 n + 1 + u)` by
    (`n < 2 ** (LOG2 n + 1)` by
       (mp_tac (Q.SPEC `n` logrootTheory.LOG2_PROPERTY) >>
        simp [bitTheory.LOG2_def, ADD1]) >>
     once_rewrite_tac [EXP_ADD] >> simp []) >>
  `n * 2 ** u < 2 ** dimindex (:'s)` by
    (`2 ** (LOG2 n + 1 + u) <= 2 ** dimindex (:'s)` by
       (simp [EXP_BASE_LE_MONO] >> decide_tac) >>
     decide_tac) >>
  (* the constants as words *)
  `(n2w B : 'c word) = i2w (&B)` by rewrite_tac [i2w_pos] >>
  `(1w : 'c word) = i2w 1` by rewrite_tac [i2w_pos] >>
  `exp_in = i2w E0` by
    (qpat_x_assum `w2i exp_in = E0` (fn th =>
       rewrite_tac [GSYM th, integer_wordTheory.i2w_w2i])) >>
  `(smtfp_word_leading_zeros sig : 'c word) = i2w (&lz)` by
    (qpat_assum `sig <> 0w` (fn th =>
       rewrite_tac [MATCH_MP smtfp_word_leading_zeros_value th]) >>
     qpat_assum `w2n sig = n` (fn th => rewrite_tac [th]) >>
     qpat_assum `dimindex (:'s) - 1 - LOG2 n = lz` (fn th =>
       rewrite_tac [th, i2w_pos])) >>
  `integer_word$INT_MIN (:'c) <= &B /\ &B <= integer_word$INT_MAX (:'c)` by
    (asm_rewrite_tac [] >>
     qpat_x_assum `2 * B <= words$INT_MAX (:'c)` mp_tac >>
     qpat_x_assum `words$INT_MAX (:'c) = _` (fn th => rewrite_tac [th]) >>
     intLib.ARITH_TAC) >>
  `E0 + &B - &lz <= integer_word$INT_MAX (:'c)` by
    (`(&(2 * B) : int) <= &words$INT_MAX (:'c)` by
       asm_rewrite_tac [integerTheory.INT_LE] >>
     pop_assum mp_tac >> qpat_x_assum `E0 <= &B` mp_tac >>
     qpat_x_assum `integer_word$INT_MAX (:'c) = _` (fn th =>
       rewrite_tac [th]) >>
     intLib.ARITH_TAC) >>
  `(exp_in - smtfp_word_leading_zeros sig + 1w - (1w - n2w B) < 0w) <=>
   E0 + &B - &lz < (0 : int)` by
    (`exp_in - smtfp_word_leading_zeros sig + 1w - (1w - n2w B) =
      (i2w (E0 + &B - &lz) : 'c word)` by
       (qpat_x_assum `_ = i2w (&lz)` (fn th => rewrite_tac [th]) >>
        qpat_x_assum `exp_in = _` (fn th => once_rewrite_tac [th]) >>
        qpat_x_assum `n2w B = _` (fn th => rewrite_tac [th]) >>
        qpat_x_assum `1w = _` (fn th => once_rewrite_tac [th]) >>
        rewrite_tac [integer_wordTheory.word_i2w_add, smtfp_i2w_sub] >>
        AP_TERM_TAC >> intLib.ARITH_TAC) >>
     pop_assum (fn th => rewrite_tac [th]) >>
     MATCH_MP_TAC smtfp_i2w_lt_0 >> conj_tac >> first_assum ACCEPT_TAC) >>
  `(if E0 + &B - &lz < (0 : int) then exp_in - (1w - n2w B) + 1w
    else smtfp_word_leading_zeros sig) = (i2w (&u - &d) : 'c word)` by
    (`exp_in - (1w - n2w B) + 1w = (i2w (E0 + &B) : 'c word)` by
       (qpat_x_assum `exp_in = _` (fn th => once_rewrite_tac [th]) >>
        qpat_x_assum `n2w B = _` (fn th => rewrite_tac [th]) >>
        qpat_x_assum `1w = _` (fn th => once_rewrite_tac [th]) >>
        rewrite_tac [integer_wordTheory.word_i2w_add, smtfp_i2w_sub] >>
        AP_TERM_TAC >> intLib.ARITH_TAC) >>
     qpat_x_assum `&u - &d = _` (fn th => rewrite_tac [th]) >>
     COND_CASES_TAC >> rewrite_tac [] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `smtfp_word_round_fields _ _ _ _ _ = _` mp_tac >>
  simp_tac bool_ss (LET_THM :: round_stages) >>
  BETA_TAC >>
  qpat_x_assum `dimindex (:'t) = t` (fn th =>
    assume_tac th >> rewrite_tac [th]) >>
  qpat_x_assum `words$INT_MAX (:'w) = B` (fn th =>
    assume_tac th >> rewrite_tac [th]) >>
  qpat_x_assum `_ < 0w <=> _` (fn th => rewrite_tac [th]) >>
  qpat_x_assum `(if _ then _ else _) = i2w _` (fn th => rewrite_tac [th]) >>
  qmatch_goalsub_abbrev_tac `word_bit 0 kept` >>
  `w2n (kept : 'd word) = smtfp_jam (n * 2 ** u) (d + 2)` by
    (qunabbrev_tac `kept` >>
     qpat_x_assum `w2n sig = n` (fn th =>
       assume_tac th >> rewrite_tac [GSYM th]) >>
     MATCH_MP_TAC (GEN_ALL smtfp_word_round_shift) >>
     MAP_EVERY qexists_tac
       [`t`, `i2w (&u - &d)`, `(w2w sig : 'd word) << dimindex (:'s)`,
        `n2w (t + 3)`] >>
     rpt conj_tac >> TRY decide_tac >>
     TRY (qpat_assum `w2n sig = n` (fn th => rewrite_tac [th]) >>
          first_assum ACCEPT_TAC) >>
     asm_rewrite_tac []) >>
  `smtfp_jam (n * 2 ** u) (d + 2) <= n * 2 ** u + 1` by
    (`n * 2 ** u DIV 2 ** (d + 2) <= n * 2 ** u` by simp [DIV_LESS_EQ] >>
     simp_tac bool_ss [smtfp_jam_def, LET_THM] >> BETA_TAC >>
     COND_CASES_TAC >> decide_tac) >>
  `w2n kept + 1 < dimword (:'d) /\ 3 <= dimindex (:'d)` by
    (`2 ** 5 <= 2 ** dimindex (:'s)` by simp [EXP_BASE_LE_MONO] >>
     `dimword (:'d) = 2 ** dimindex (:'s) * 2 ** dimindex (:'s)` by
       simp [dimword_def, GSYM EXP_ADD] >>
     `2 ** dimindex (:'s) * 32 <=
      2 ** dimindex (:'s) * 2 ** dimindex (:'s)` by fs [] >>
     decide_tac) >>
  qabbrev_tac `acc : 'd word =
    (kept >>> 2) +
    (if smtfp_word_round_increment mode sign (word_bit 2 kept)
          (word_bit 1 kept) (word_bit 0 kept) then 1w else 0w)` >>
  `?R. smtfp_circuit_round mode sign (n * 2 ** u DIV 2 ** (d + 4))
         (n * 2 ** u MOD 2 ** (d + 4)) (2 ** (d + 4)) = R` by
    metis_tac [] >>
  `w2n acc = R` by
    (qunabbrev_tac `acc` >>
     `w2n ((kept >>> 2) +
           (if smtfp_word_round_increment mode sign (word_bit 2 kept)
                 (word_bit 1 kept) (word_bit 0 kept) then 1w else 0w)) =
      smtfp_circuit_round mode sign (w2n kept DIV 4) (w2n kept MOD 4) 4` by
       (MATCH_MP_TAC smtfp_word_round_sum >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     pop_assum (fn th => rewrite_tac [th]) >>
     qpat_x_assum `w2n kept = _` (fn th => rewrite_tac [th]) >>
     mp_tac (Q.INST [`k` |-> `2`, `d` |-> `d + 2`, `n` |-> `n * 2 ** u`]
       smtfloatReplayTheory.smtfp_jam_round) >>
     (impl_tac >- rewrite_tac [LESS_EQ_REFL]) >>
     `d + 2 + 2 = d + 4 /\ (2 : num) ** 2 = 4` by simp [] >>
     qpat_assum `d + 2 + 2 = d + 4` (fn th => rewrite_tac [th]) >>
     qpat_assum `_ ** _ = 4n` (fn th => rewrite_tac [th]) >>
     disch_then (fn th => rewrite_tac [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  (* the size of the rounded significand *)
  `n * 2 ** u DIV 2 ** (d + 4) < 2 ** (t + 1)` by
    (`LOG2 n + 1 + u <= t + 5 + d` by
       (rpt (qpat_x_assum `&u - &d <= _` mp_tac) >>
        rpt (qpat_x_assum `lz + LOG2 n = _` mp_tac) >>
        intLib.ARITH_TAC) >>
     `2 ** (LOG2 n + 1 + u) <= 2 ** (t + 1) * 2 ** (d + 4)` by
       (rewrite_tac [GSYM EXP_ADD] >> simp [EXP_BASE_LE_MONO]) >>
     `0 < 2 ** (d + 4)` by simp [] >>
     asm_simp_tac bool_ss [DIV_LT_X] >> decide_tac) >>
  `R <= 2 ** (t + 1)` by
    (qpat_x_assum `smtfp_circuit_round _ _ _ _ _ = R` (fn th =>
       rewrite_tac [GSYM th, smtfp_circuit_round_def]) >>
     decide_tac) >>
  (* the two cases of the exponent *)
  qmatch_goalsub_abbrev_tac `if ovf \/ _ then _ else _` >>
  `ovf <=> E0 = &B /\ 2 ** (t + 4) <= n` by
    (qunabbrev_tac `ovf` >>
     `w2i (n2w B : 'c word) = &B` by
       (qpat_x_assum `n2w B = _` (fn th => rewrite_tac [th]) >>
        MATCH_MP_TAC integer_wordTheory.w2i_i2w >>
        conj_tac >> first_assum ACCEPT_TAC) >>
     `word_msb sig <=> 2 ** (t + 4) <= n` by
       (`sig = n2w n` by
          (qpat_x_assum `w2n sig = n` (fn th =>
             rewrite_tac [GSYM th, n2w_w2n])) >>
        `words$INT_MIN (:'s) = 2 ** (t + 4) /\ n < dimword (:'s)` by
          (simp [wordsTheory.INT_MIN_def, dimword_def]) >>
        pop_assum mp_tac >> pop_assum mp_tac >>
        qpat_x_assum `sig = n2w n` (fn th => rewrite_tac [th]) >>
        simp [word_msb_n2w_numeric]) >>
     `~(&B < E0)` by
       (qpat_x_assum `E0 <= &B` mp_tac >> intLib.ARITH_TAC) >>
     asm_rewrite_tac [integer_wordTheory.WORD_LTi,
       GSYM integer_wordTheory.w2i_11]) >>
  Cases_on `ovf`
  >- (`smtfp_scaled_encode mode format sign off scale n =
       smtfp_circuit_overflow mode format sign` by
        (MATCH_MP_TAC (GEN_ALL smtfp_scaled_encode_too_large) >>
         qexists_tac `B` >>
         `2 ** (dimindex (:'t) + 4) <= n /\ E0 = &B` by
           (qpat_assum `dimindex (:'t) = t` (fn th => rewrite_tac [th]) >>
            qpat_assum `T <=> _` (strip_assume_tac o REWRITE_RULE []) >>
            conj_tac >> first_assum ACCEPT_TAC) >>
         rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
         qpat_assum `&off - &scale = _` mp_tac >>
         qpat_assum `E0 = &B` (fn th => rewrite_tac [th])) >>
      `smtfp_word_overflow_fields mode sign (ARB : ('t,'w) smtfp) =
       smtfp_word_overflow_fields mode sign (format : ('t,'w) smtfp)` by
        simp_tac bool_ss [smtfp_word_overflow_fields_def] >>
      simp_tac bool_ss [] >>
      pop_assum (fn th => rewrite_tac [th]) >>
      qpat_assum `smtfp_scaled_encode _ _ _ _ _ _ = _` (fn th =>
        rewrite_tac [th]) >>
      disch_then (fn th =>
        mp_tac (INST_TYPE [``:'e`` |-> ``:'w``]
                  smtfp_word_overflow_fields_exact) >>
        rewrite_tac [th]) >>
      simp_tac bool_ss [pairTheory.pair_case_thm]) >>
  `E0 = &B ==> 0 < lz` by
    (strip_tac >> `~(2 ** (t + 4) <= n)` by metis_tac [] >>
     `LOG2 n < t + 4` by
       (CCONTR_TAC >>
        `2 ** (t + 4) <= 2 ** LOG2 n` by simp [EXP_BASE_LE_MONO] >>
        `2 ** LOG2 n <= n` by
          (mp_tac (Q.SPEC `n` logrootTheory.LOG2_PROPERTY) >>
          simp [bitTheory.LOG2_def]) >>
        decide_tac) >>
     decide_tac) >>
  `?E. &E = (if E0 + &B - &lz < 0 then 1 else E0 + &B + 1 - &lz) /\
       1 <= E /\ E <= 2 * B` by
    (`1 <= (if E0 + &B - &lz < 0 then 1 else E0 + &B + 1 - &lz) /\
      (if E0 + &B - &lz < 0 then 1 else E0 + &B + 1 - &lz) <= &(2 * B)` by
       (rpt (qpat_x_assum `E0 = &B ==> _` mp_tac) >>
        rpt (qpat_x_assum `E0 <= &B` mp_tac) >>
        rpt (qpat_x_assum `1 <= B` mp_tac) >>
        COND_CASES_TAC >> pop_assum mp_tac >> intLib.ARITH_TAC) >>
     qexists_tac
       `Num (if E0 + &B - &lz < 0 then 1 else E0 + &B + 1 - &lz)` >>
     `&(Num (if E0 + &B - &lz < 0 then 1 else E0 + &B + 1 - &lz)) =
      (if E0 + &B - &lz < 0 then 1 else E0 + &B + 1 - &lz)` by
       (rewrite_tac [integerTheory.INT_OF_NUM] >> intLib.ARITH_TAC) >>
     pop_assum (fn th => rewrite_tac [th] >>
       assume_tac (SYM th)) >>
     intLib.ARITH_TAC) >>
  `?L. LOG2 n = L` by (qexists_tac `LOG2 n` >> REFL_TAC) >>
  `smtfp_mul_encoded_exponent (2 * B) t off scale n = E` by
    (`lz + L = t + 4` by
       (qpat_assum `LOG2 n = L` (fn th => rewrite_tac [SYM th]) >>
        first_assum ACCEPT_TAC) >>
     `L + scale - off - t =
      if E0 + &B - &lz < (0 : int) then 0 else E` by
       (COND_CASES_TAC >>
        rpt (qpat_x_assum `&E = _` mp_tac) >> asm_rewrite_tac [] >> strip_tac
        >- (`L + scale <= off + t` by
              (rpt (qpat_x_assum `&off - &scale = _` mp_tac) >>
               qpat_assum `lz + L = _` mp_tac >>
               qpat_assum `_ + &B - &lz < 0` mp_tac >>
               intLib.ARITH_TAC) >>
            decide_tac) >>
        `L + scale = E + off + t` by
          (qpat_assum `&off - &scale = _` mp_tac >>
           qpat_assum `lz + L = _` mp_tac >>
           qpat_assum `&E = _` mp_tac >>
           intLib.ARITH_TAC) >>
        decide_tac) >>
     `(E0 + &B - &lz < (0 : int)) ==> E = 1` by
       (strip_tac >> qpat_x_assum `&E = _` mp_tac >> asm_rewrite_tac [] >>
        intLib.ARITH_TAC) >>
     rewrite_tac [smtfp_mul_encoded_exponent_def,
       smtfp_mul_wanted_exponent_def] >>
     qpat_assum `LOG2 n = L` (fn th => rewrite_tac [th]) >>
     qpat_assum `L + scale - off - t = _` (fn th => rewrite_tac [th]) >>
     COND_CASES_TAC >>
     simp_tac bool_ss [MIN_DEF, MAX_DEF] >>
     rpt COND_CASES_TAC >> rpt (qpat_x_assum `_ ==> E = 1` mp_tac) >>
     asm_rewrite_tac [] >> rpt strip_tac >> decide_tac) >>
  `off + E + u = scale + (d + 4)` by
    (qpat_assum `&off - &scale = _` mp_tac >>
     qpat_assum `&u - &d = _` mp_tac >>
     qpat_assum `&E = _` mp_tac >>
     COND_CASES_TAC >> rewrite_tac [] >> intLib.ARITH_TAC) >>
  `smtfp_scaled_encode mode format sign off scale n =
   smtfp_circuit_pack mode format sign (2 * B) t E R` by
    (mp_tac (Q.INST [`e` |-> `E`, `m` |-> `d + 4`]
       smtfp_word_round_quotient) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (fn th =>
       asm_simp_tac bool_ss [smtfp_scaled_encode_def, LET_THM] >>
       BETA_TAC >> rewrite_tac [CONJUNCT2 th]) >>
     qpat_assum `smtfp_circuit_round _ _ _ _ _ = R` (fn th =>
       rewrite_tac [th])) >>
  `?x. (if E0 + &B - &lz < (0 : int) then 1w - n2w B
        else exp_in - smtfp_word_leading_zeros sig + 1w) = (x : 'c word)` by
    metis_tac [] >>
  `x = i2w (&E - &B)` by
    (qpat_assum `_ = x` (SUBST1_TAC o SYM) >>
     Cases_on `E0 + &B - &lz < (0 : int)`
     >- (`&E = (1 : int)` by
           (qpat_assum `&E = _` mp_tac >>
            qpat_assum `_ + _ - _ < 0` (fn th => rewrite_tac [th])) >>
         qpat_assum `_ + _ - _ < 0` (fn th => rewrite_tac [th]) >>
         qpat_assum `&E = 1` (fn th => rewrite_tac [th]) >>
         qpat_assum `n2w B = _` (fn th => rewrite_tac [th]) >>
         qpat_assum `1w = _` (fn th => once_rewrite_tac [th]) >>
         rewrite_tac [smtfp_i2w_sub]) >>
     qpat_assum `~(_ + _ - _ < 0)` (fn th => rewrite_tac [th]) >>
     `&E - &B = E0 - (&lz : int) + 1` by
       (qpat_assum `&E = _` mp_tac >>
        qpat_assum `~(_ + _ - _ < 0)` (fn th => rewrite_tac [th]) >>
        intLib.ARITH_TAC) >>
     pop_assum (fn th => rewrite_tac [th]) >>
     qpat_assum `_ = i2w (&lz)` (fn th => rewrite_tac [th]) >>
     qpat_assum `exp_in = _` (fn th => once_rewrite_tac [th]) >>
     qpat_assum `1w = _` (fn th => once_rewrite_tac [th]) >>
     rewrite_tac [integer_wordTheory.word_i2w_add, smtfp_i2w_sub]) >>
  qpat_x_assum `_ = x` (fn th => rewrite_tac [th]) >>
  qpat_x_assum `smtfp_scaled_encode _ _ _ _ _ _ = _` (fn th =>
    rewrite_tac [th]) >>
  qpat_assum `w2n acc = R` (fn th => rewrite_tac [SYM th]) >>
  `smtfp_word_overflow_fields mode sign (ARB : ('t,'w) smtfp) =
   smtfp_word_overflow_fields mode sign (format : ('t,'w) smtfp)` by
    simp_tac bool_ss [smtfp_word_overflow_fields_def] >>
  pop_assum (fn th => rewrite_tac [th]) >>
  strip_tac >>
  `smtfp_bits sign exponent fraction =
   smtfp_circuit_pack mode format sign (2 * B) (dimindex (:'t)) E (w2n acc)`
     suffices_by
    (qpat_assum `dimindex (:'t) = t` (fn th => rewrite_tac [th])) >>
  MATCH_MP_TAC (GEN_ALL smtfp_word_round_pack) >>
  MAP_EVERY qexists_tac
    [`x`, `if word_bit (t + 1) acc then acc >>> 1 else acc`,
     `word_bit (t + 1) acc`,
     `(w2w (if word_bit (t + 1) acc then x + 1w else x) : 'w word) +
      n2w B`] >>
  qpat_assum `dimindex (:'t) = t` (fn th => rewrite_tac [th]) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac
QED

Theorem smtfp_word_round_units[local]:
  (&n : real) * 2 pow a / 2 pow c * 2 pow (c + B) / 2 pow (B + a) = &n
Proof
  `(2 : real) pow c <> 0` by simp [] >>
  `0 < (2 : real) pow (B + a)` by simp [] >>
  asm_simp_tac bool_ss [realTheory.REAL_EQ_LDIV_EQ, realTheory.REAL_POW_ADD,
    realTheory.REAL_MUL_ASSOC, realTheory.REAL_DIV_RMUL] >>
  CONV_TAC (AC_CONV (realTheory.REAL_MUL_ASSOC, realTheory.REAL_MUL_COMM))
QED

(* the rounder *)

(* Up to the largest exponent the rounder rounds the value of [sig], which is
   [w2n sig] units of [2 pow (w2i exp_in - (t + 3))]. *)
Theorem smtfp_word_round_exact:
  2 <= dimindex (:'w) /\ dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\ sig <> 0w /\
  smtfp_word_round_capacity (:'t # 'w) (exp_in : 'c word)
    (dimindex (:'s) - 1 - LOG2 (w2n (sig : 's word))) /\
  w2i exp_in <= &INT_MAX (:'w) /\ w2i exp_in = &a - &b ==>
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
  (SmtFp (canon (smt_float_round mode (sign = 1w)
     (if sign = 0w then
        &(w2n sig) * 2 pow a / 2 pow (b + dimindex (:'t) + 3)
      else -(&(w2n sig) * 2 pow a / 2 pow (b + dimindex (:'t) + 3))))) :
     ('t,'w) smtfp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `v : real =
    &(w2n sig) * 2 pow a / 2 pow (b + dimindex (:'t) + 3)` >>
  `0 < w2n sig` by
    (Cases_on `sig` >> fs [] >> Cases_on `n` >> fs []) >>
  `0 < v` by
    simp [Abbr `v`, realTheory.REAL_LT_DIV, realTheory.REAL_LT_MUL] >>
  `&(b + 3) - &(words$INT_MAX (:'w) + a) =
   3 - &words$INT_MAX (:'w) - w2i exp_in` by
    (qpat_assum `w2i exp_in = &a - &b` (fn th => rewrite_tac [th]) >>
     rewrite_tac [GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  `v * 2 pow (b + 3 + words$INT_MAX (:'w) + dimindex (:'t)) /
     2 pow (words$INT_MAX (:'w) + a) = &(w2n sig)` by
    (`b + 3 + words$INT_MAX (:'w) + dimindex (:'t) =
      (b + dimindex (:'t) + 3) + words$INT_MAX (:'w)` by simp [] >>
     pop_assum (fn th => rewrite_tac [th]) >>
     qunabbrev_tac `v` >> MATCH_ACCEPT_TAC smtfp_word_round_units) >>
  `?exponent fraction. smtfp_word_round_fields mode sign sig exp_in
     (shape : 'd word) = (exponent : 'w word, fraction : 't word)` by
    metis_tac [pairTheory.PAIR] >>
  `smtfp_word_round mode sign sig exp_in (shape : 'd word) =
   (smtfp_bits sign exponent fraction : ('t,'w) smtfp)` by
    asm_simp_tac bool_ss [smtfp_word_round_def, LET_THM,
      pairTheory.UNCURRY_DEF] >>
  `smtfp_bits sign exponent fraction =
   smtfp_scaled_encode mode (ARB : ('t,'w) smtfp) sign (b + 3)
     (words$INT_MAX (:'w) + a) (w2n sig)` by
    (MATCH_MP_TAC (GEN_ALL smtfp_word_round_fields_scaled) >>
     MAP_EVERY qexists_tac [`shape`, `exp_in`] >>
     asm_rewrite_tac []) >>
  `smt_float_round mode (sign = 1w) (if sign = 0w then v else -v) =
   smtfp_rep (smtfp_scaled_encode mode (ARB : ('t,'w) smtfp) sign (b + 3)
     (words$INT_MAX (:'w) + a) (w2n sig))` by
    (MATCH_MP_TAC smtfp_scaled_encode_correct >>
     asm_rewrite_tac [smtfp_round_to_odd_def]) >>
  qpat_x_assum `smtfp_word_round _ _ _ _ _ = _` (fn th => rewrite_tac [th]) >>
  qpat_x_assum `smtfp_bits _ _ _ = _` (fn th => rewrite_tac [th]) >>
  qpat_x_assum `smt_float_round _ _ _ = _` (fn th => rewrite_tac [th]) >>
  simp_tac std_ss [canon_smtfp_rep, SmtFp_smtfp_rep]
QED

(* Above the largest exponent the rounder returns an overflow without looking
   at the significand, so there the operation must know that its exact result
   overflows. *)
Theorem smtfp_word_round_overflow:
  (n2w (INT_MAX (:'w)) : 'c word) < exp_in ==>
  smtfp_word_round mode sign (sig : 's word) exp_in (shape : 'd word) =
  smtfp_circuit_overflow mode (format : ('t,'w) smtfp) sign
Proof
  strip_tac >>
  `smtfp_word_overflow_fields mode sign (ARB : ('t,'w) smtfp) =
   smtfp_word_overflow_fields mode sign (format : ('t,'w) smtfp)` by
    simp_tac bool_ss [smtfp_word_overflow_fields_def] >>
  mp_tac (INST_TYPE [``:'e`` |-> ``:'w``] smtfp_word_overflow_fields_exact) >>
  asm_simp_tac bool_ss
    (smtfp_word_round_def :: LET_THM :: round_stages) >>
  Cases_on `smtfp_word_overflow_fields mode sign (format : ('t,'w) smtfp)` >>
  simp []
QED

Theorem smtfp_word_round_zero:
  ~((n2w (INT_MAX (:'w)) : 'c word) < exp_in) ==>
  smtfp_word_round mode sign (0w : 's word) exp_in (shape : 'd word) =
  (smtfp_bits sign 0w 0w : ('t,'w) smtfp)
Proof
  strip_tac >>
  `!m. smtfp_word_round_increment m sign F F F = F` by
    (Cases >> simp [smtfp_word_round_increment_def]) >>
  `!k. word_bit k (0w : 'd word) = F` by simp [word_bit_def, word_0] >>
  `word_msb (0w : 's word) = F` by simp [word_msb_def, word_0] >>
  asm_simp_tac (srw_ss())
    ([smtfp_word_round_def, LET_THM, smtfp_word_lsr_bv_exact,
      smtfp_word_lsl_bv_exact] @ round_stages)
QED
