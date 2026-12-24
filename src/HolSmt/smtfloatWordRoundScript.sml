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
