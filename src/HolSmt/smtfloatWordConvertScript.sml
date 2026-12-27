(* Copyright (c) 2026 The HOL4 contributors. *)

Theory smtfloatWordConvert
Ancestors
  integer integer_word real binary_ieee smtfloat smtfloatReplay
  smtfloatReplayWord smtfloatWordMul smtfloatWordRound smtfloatRound
  words bit arithmetic pred_set
Libs
  wordsLib intLib realLib

val _ = intLib.deprecate_int ();

(* The fitted significand has three rounding bits and a leading zero for
   the rounder's carry position. *)
Definition smtfp_word_convert_significand_def:
  smtfp_word_convert_significand (v : 'm word) (width : 'j itself) : 's word =
    w2w (smtfp_word_fit v : 'j word)
End

Definition smtfp_word_convert_unpack_def:
  smtfp_word_convert_unpack (e : 'v word) (f : 'u word) : 'm word # 'c word =
    if dimindex (:'v) = 1 then
      smtfp_word_unpack_significand 1w (w2w f : 'm word)
    else smtfp_word_unpack e f
End

Theorem smtfp_round_to_odd_upper[local]:
  smtfp_round_to_odd t n y ==> y < &n + 1
Proof
  rw [smtfp_round_to_odd_def] >> simp [realTheory.REAL_OF_NUM_LT]
QED

Theorem smtfp_word_convert_significand_value[local]:
  dimindex (:'j) = t + 4 /\ dimindex (:'s) = t + 5 /\
  2 ** (dimindex (:'m) - 1) <= w2n (v : 'm word) ==>
  let sig = smtfp_word_convert_significand v (:'j) : 's word in
    2 ** (t + 3) <= w2n sig /\ w2n sig < 2 ** (t + 4) /\
    smtfp_round_to_odd t (w2n sig)
      (&(w2n v) * 2 pow (t + 3) / 2 pow (dimindex (:'m) - 1))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp_tac bool_ss [smtfp_word_convert_significand_def, LET_THM] >>
  BETA_TAC >>
  `2 ** dimindex (:'j) <= 2 ** dimindex (:'s)` by
    simp [EXP_BASE_LE_MONO] >>
  qabbrev_tac `k = w2n (smtfp_word_fit v : 'j word)` >>
  `k < 2 ** dimindex (:'j)` by simp [Abbr `k`, GSYM dimword_def, w2n_lt] >>
  `w2n (w2w (smtfp_word_fit v : 'j word) : 's word) = k` by
    (rewrite_tac [w2w_def, w2n_n2w, dimword_def] >>
     `k < 2 ** dimindex (:'s)` by decide_tac >>
     asm_simp_tac bool_ss [Abbr `k`, LESS_MOD]) >>
  asm_rewrite_tac [] >>
  `smtfp_round_to_odd t k
     (&(w2n v) * 2 pow dimindex (:'j) / 2 pow dimindex (:'m))` by
    (qunabbrev_tac `k` >> irule smtfp_word_fit_round_to_odd >> strip_tac >>
     irule LESS_EQ_TRANS >> qexists_tac `2 ** (dimindex (:'m) - 1)` >>
     simp [EXP_BASE_LE_MONO] >> decide_tac) >>
  `dimindex (:'m) = dimindex (:'m) - 1 + 1` by
    (`0 < dimindex (:'m)` by simp [] >> decide_tac) >>
  `(&(w2n v) * (2 : real) pow dimindex (:'j) / 2 pow dimindex (:'m)) =
    &(w2n v) * 2 pow (t + 3) / 2 pow (dimindex (:'m) - 1)` by
    (`dimindex (:'j) = t + 3 + 1` by decide_tac >>
     pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
     qpat_x_assum `dimindex (:'m) = _` (fn th =>
       CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (REWR_CONV th))))) >>
     REWRITE_TAC [realTheory.REAL_POW_ADD, realTheory.POW_1] >>
     irule (RealField.REAL_FIELD
       ``(z:real) <> 0 ==> x * (p * 2) / (z * 2) = x * p / z``) >> simp []) >>
  qpat_x_assum `dimindex (:'m) = _` kall_tac >>
  `(2 : real) pow (t + 3) <= (&(w2n v) * 2 pow (t + 3) /
    2 pow (dimindex (:'m) - 1))` by
    (`(0 : real) < 2 pow (dimindex (:'m) - 1)` by simp [] >>
     asm_simp_tac bool_ss [realTheory.REAL_LE_RDIV_EQ] >>
     CONV_TAC (LAND_CONV (REWR_CONV realTheory.REAL_MUL_COMM)) >>
     simp [realTheory.REAL_OF_NUM_POW, GSYM realTheory.REAL_OF_NUM_MUL,
       realTheory.REAL_OF_NUM_LE, LE_MULT_RCANCEL]) >>
  `2 ** (t + 3) <= k` by
    (spose_not_then assume_tac >>
     `k + 1 <= 2 ** (t + 3)` by decide_tac >>
     `(&(k + 1) : real) <= 2 pow (t + 3)` by
       simp [realTheory.REAL_OF_NUM_LE,
         realTheory.REAL_OF_NUM_POW] >>
     `(&(k + 1) : real) <= &(w2n v) * 2 pow (t + 3) /
       2 pow (dimindex (:'m) - 1)` by
       (irule realTheory.REAL_LE_TRANS >> qexists_tac `2 pow (t + 3)` >>
        asm_rewrite_tac []) >>
     drule smtfp_round_to_odd_upper >>
     asm_rewrite_tac [realTheory.REAL_OF_NUM_ADD, realTheory.REAL_NOT_LT]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qpat_x_assum `k < 2 ** _` mp_tac >> asm_rewrite_tac []) >>
  qpat_x_assum `smtfp_round_to_odd _ _ _` mp_tac >> asm_rewrite_tac []
QED

(* A one-bit exponent has no normal finite values.  The subnormal grid
   spacing is 2^(1-t), including the point at zero. *)
Definition smtfp_word_round_degenerate_grid_def:
  smtfp_word_round_degenerate_grid mode sign (kept : 's word) : 't word =
    w2w (smtfp_word_round_sum mode sign kept)
End

(* An outward directed selection above the actual finite maximum can have
   no eligible element, even though its overflow threshold is not reached.
   Keep the fields of the resulting empty choice, after zero correction. *)
Definition smtfp_word_round_degenerate_empty_def:
  smtfp_word_round_degenerate_empty (sign : word1) :
      word1 # 'w word # 't word =
    let f = (@f : ('t,'w) float. F) in
      (if f.Exponent = 0w /\ f.Significand = 0w then sign else f.Sign,
       f.Exponent, f.Significand)
End

(* At exponent zero the three boundaries, in normalized significand units,
   are 2^(t+4) minus respectively 16, 8 and 4. *)
Definition smtfp_word_round_degenerate_fields_def:
  smtfp_word_round_degenerate_fields mode (sign : word1)
      (sig : 's word) (exp : 'c word) :
      word1 # 'w word # 't word =
    let top = n2w (2 ** (dimindex (:'t) + 4)) : 's word in
    let nearest = (mode = RNE \/ mode = RNA) in
    let outward = smtfp_word_round_increment mode sign F F T in
    let over = (0w < exp) in
    let at_top = (exp = 0w) in
      if nearest /\ (over \/ at_top /\ top - 4w <=+ sig) \/
         outward /\ (over \/ at_top /\ top - 8w <+ sig) then
        (sign, UINT_MAXw, 0w)
      else if over \/ at_top /\ top - 16w <+ sig then
        if outward then smtfp_word_round_degenerate_empty sign
        else (sign, 0w, UINT_MAXw)
      else
        (sign, 0w, smtfp_word_round_degenerate_grid mode sign
          (smtfp_word_jam_bv sig (2w - exp)))
End

Theorem degenerate_exponent[local]:
  dimindex (:'w) = 1 ==>
  dimword (:'w) = 2 /\ words$INT_MAX (:'w) = 0 /\
  (UINT_MAXw : 'w word) = 1w
Proof
  simp [dimword_def, wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def,
        word_T_def, wordsTheory.UINT_MAX_def]
QED

Theorem degenerate_finite[local]:
  dimindex (:'w) = 1 ==>
  (float_is_finite (f : ('t,'w) float) <=> f.Exponent = 0w)
Proof
  strip_tac >>
  drule degenerate_exponent >>
  strip_tac >>
  Cases_on `f.Exponent = 0w` >> simp [float_is_finite_Exponent] >>
  `w2n f.Exponent < 2` by metis_tac [w2n_lt] >>
  `w2n f.Exponent <> 0` by simp [w2n_eq_0] >>
  `w2n f.Exponent = 1` by decide_tac >>
  metis_tac [n2w_w2n]
QED

Theorem degenerate_thresholds[local]:
  dimindex (:'w) = 1 ==>
  ulp (:'t # 'w) = 2 / 2 pow dimindex (:'t) /\
  largest (:'t # 'w) = 2 - inv (2 pow dimindex (:'t)) /\
  threshold (:'t # 'w) = 2 - inv (2 pow SUC (dimindex (:'t)))
Proof
  strip_tac >> drule degenerate_exponent >>
  simp [wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def,
        wordsTheory.UINT_MAX_def, ulp_def, ULP_def,
        largest_def, threshold_def, dimword_def]
QED

Theorem degenerate_sign[local]:
  !s : word1. s = 0w \/ s = 1w
Proof
  gen_tac >> wordsLib.Cases_on_word_value `s` >> simp []
QED

Theorem degenerate_value[local]:
  dimindex (:'w) = 1 /\ float_is_finite (f : ('t,'w) float) ==>
  float_to_real f =
  (if f.Sign = 0w then &(w2n f.Significand) else -&(w2n f.Significand)) *
  ulp (:'t # 'w)
Proof
  strip_tac >>
  `f.Exponent = 0w` by
    (mp_tac (Q.INST [`f` |-> `f : ('t,'w) float`] degenerate_finite) >>
     simp []) >>
  `words$INT_MAX (:'w) = 0` by
    (qpat_assum `dimindex (:'w) = 1` (strip_assume_tac o
       MATCH_MP degenerate_exponent) >>
     simp []) >>
  `w2n (0w : word1) = 0 /\ w2n (1w : word1) = 1 /\
   (1w : word1) <> 0w` by EVAL_TAC >>
  strip_assume_tac (Q.SPEC `(f : ('t,'w) float).Sign` degenerate_sign) >>
  asm_simp_tac bool_ss
    [float_to_real_def, ulp_def, ULP_def, realTheory.real_div,
     ADD_CLAUSES, realTheory.pow, realTheory.POW_1, REAL_INV1, REAL_MUL_RID,
     REAL_MUL_LID, REAL_MUL_LNEG, REAL_MUL_RNEG,
     AC REAL_MUL_ASSOC REAL_MUL_COMM]
QED

Theorem degenerate_correction[local]:
  dimindex (:'w) = 1 /\ r < dimword (:'t) /\
  float_is_finite (f : ('t,'w) float) /\
  float_to_real f =
    (if s = 0w then &r else -&r) * ulp (:'t # 'w) ==>
  (if float_is_zero f then
     if s = 1w then float_minus_zero (:'t # 'w)
     else float_plus_zero (:'t # 'w)
   else f) =
  <| Sign := s; Exponent := 0w; Significand := n2w r |>
Proof
  strip_tac >>
  qabbrev_tac `g : ('t,'w) float =
    <| Sign := s; Exponent := 0w; Significand := n2w r |>` >>
  `float_is_finite g` by simp [Abbr `g`, degenerate_finite] >>
  `float_to_real g = float_to_real f` by
    (mp_tac (ISPEC ``g : ('t,'w) float`` (GEN_ALL degenerate_value)) >>
     impl_tac >- simp [] >>
     disch_then SUBST1_TAC >>
     asm_simp_tac bool_ss
       [Abbr `g`, float_accessors, float_accfupds, combinTheory.K_THM,
        w2n_n2w, LESS_MOD]) >>
  Cases_on `float_is_zero f`
  >- (`float_is_zero g` by metis_tac [float_to_real_eq] >>
      `r = 0` by
        (qpat_x_assum `float_is_zero g` mp_tac >>
         simp [Abbr `g`, float_is_zero, float_accessors,
               float_accfupds, LESS_MOD]) >>
      wordsLib.Cases_on_word_value `s` >>
      fs [Abbr `g`, float_plus_zero_def, float_minus_zero_def,
          float_negate_def]) >>
  `g = f` by metis_tac [float_to_real_eq] >>
  asm_rewrite_tac []
QED

Theorem degenerate_abs_distance[local]:
  0 < (y : real) /\ 0 < u ==>
  abs ((if s' then &n else -&n) * u - (if s then y else -y) * u) =
    (if s' = s then abs (&n - y) else &n + y) * u
Proof
  strip_tac >>
  `abs u = u /\ (0 : real) <= &n` by simp [ABS_REFL, REAL_LT_IMP_LE] >>
  asm_rewrite_tac [GSYM REAL_SUB_RDISTRIB, ABS_MUL] >>
  AP_THM_TAC >> AP_TERM_TAC >>
  Cases_on `s` >> Cases_on `s'` >> simp_tac bool_ss [] >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem degenerate_choice[local]:
  g IN candidates /\
  (!f. f IN candidates /\
       abs (float_to_real f - x) <= abs (float_to_real g - x) ==>
       abs (float_to_real f - x) = abs (float_to_real g - x) /\
       (float_to_real f = float_to_real g \/ p g /\ ~p f)) ==>
  let f = closest_such p candidates x in
    f IN candidates /\ float_to_real f = float_to_real g
Proof
  strip_tac >>
  `candidates <> {}` by metis_tac [pred_setTheory.NOT_IN_EMPTY] >>
  qabbrev_tac `f = closest_such p candidates x` >>
  `is_closest candidates x f /\
   ((?b. is_closest candidates x b /\ p b) ==> p f)` by
    (qunabbrev_tac `f` >> irule closest_such_properties >> simp []) >>
  `is_closest candidates x g` by
    (simp [is_closest_def] >> rpt strip_tac >>
     Cases_on `abs (float_to_real g - x) <= abs (float_to_real b - x)` >>
     simp [] >>
     first_x_assum (qspec_then `b` mp_tac) >>
     simp [] >> realLib.REAL_ASM_ARITH_TAC) >>
  `f IN candidates /\
   abs (float_to_real f - x) <= abs (float_to_real g - x)` by
    fs [is_closest_def] >>
  first_x_assum (qspec_then `f` mp_tac) >>
  simp [] >>
  metis_tac []
QED

Theorem degenerate_nearest_distance[local]:
  0 < y /\ r < N /\ n < N /\
  (r <> 0 ==> &r - 1 / 2 <= y) /\
  (r + 1 < N ==> y <= &r + 1 / 2) /\
  (if same then abs (&n - y) else &n + y) <= abs (&r - y) ==>
  (if same then abs (&n - y) else &n + y) = abs (&r - y) /\
  ((n = r /\ (same \/ r = 0)) \/
   ((same \/ n = 0) /\ n + 1 = r /\ y = &r - 1 / 2) \/
   ((same \/ n = 0) /\ r + 1 = n /\ y = &r + 1 / 2))
Proof
  strip_tac >>
  Cases_on `same` >> gvs []
  >- (Cases_on `n = r` >> simp [] >>
      Cases_on `n < r`
      >- (`r <> 0 /\ n + 1 <= r` by decide_tac >>
          `(&(n + 1) : real) <= &r` by simp [REAL_OF_NUM_LE] >>
          `&r - 1 / 2 <= y` by simp [] >>
          `y = &r - 1 / 2 /\ &r = &n + 1` by
            (FULL_SIMP_TAC bool_ss [GSYM REAL_OF_NUM_ADD] >>
             realLib.REAL_ASM_ARITH_TAC) >>
          `n + 1 = r` by gvs [REAL_OF_NUM_ADD] >>
          `&n - y = -(1 / 2) /\ &r - y = 1 / 2` by
            (qpat_assum `y = _` mp_tac >> qpat_assum `&r = _` mp_tac >>
             realLib.REAL_ARITH_TAC) >>
          asm_rewrite_tac [ABS_NEG]) >>
      `r + 1 < N /\ r + 1 <= n` by decide_tac >>
      `(&(r + 1) : real) <= &n` by simp [REAL_OF_NUM_LE] >>
      `y <= &r + 1 / 2` by simp [] >>
      `y = &r + 1 / 2 /\ &n = &r + 1` by
        (FULL_SIMP_TAC bool_ss [GSYM REAL_OF_NUM_ADD] >>
         realLib.REAL_ASM_ARITH_TAC) >>
      `r + 1 = n` by gvs [REAL_OF_NUM_ADD] >>
      `&n - y = 1 / 2 /\ &r - y = -(1 / 2)` by
        (qpat_assum `y = _` mp_tac >> qpat_assum `&n = _` mp_tac >>
         realLib.REAL_ARITH_TAC) >>
      asm_rewrite_tac [ABS_NEG]) >>
  `(0 : real) <= &n` by simp [] >>
  Cases_on `r = 0`
  >- (`(&n : real) = 0` by
        (qpat_x_assum `&n + y <= _` mp_tac >> asm_rewrite_tac [] >>
         qpat_assum `(0:real) <= &n` mp_tac >> qpat_assum `0 < y` mp_tac >>
         realLib.REAL_ARITH_TAC) >>
      `n = 0` by fs [] >>
      simp [ABS_REFL, REAL_LT_IMP_LE]) >>
  `(1 : real) <= &r` by simp [REAL_OF_NUM_LE] >>
  `&r - 1 / 2 <= y` by simp [] >>
  `(&n : real) = 0 /\ (&r : real) = 1 /\ y = 1 / 2` by
    realLib.REAL_ASM_ARITH_TAC >>
  `n = 0 /\ r = 1` by fs [] >>
  asm_rewrite_tac [] >> EVAL_TAC
QED

Theorem degenerate_directed_distance[local]:
  0 < y /\ r < N /\ n < N /\
  (if outward then y <= &r /\ &r - 1 < y /\ same /\ y <= &n
   else &r <= y /\ (r + 1 < N ==> y < &r + 1) /\
        (same ==> &n <= y)) /\
  (if same then abs (&n - y) else &n + y) <= abs (&r - y) ==>
  (if same then abs (&n - y) else &n + y) = abs (&r - y) /\
  n = r /\ (same \/ r = 0)
Proof
  strip_tac >>
  Cases_on `outward` >> gvs []
  >- (Cases_on `n < r`
      >- (`(&(n + 1) : real) <= &r` by simp [REAL_OF_NUM_LE] >>
          FULL_SIMP_TAC bool_ss [GSYM REAL_OF_NUM_ADD] >>
          realLib.REAL_ASM_ARITH_TAC) >>
      `(&r : real) <= &n` by simp [REAL_OF_NUM_LE] >>
      `(&n : real) = &r` by realLib.REAL_ASM_ARITH_TAC >>
      fs []) >>
  Cases_on `same` >> gvs []
  >- (Cases_on `r < n`
      >- (`r + 1 < N` by decide_tac >>
          `(&(r + 1) : real) <= &n` by simp [REAL_OF_NUM_LE] >>
          FULL_SIMP_TAC bool_ss [GSYM REAL_OF_NUM_ADD] >>
          realLib.REAL_ASM_ARITH_TAC) >>
      `(&n : real) <= &r` by simp [REAL_OF_NUM_LE] >>
      `(&n : real) = &r` by realLib.REAL_ASM_ARITH_TAC >>
      fs []) >>
  `(0 : real) <= &r /\ 0 <= &n` by simp [] >>
  `(&r : real) = 0 /\ (&n : real) = 0` by realLib.REAL_ASM_ARITH_TAC >>
  fs []
QED

Theorem degenerate_select[local]:
  dimindex (:'w) = 1 /\ 0 < y /\ r < dimword (:'t) /\ E T r /\
  (!n same. n < dimword (:'t) /\ E same n /\
      (if same then abs (&n - y) else &n + y) <= abs (&r - y) ==>
      (if same then abs (&n - y) else &n + y) = abs (&r - y) /\
      (n = r /\ (same \/ r = 0) \/ p r /\ ~p n)) /\
  sx = (if sign = 0w then y else -y) * ulp (:'t # 'w) /\
  candidates = {f : ('t,'w) float |
       float_is_finite f /\ E (f.Sign = sign) (w2n f.Significand)} /\
  f = closest_such (\f. p (w2n f.Significand)) candidates sx ==>
  (if float_is_zero f then
     if sign = 1w then float_minus_zero (:'t # 'w)
     else float_plus_zero (:'t # 'w)
   else f) =
  <| Sign := sign; Exponent := 0w; Significand := n2w r |>
Proof
  strip_tac >>
  qabbrev_tac `u = ulp (:'t # 'w)` >>
  `0 < u` by simp [Abbr `u`] >>
  qabbrev_tac `g : ('t,'w) float =
    <| Sign := sign; Exponent := 0w; Significand := n2w r |>` >>
  `float_is_finite g` by simp [Abbr `g`, degenerate_finite] >>
  `float_to_real g = (if sign = 0w then &r else -&r) * u` by
    (drule_all degenerate_value >>
     simp [Abbr `g`, Abbr `u`, LESS_MOD]) >>
  `g IN candidates` by simp [Abbr `g`, LESS_MOD] >>
  `f IN candidates /\ float_to_real f = float_to_real g` by
    (qpat_assum `f = _` (fn th => once_rewrite_tac [th]) >>
     irule (SIMP_RULE bool_ss [LET_THM] degenerate_choice) >>
     reverse conj_tac >- first_assum ACCEPT_TAC >>
     qx_gen_tac `b` >> strip_tac >>
     `float_is_finite b /\ E (b.Sign = sign) (w2n b.Significand)` by
       (qpat_x_assum `b IN candidates` mp_tac >> simp []) >>
     qabbrev_tac `n = w2n b.Significand` >>
     `n < dimword (:'t)` by simp [Abbr `n`, w2n_lt] >>
     `float_to_real b = (if b.Sign = 0w then &n else -&n) * u` by
       (mp_tac (ISPEC ``b : ('t,'w) float`` (GEN_ALL degenerate_value)) >>
        simp [Abbr `n`, Abbr `u`]) >>
     `(b.Sign = sign) <=> (b.Sign = 0w <=> sign = 0w)` by
       (strip_assume_tac (SPEC ``(b : ('t,'w) float).Sign`` degenerate_sign) >>
        strip_assume_tac (SPEC ``sign : word1`` degenerate_sign) >>
        asm_simp_tac (srw_ss()) []) >>
     `abs (float_to_real b - sx) =
       (if b.Sign = sign then abs (&n - y) else &n + y) * u /\
      abs (float_to_real g - sx) = abs (&r - y) * u` by
       (qpat_assum `sx = _` SUBST1_TAC >>
        qpat_assum `float_to_real g = _` SUBST1_TAC >>
        qpat_assum `float_to_real b = _` SUBST1_TAC >>
        asm_simp_tac bool_ss [degenerate_abs_distance]) >>
     `(if b.Sign = sign then abs (&n - y) else &n + y) <= abs (&r - y)` by
       (qpat_x_assum `abs (float_to_real b - _) <= _` mp_tac >>
        qpat_assum `abs (float_to_real b - _) = _` (fn tb =>
          qpat_assum `abs (float_to_real g - _) = _` (fn tg =>
            rewrite_tac [tb, tg])) >>
        strip_tac >> irule REAL_LE_RCANCEL_IMP >>
        qexists_tac `u` >> asm_rewrite_tac []) >>
     qpat_assum `!n same. _` (qspecl_then [`n`, `b.Sign = sign`] mp_tac) >>
     impl_tac >- asm_rewrite_tac [] >>
     strip_tac >>
     qpat_assum `abs (float_to_real b - _) = _` (fn tb =>
       qpat_assum `abs (float_to_real g - _) = _` (fn tg =>
         rewrite_tac [tb, tg])) >>
     asm_simp_tac bool_ss [Abbr `g`, float_accessors, float_accfupds,
       combinTheory.K_THM, w2n_n2w, LESS_MOD, REAL_NEG_0] >>
     metis_tac []) >>
  `float_is_finite f` by
    (qpat_x_assum `f IN candidates` mp_tac >>
     qpat_assum `candidates = _` (fn th => rewrite_tac [th]) >>
     simp_tac (srw_ss()) []) >>
  `float_to_real f = (if sign = 0w then &r else -&r) * ulp (:'t # 'w)` by
    (qpat_x_assum `float_to_real f = float_to_real g` mp_tac >>
     qpat_assum `float_to_real g = _` (fn th => rewrite_tac [th]) >>
     simp [Abbr `u`]) >>
  qunabbrev_tac `g` >>
  irule degenerate_correction >> asm_rewrite_tac []
QED

Theorem degenerate_word_shift[local]:
  w2i (exp : 'c word) = &a - &b /\ a <= b /\
  b <= words$INT_MAX (:'c) /\ 4 < dimword (:'c) ==>
  w2n (2w - exp) = b - a + 2
Proof
  strip_tac >>
  `dimword (:'c) = 2 * words$INT_MIN (:'c) /\
   words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1` by
    simp [dimword_IS_TWICE_INT_MIN, wordsTheory.INT_MAX_def] >>
  `b - a + 2 < dimword (:'c) /\ 2 < words$INT_MIN (:'c)` by decide_tac >>
  `w2i (2w : 'c word) = 2` by simp [w2i_n2w_pos] >>
  `(2w - exp : 'c word) = i2w (&(b - a + 2))` by
    (rewrite_tac [GSYM word_sub_i2w] >>
     simp [] >> AP_TERM_TAC >>
     simp [INT_OF_NUM, INT_SUB] >> intLib.ARITH_TAC) >>
  simp [i2w_pos, LESS_MOD]
QED

Theorem degenerate_odd_compare[local]:
  smtfp_round_to_odd t n y /\ EVEN m ==>
  (y < &m <=> n < m) /\ (y = &m <=> n = m) /\ (y <= &m <=> n <= m)
Proof
  strip_tac >>
  qpat_x_assum `smtfp_round_to_odd _ _ _`
    (strip_assume_tac o REWRITE_RULE [smtfp_round_to_odd_def])
  >- simp [REAL_OF_NUM_LT, REAL_OF_NUM_LE] >>
  `n <> m` by metis_tac [EVEN_ODD] >>
  Cases_on `n < m`
  >- (`(0 : real) + &n + 1 <= &m` by
        (rewrite_tac [REAL_ADD_LID, REAL_OF_NUM_ADD, REAL_OF_NUM_LE] >>
         decide_tac) >>
      `y < &m` by realLib.REAL_ASM_ARITH_TAC >>
      `n <= m` by decide_tac >>
      simp [REAL_LT_IMP_LE, REAL_LT_IMP_NE]) >>
  `(0 : real) + &m + 1 <= &n` by
    (rewrite_tac [REAL_ADD_LID, REAL_OF_NUM_ADD, REAL_OF_NUM_LE] >>
     decide_tac) >>
  `&m < y` by realLib.REAL_ASM_ARITH_TAC >>
  `~(n <= m)` by decide_tac >>
  simp [REAL_NOT_LE, REAL_LT_IMP_NE, REAL_LT_ANTISYM, EQ_SYM_EQ] >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem degenerate_scaled_bounds[local]:
  dimindex (:'w) = 1 /\ P = 2 ** dimindex (:'t) /\
  u = ulp (:'t # 'w) ==>
  largest (:'t # 'w) = (&P - 1 / 2) * u /\
  threshold (:'t # 'w) = (&P - 1 / 4) * u
Proof
  strip_tac >>
  asm_simp_tac bool_ss [degenerate_thresholds, REAL_OF_NUM_POW, pow] >>
  conj_tac
  >- (irule (RealField.REAL_FIELD
    ``(p:real) <> 0 ==> 2 - inv p = (p - 1 / 2) * (2 / p)``) >>
    simp []) >>
  simp_tac bool_ss [EXP, GSYM REAL_OF_NUM_MUL] >>
  irule (RealField.REAL_FIELD
    ``(p:real) <> 0 ==> 2 - inv (2 * p) = (p - 1 / 4) * (2 / p)``) >>
  simp []
QED

(* In normalized grid units, the binary_ieee selection sets are determined
   by the sign and the natural-valued significand of each finite candidate. *)
Theorem degenerate_closest_cong[local]:
  candidates = T' /\ x = y /\ (!f. f IN T' ==> (p f <=> q f)) ==>
  closest_such p candidates x = closest_such q T' y
Proof
  strip_tac >>
  simp [closest_such_def] >>
  AP_TERM_TAC >>
  simp [FUN_EQ_THM, is_closest_def] >>
  metis_tac []
QED

Theorem degenerate_round_choices[local]:
  dimindex (:'w) = 1 /\ 0 < y /\ P = 2 ** dimindex (:'t) /\
  sx = (if sign = 0w then y else -y) * ulp (:'t # 'w) /\
  nearest = (mode = RNE \/ mode = RNA) /\
  outward = smtfp_word_round_increment mode sign F F T ==>
  (smt_round mode sx : ('t,'w) float) =
    if nearest /\ &P - 1 / 4 <= y \/ outward /\ &P - 1 / 2 < y
    then <| Sign := sign; Exponent := UINT_MAXw; Significand := 0w |>
    else if ~nearest /\ &P - 1 / 2 < y
    then <| Sign := sign; Exponent := 0w; Significand := UINT_MAXw |>
    else
      closest_such
        (\f. if mode = RNE then EVEN (w2n f.Significand)
             else mode <> RNA \/ y <= &(w2n f.Significand))
        {f | float_is_finite f /\
             (if nearest then T
              else if outward then f.Sign = sign /\ y <= &(w2n f.Significand)
              else (mode = RTZ \/ f.Sign = sign) ==>
                   &(w2n f.Significand) <= y)}
        sx
Proof
  strip_tac >>
  qabbrev_tac `u = ulp (:'t # 'w)` >>
  `0 < u` by simp [Abbr `u`] >>
  `!f : ('t,'w) float. float_is_finite f ==>
   abs (float_to_real f) = &(w2n f.Significand) * u` by
    (rpt strip_tac >> drule_all degenerate_value >>
     Cases_on `f.Sign = 0w` >>
     simp [Abbr `u`, ABS_MUL, ABS_NEG, ABS_REFL, REAL_LE_MUL,
       REAL_LT_IMP_LE]) >>
  `largest (:'t # 'w) = (&P - 1 / 2) * u /\
   threshold (:'t # 'w) = (&P - 1 / 4) * u` by
    (irule degenerate_scaled_bounds >> simp [Abbr `u`]) >>
  `0 < P` by simp [] >>
  `(1 : real) <= &P` by simp [REAL_OF_NUM_LE] >>
  `(0 : real) < &P - 1 / 2 /\ (0 : real) < &P - 1 / 4` by
    (qpat_assum `(1 : real) <= &P` mp_tac >> realLib.REAL_ARITH_TAC) >>
  `abs sx = y * u` by
    (Cases_on `sign = 0w` >> simp [REAL_MUL_LNEG, ABS_REFL,
      REAL_LE_MUL, REAL_LT_IMP_LE]) >>
  `!f : ('t,'w) float. float_is_finite f ==>
     (float_to_real f = (if f.Sign = 0w then &(w2n f.Significand)
                        else -&(w2n f.Significand)) * u)` by
    (rpt strip_tac >> drule_all degenerate_value >> simp [Abbr `u`]) >>
  `!f : ('t,'w) float. float_is_finite f ==>
     (abs sx <= abs (float_to_real f) <=> y <= &(w2n f.Significand)) /\
     (abs (float_to_real f) <= abs sx <=> &(w2n f.Significand) <= y)` by
    (rpt strip_tac >> fs [REAL_LE_RMUL]) >>
  `!f : ('t,'w) float. float_is_finite f ==>
     (y * u <= float_to_real f <=>
        f.Sign = 0w /\ y <= &(w2n f.Significand)) /\
     (float_to_real f <= -(y * u) <=>
        f.Sign = 1w /\ y <= &(w2n f.Significand)) /\
     (float_to_real f <= y * u <=>
        f.Sign = 0w ==> &(w2n f.Significand) <= y) /\
     (-(y * u) <= float_to_real f <=>
        f.Sign = 1w ==> &(w2n f.Significand) <= y)` by
    (rpt strip_tac >> res_tac >>
     `(0 : real) <= &(w2n f.Significand)` by simp [] >>
     strip_assume_tac
       (SPEC ``(f : ('t,'w) float).Sign`` degenerate_sign) >>
     gvs [REAL_LE_RMUL, REAL_LE_LMUL, GSYM REAL_MUL_LNEG] >>
     realLib.REAL_ASM_ARITH_TAC) >>
  `!f : ('t,'w) float. ~word_lsb f.Significand <=>
     EVEN (w2n f.Significand)` by
    (gen_tac >>
     `f.Significand = (n2w (w2n f.Significand) : 't word)` by simp [] >>
     pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     simp [word_lsb_n2w, EVEN_ODD]) >>
  Cases_on `mode` >> wordsLib.Cases_on_word_value `sign` >>
  gvs [smt_round_def, round_def, round_tiesToAway_def,
       smtfp_word_round_increment_def, float_plus_infinity_def,
       float_minus_infinity_def, float_top_def, float_bottom_def,
       float_negate_def, degenerate_exponent, closest_def,
       REAL_MUL_LNEG, REAL_LE_RMUL, REAL_LT_RMUL] >>
  qpat_x_assum `_ = largest _` (fn th => rewrite_tac [GSYM th]) >>
  qpat_x_assum `_ = threshold _` (fn th => rewrite_tac [GSYM th]) >>
  asm_simp_tac bool_ss
    [real_ge, real_gt, GSYM REAL_MUL_RNEG, REAL_LE_LMUL, REAL_LT_LMUL,
     REAL_ARITH ``(0 : real) < x /\ 0 < y ==>
       ~(x <= -y) /\ ~(x < -y) /\ -x <= y /\ -x < y``] >>
  `(-1w : word1) = 1w` by EVAL_TAC >>
  rpt (IF_CASES_TAC >> asm_rewrite_tac []) >>
  irule degenerate_closest_cong >>
  simp [EXTENSION, boolTheory.IN_DEF,
        DECIDE ``(p /\ q <=> p /\ r) <=> (p ==> (q <=> r))``] >>
  rpt (gen_tac ORELSE disch_tac) >> res_tac >>
  `abs (-u * y) = abs (u * y)` by simp [REAL_MUL_LNEG] >>
  asm_simp_tac bool_ss
    [REAL_MUL_LNEG, GSYM REAL_MUL_RNEG, REAL_LE_LMUL]
QED

Theorem degenerate_circuit_cell[local]:
  smtfp_round_to_odd t n (y * &(4 * h)) /\ 0 < h /\
  q = n DIV (4 * h) /\ d = n MOD (4 * h) ==>
  &q <= y /\ y < &(q + 1) /\
  (y = &q <=> d = 0) /\
  (y < &q + 1 / 2 <=> d < 2 * h) /\
  (y = &q + 1 / 2 <=> d = 2 * h)
Proof
  strip_tac >>
  qabbrev_tac `H = 4 * h` >>
  `0 < H` by simp [Abbr `H`] >>
  `q * H + d = n /\ d < H` by metis_tac [DIVISION] >>
  `EVEN H` by
    (qunabbrev_tac `H` >>
     `4 * h = 2 * (2 * h)` by decide_tac >>
     asm_rewrite_tac [EVEN_DOUBLE]) >>
  `EVEN (q * H) /\ EVEN ((q + 1) * H) /\ EVEN (q * H + 2 * h)` by
    asm_rewrite_tac [EVEN_ADD, EVEN_MULT, EVEN_DOUBLE] >>
  `(0 : real) < &H` by simp [] >>
  `(2 * h : num) < H` by simp [Abbr `H`] >>
  `(q + 1) * H = q * H + H` by simp [RIGHT_ADD_DISTRIB] >>
  `~(n < q * H) /\ (n = q * H <=> d = 0) /\ n < (q + 1) * H /\
   (n < q * H + 2 * h <=> d < 2 * h) /\
   (n = q * H + 2 * h <=> d = 2 * h)` by decide_tac >>
  qpat_x_assum `(q + 1) * H = _` kall_tac >>
  `(&(q * H + 2 * h) : real) = (&q + 1 / 2) * &H` by
    (qunabbrev_tac `H` >>
     rewrite_tac [GSYM REAL_OF_NUM_ADD, GSYM REAL_OF_NUM_MUL] >>
     MATCH_ACCEPT_TAC (RealField.REAL_FIELD
       ``(q : real) * (4 * h) + 2 * h = (q + 1 / 2) * (4 * h)``)) >>
  drule degenerate_odd_compare >>
  disch_then (fn th => MAP_EVERY (mp_tac o (fn m => Q.SPEC m th))
    [`q * H`, `(q + 1) * H`, `q * H + 2 * h`]) >>
  qpat_assum `(0 : real) < &H` (fn th =>
    asm_simp_tac bool_ss
      [GSYM REAL_OF_NUM_MUL, MATCH_MP REAL_LT_RMUL th, REAL_EQ_RMUL,
       REAL_LT_IMP_NE, REAL_NOT_LT])
QED

Theorem degenerate_circuit_index[local]:
  0 < y /\ &q <= y /\ y < &(q + 1) /\
  (y = &q <=> d = 0) /\
  (y < &q + 1 / 2 <=> d < 2 * h) /\
  (y = &q + 1 / 2 <=> d = 2 * h) /\ 0 < h /\
  r = smtfp_circuit_round mode sign q d (4 * h) /\
  y <= &P - 1 /\
  nearest = (mode = RNE \/ mode = RNA) /\
  outward = smtfp_word_round_increment mode sign F F T ==>
  r < P /\
  (if nearest then
     &r - 1 / 2 <= y /\ y <= &r + 1 / 2 /\
     (mode = RNE /\ (y = &r - 1 / 2 \/ y = &r + 1 / 2) ==> EVEN r) /\
     (mode = RNA ==> y < &r + 1 / 2)
   else if outward then &r - 1 < y /\ y <= &r
   else &r <= y /\ y < &r + 1)
Proof
  strip_tac >>
  `q < P /\ (q + 1 = P ==> y = &q)` by
    (conj_tac
     >- (spose_not_then assume_tac >>
         `(&P : real) <= &q` by simp [REAL_OF_NUM_LE] >>
         qpat_assum `(&P : real) <= &q` mp_tac >>
         qpat_assum `&q <= y` mp_tac >>
         qpat_assum `y <= &P - 1` mp_tac >>
         realLib.REAL_ARITH_TAC) >>
     strip_tac >>
     `(&P : real) = &q + 1` by simp [REAL_OF_NUM_ADD] >>
     qpat_assum `(&P : real) = &q + 1` mp_tac >>
     qpat_assum `&q <= y` mp_tac >>
     qpat_assum `y <= &P - 1` mp_tac >>
     realLib.REAL_ARITH_TAC) >>
  `d <> 0 ==> q + 1 < P` by
    (strip_tac >> `q + 1 <> P` by metis_tac [] >> decide_tac) >>
  `2 * h <= d <=> &q + 1 / 2 <= y` by
    (rewrite_tac [GSYM NOT_LESS, GSYM REAL_NOT_LT] >>
     asm_rewrite_tac []) >>
  `2 * h < d <=> &q + 1 / 2 < y` by
    (CONV_TAC
       (LAND_CONV (REWR_CONV
          (DECIDE ``((a : num) < b) <=> ~(b < a \/ b = a)``)) THENC
        RAND_CONV (REWR_CONV
          (REAL_ARITH ``((a : real) < b) <=> ~(b < a \/ b = a)``))) >>
     asm_rewrite_tac []) >>
  `4 * h = 2 * d <=> d = 2 * h` by decide_tac >>
  `4 * h < 2 * d <=> 2 * h < d` by decide_tac >>
  `4 * h <= 2 * d <=> 2 * h <= d` by decide_tac >>
  `&q + 1 / 2 = y <=> d = 2 * h` by
    (CONV_TAC (LAND_CONV SYM_CONV) >> asm_rewrite_tac []) >>
  qabbrev_tac `up = (y <> &q /\
    (if nearest then &q + 1 / 2 < y \/
       y = &q + 1 / 2 /\ (mode = RNA \/ ODD q)
     else outward))` >>
  `r = q + if up then 1 else 0` by
    (qunabbrev_tac `up` >>
     qpat_assum `r = _` (fn th => once_rewrite_tac [th]) >>
     Cases_on `mode` >>
     asm_simp_tac bool_ss
       [smtfp_circuit_round_def, smtfp_circuit_round_up_def,
        smtfp_word_round_increment_def, TypeBase.case_def_of ``:smt_rounding``,
        TypeBase.distinct_of ``:smt_rounding``, REAL_LE_LT]) >>
  `up ==> d <> 0` by
    (qunabbrev_tac `up` >> asm_rewrite_tac [] >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  conj_tac
  >- (qpat_assum `r = q + _` (fn th => rewrite_tac [th]) >>
      Cases_on `up` >> asm_rewrite_tac [ADD_CLAUSES] >> metis_tac []) >>
  MAP_EVERY (fn p => qpat_x_assum p mp_tac)
    [`&q <= y`, `y < &(q + 1)`, `Abbrev _`, `r = q + _`] >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  rewrite_tac [markerTheory.Abbrev_def] >> rpt strip_tac >>
  Cases_on `up` >> Cases_on `nearest` >> Cases_on `outward` >>
  Cases_on `mode` >>
  FULL_SIMP_TAC bool_ss
    [ADD_CLAUSES, GSYM REAL_OF_NUM_ADD, EVEN_ODD, ODD_ADD,
     EVAL ``ODD 1``, TypeBase.distinct_of ``:smt_rounding``] >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem degenerate_word_grid[local]:
  3 <= dimindex (:'s) /\
  q = w2n (kept : 's word) DIV 4 /\ d = w2n kept MOD 4 /\
  r = smtfp_circuit_round mode sign q d 4 ==>
  (smtfp_word_round_degenerate_grid mode sign kept : 't word) = n2w r
Proof
  strip_tac >>
  `w2n (smtfp_word_round_sum mode sign kept) =
   smtfp_circuit_round mode sign (w2n kept DIV 4) (w2n kept MOD 4) 4` by
    (MATCH_MP_TAC smtfp_word_round_sum_exact >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac [smtfp_word_round_degenerate_grid_def, w2w_def]
QED

Theorem degenerate_scaled_sig[local]:
  dimindex (:'w) = 1 /\
  y = x / ulp (:'t # 'w) /\ z = x * 2 pow (b + dimindex (:'t) + 3) / 2 pow a
  ==>
  (a <= b ==> z = y * &(4 * 2 ** (b - a + 2))) /\
  (b <= a ==> z * 2 pow (a - b) = 16 * y)
Proof
  strip_tac >>
  `z * 2 pow a = 16 * y * 2 pow b` by
    (simp [degenerate_thresholds, POW_ADD, pow] >>
     irule (RealField.REAL_FIELD
       ``(p:real) <> 0 /\ q <> 0 ==>
         x * (p * r * 8) / q * q = 16 * (x / (2 / r)) * p``) >>
     simp []) >>
  conj_tac
  >- (strip_tac >>
      `b = a + (b - a)` by decide_tac >>
      `(2 : real) pow b = 2 pow a * 2 pow (b - a)` by
        metis_tac [POW_ADD] >>
      `(2 : real) pow a <> 0` by simp [] >>
      `z = 16 * y * 2 pow (b - a)` by
        (qpat_x_assum `z * _ = _` mp_tac >>
         qpat_x_assum `(2 : real) pow b = _` (fn th =>
           PURE_REWRITE_TAC [th]) >>
         ONCE_REWRITE_TAC [RealField.REAL_FIELD
            ``16 * y * (p * k) = (16 * y * k) * (p : real)``] >>
         asm_simp_tac bool_ss [REAL_EQ_RMUL]) >>
      pop_assum SUBST1_TAC >>
      rewrite_tac [GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW,
                   POW_ADD, POW_2] >>
      MATCH_ACCEPT_TAC (RealField.REAL_FIELD
        ``16 * y * (p : real) = y * (4 * (p * (2 * 2)))``)) >>
  strip_tac >>
  `a = b + (a - b)` by decide_tac >>
  `(2 : real) pow a = 2 pow b * 2 pow (a - b)` by
    metis_tac [POW_ADD] >>
  `(2 : real) pow b <> 0` by simp [] >>
  qpat_x_assum `z * _ = _` mp_tac >>
  qpat_x_assum `(2 : real) pow a = _` (fn th => PURE_REWRITE_TAC [th]) >>
  ONCE_REWRITE_TAC [RealField.REAL_FIELD
     ``z * (p * k) = (z * k) * (p : real)``] >>
  asm_simp_tac bool_ss [REAL_EQ_RMUL]
QED

Theorem degenerate_sticky_thresholds[local]:
  smtfp_round_to_odd t n z /\ P = 2 ** t /\ 0 < t /\
  8 * P <= n /\ n < 16 * P /\
  (a <= b ==> z = y * &(4 * 2 ** (b - a + 2))) /\
  (b <= a ==> z * 2 pow (a - b) = 16 * y) /\ 0 < y ==>
  (&P - 1 / 4 <= y <=> b < a \/ a = b /\ 16 * P - 4 <= n) /\
  (&P - 1 / 2 < y <=> b < a \/ a = b /\ 16 * P - 8 < n) /\
  (&P - 1 < y <=> b < a \/ a = b /\ 16 * P - 16 < n)
Proof
  strip_tac >>
  `2 <= P` by simp [EXP_BASE_LE_MONO] >>
  `(2 : real) <= &P` by simp [REAL_OF_NUM_LE] >>
  qpat_x_assum `P = 2 ** t` kall_tac >>
  `4 <= 16 * P /\ 8 <= 16 * P /\ 16 <= 16 * P` by decide_tac >>
  `!m. EVEN m ==>
     (&m <= z <=> m <= n) /\ (&m < z <=> m < n) /\ (z < &m <=> n < m)` by
    (gen_tac >> disch_tac >>
     `z < &m <=> n < m` by metis_tac [degenerate_odd_compare] >>
     `z <= &m <=> n <= m` by metis_tac [degenerate_odd_compare] >>
     metis_tac [NOT_LESS, NOT_LESS_EQUAL, REAL_NOT_LT, REAL_NOT_LE]) >>
  pop_assum (fn th => MAP_EVERY (mp_tac o (fn m => Q.SPEC m th))
    [`8 * P`, `16 * P`, `16 * P - 4`, `16 * P - 8`, `16 * P - 16`]) >>
  asm_simp_tac bool_ss [EVEN_MULT, EVEN_SUB, REAL_OF_NUM_SUB,
    GSYM REAL_OF_NUM_MUL, EVAL ``EVEN 4``, EVAL ``EVEN 8``,
    EVAL ``EVEN 16``] >>
  ntac 5 (disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  Cases_on `a = b`
  >- (`z = 16 * y` by
        (qpat_x_assum `b <= a ==> _` mp_tac >> simp []) >>
      `(&P - 1 / 4 <= y <=> 16 * &P - 4 <= z) /\
       (&P - 1 / 2 < y <=> 16 * &P - 8 < z) /\
       (&P - 1 < y <=> 16 * &P - 16 < z)` by
        (qpat_assum `z = 16 * y` (fn th => PURE_REWRITE_TAC [th]) >>
         realLib.REAL_ARITH_TAC) >>
      `~(b < a)` by decide_tac >>
      asm_rewrite_tac []) >>
  Cases_on `a < b`
  >- (`z < 16 * &P` by metis_tac [] >>
      `(2 : real) pow 3 <= 2 pow (b - a + 2)` by
        (irule REAL_POW_MONO >> simp [] >> decide_tac) >>
      `(32 : real) <= &(4 * 2 ** (b - a + 2))` by
        (rewrite_tac [GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW] >>
         qpat_assum `(2 : real) pow 3 <= _` mp_tac >>
         rewrite_tac [EVAL ``(2 : real) pow 3``] >>
         realLib.REAL_ARITH_TAC) >>
      `32 * y <= z` by
        (qpat_x_assum `a <= b ==> _` mp_tac >>
         impl_tac >- decide_tac >>
         disch_then SUBST1_TAC >>
         CONV_TAC (LAND_CONV (REWR_CONV REAL_MUL_COMM)) >>
         simp [REAL_LE_LMUL]) >>
      `~(b < a)` by decide_tac >>
      asm_rewrite_tac [] >>
      MAP_EVERY (fn tm => qpat_assum tm mp_tac)
        [`32 * y <= z`, `z < 16 * &P`, `(2 : real) <= &P`] >>
      realLib.REAL_ARITH_TAC) >>
  `8 * &P <= z` by metis_tac [] >>
  `(2 : real) <= 2 pow (a - b)` by
    (`(2 : real) pow 1 <= 2 pow (a - b)` by
       (irule REAL_POW_MONO >> simp [] >> decide_tac) >>
     fs [POW_1]) >>
  `0 < z` by
    (MAP_EVERY (fn tm => qpat_assum tm mp_tac)
       [`8 * &P <= z`, `(2 : real) <= &P`] >> realLib.REAL_ARITH_TAC) >>
  `2 * z <= 16 * y` by
    (qpat_x_assum `b <= a ==> _` mp_tac >>
     impl_tac >- decide_tac >>
     disch_then (SUBST1_TAC o SYM) >>
     CONV_TAC (LAND_CONV (REWR_CONV REAL_MUL_COMM)) >>
     simp [REAL_LE_LMUL]) >>
  `b < a` by decide_tac >>
  asm_rewrite_tac [] >>
  MAP_EVERY (fn tm => qpat_assum tm mp_tac)
    [`2 * z <= 16 * y`, `8 * &P <= z`] >>
  realLib.REAL_ARITH_TAC
QED

Theorem degenerate_word_thresholds[local]:
  dimword (:'s) = 32 * P /\ 0 < P /\ n = w2n (sig : 's word) /\
  w2i (exp : 'c word) = &a - &b /\ top = (n2w (16 * P) : 's word) /\
  (&P - 1 / 4 <= y <=> b < a \/ a = b /\ 16 * P - 4 <= n) /\
  (&P - 1 / 2 < y <=> b < a \/ a = b /\ 16 * P - 8 < n) /\
  (&P - 1 < y <=> b < a \/ a = b /\ 16 * P - 16 < n) ==>
  (0w < exp \/ exp = 0w /\ top - 4w <=+ sig <=> &P - 1 / 4 <= y) /\
  (0w < exp \/ exp = 0w /\ top - 8w <+ sig <=> &P - 1 / 2 < y) /\
  (0w < exp \/ exp = 0w /\ top - 16w <+ sig <=> &P - 1 < y)
Proof
  strip_tac >>
  `(0w < exp <=> b < a) /\ (exp = 0w <=> a = b)` by
    (rewrite_tac [WORD_LTi, GSYM w2i_eq_0, word_0_w2i] >>
     asm_rewrite_tac [] >> intLib.ARITH_TAC) >>
  `16 * P < dimword (:'s)` by decide_tac >>
  `!k. k <= 16 * P ==> w2n (top - n2w k) = 16 * P - k` by
    (rpt strip_tac >>
     `top = n2w (16 * P - k) + n2w k` by
       (asm_rewrite_tac [word_add_n2w] >> AP_TERM_TAC >> decide_tac) >>
     pop_assum (fn th => rewrite_tac [th, WORD_ADD_SUB]) >>
     `16 * P - k < dimword (:'s)` by decide_tac >>
     qpat_assum `16 * P - k < dimword (:'s)` (fn th =>
       rewrite_tac [w2n_n2w, MATCH_MP LESS_MOD th])) >>
  `4 <= 16 * P /\ 8 <= 16 * P /\ 16 <= 16 * P` by decide_tac >>
  qpat_x_assum `top = _` kall_tac >>
  qpat_x_assum `n = _` (assume_tac o SYM) >>
  asm_simp_tac bool_ss [WORD_LO, WORD_LS]
QED

Theorem degenerate_word_index[local]:
  3 <= dimindex (:'s) /\ 0 < y /\ y <= &(dimword (:'t)) - 1 /\
  n = w2n (sig : 's word) /\ k = w2n (amount : 'c word) /\ h = 2 ** k /\
  smtfp_round_to_odd t n (y * &(4 * h)) /\
  nearest = (mode = RNE \/ mode = RNA) /\
  outward = smtfp_word_round_increment mode sign F F T ==>
  ?r. (smtfp_word_round_degenerate_grid mode sign
         (smtfp_word_jam_bv sig amount) : 't word) = n2w r /\
      r < dimword (:'t) /\
      (if nearest then
         &r - 1 / 2 <= y /\ y <= &r + 1 / 2 /\
         (mode = RNE /\ (y = &r - 1 / 2 \/ y = &r + 1 / 2) ==> EVEN r) /\
         (mode = RNA ==> y < &r + 1 / 2)
       else if outward then &r - 1 < y /\ y <= &r
       else &r <= y /\ y < &r + 1)
Proof
  strip_tac >>
  qabbrev_tac `q = n DIV (4 * h)` >>
  qabbrev_tac `d = n MOD (4 * h)` >>
  qabbrev_tac `r = smtfp_circuit_round mode sign q d (4 * h)` >>
  qexists_tac `r` >> conj_tac
  >- (irule degenerate_word_grid >>
      simp [smtfp_word_jam_bv_exact] >>
      qunabbrev_tac `r` >> qunabbrev_tac `q` >> qunabbrev_tac `d` >>
      `4 * h = 2 ** (k + 2)` by simp [EXP_ADD] >>
      qpat_assum `4 * h = _` (fn th => rewrite_tac [th]) >>
      mp_tac (Q.INST [`n` |-> `n`, `d` |-> `k`, `k` |-> `2`]
        smtfp_jam_round) >>
      simp []) >>
  `&q <= y /\ y < &(q + 1) /\ (y = &q <=> d = 0) /\
   (y < &q + 1 / 2 <=> d < 2 * h) /\ (y = &q + 1 / 2 <=> d = 2 * h)` by
    (irule degenerate_circuit_cell >> conj_tac >- simp [] >>
     qexistsl [`n`, `t`] >>
     asm_simp_tac bool_ss [Abbr `q`, Abbr `d`]) >>
  irule degenerate_circuit_index >> simp [] >>
  qexistsl [`d`, `h`, `q`, `sign`] >>
  asm_simp_tac bool_ss [Abbr `r`] >> simp []
QED

Theorem degenerate_choice_empty[local]:
  &P - 1 < y /\ P = 2 ** dimindex (:'t) ==>
  closest_such p
    {f : ('t,'w) float | float_is_finite f /\
                         f.Sign = sign /\ y <= &(w2n f.Significand)} sx =
    (@f : ('t,'w) float. F)
Proof
  strip_tac >>
  `!n. n < P ==> (&n : real) <= &P - 1` by
    (rpt strip_tac >> `n + 1 <= P` by decide_tac >>
     `(&(n + 1) : real) <= &P` by simp [REAL_OF_NUM_LE] >>
     pop_assum mp_tac >> rewrite_tac [GSYM REAL_OF_NUM_ADD] >>
     realLib.REAL_ARITH_TAC) >>
  `!f : ('t,'w) float. ~(y <= &(w2n f.Significand))` by
    (gen_tac >>
     `w2n f.Significand < P` by simp [GSYM dimword_def, w2n_lt] >>
     qpat_assum `!n. n < P ==> _` (qspec_then `w2n f.Significand` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     qpat_assum `&P - 1 < y` mp_tac >> realLib.REAL_ARITH_TAC) >>
  simp [closest_such_def, is_closest_def]
QED

Theorem degenerate_correct_record[local]:
  (if float_is_zero <| Sign := sign; Exponent := e; Significand := f |> then
     if sign = 1w then float_minus_zero (:'t # 'w)
     else float_plus_zero (:'t # 'w)
   else <| Sign := sign; Exponent := (e : 'w word); Significand := f |>) =
  <| Sign := sign; Exponent := e; Significand := f |>
Proof
  `(-1w : word1) = 1w` by EVAL_TAC >>
  Cases_on `e = 0w` >> Cases_on `f = 0w` >>
  wordsLib.Cases_on_word_value `sign` >>
  simp [float_is_zero, float_minus_zero_def, float_negate_def,
        float_plus_zero_def]
QED

Theorem degenerate_empty_bits[local]:
  (let (s,e,f) = smtfp_word_round_degenerate_empty sign in
     smtfp_bits s (e : 'w word) (f : 't word)) =
  SmtFp (canon
    (let f = (@f : ('t,'w) float. F) in
       if float_is_zero f then
         if sign = 1w then float_minus_zero (:'t # 'w)
         else float_plus_zero (:'t # 'w)
       else f))
Proof
  simp [smtfp_word_round_degenerate_empty_def, LET_THM,
        smtfp_bits_def, float_is_zero] >>
  qabbrev_tac `f = (@f : ('t,'w) float. F)` >>
  Cases_on `f` >>
  gvs [float_component_equality] >>
  `(-1w : word1) = 1w` by EVAL_TAC >>
  wordsLib.Cases_on_word_value `sign` >>
  simp [float_minus_zero_def, float_plus_zero_def, float_negate_def] >>
  IF_CASES_TAC >> fs [float_component_equality] >>
  AP_TERM_TAC >> AP_TERM_TAC >>
  simp [float_component_equality, float_accessors]
QED

Theorem degenerate_selected_index[local]:
  dimindex (:'w) = 1 /\ 0 < y /\ r < dimword (:'t) /\
  nearest = (mode = RNE \/ mode = RNA) /\
  (if nearest then
     (r <> 0 ==> &r - 1 / 2 <= y) /\
     (r + 1 < dimword (:'t) ==> y <= &r + 1 / 2) /\
     (mode = RNE /\
       (r <> 0 /\ y = &r - 1 / 2 \/
        r + 1 < dimword (:'t) /\ y = &r + 1 / 2) ==> EVEN r) /\
     (mode = RNA /\ r + 1 < dimword (:'t) ==> y < &r + 1 / 2)
   else if outward then &r - 1 < y /\ y <= &r
   else &r <= y /\ (r + 1 < dimword (:'t) ==> y < &r + 1)) /\
  sx = (if sign = 0w then y else -y) * ulp (:'t # 'w) /\
  f = closest_such
        (\f. if mode = RNE then EVEN (w2n f.Significand)
             else mode <> RNA \/ y <= &(w2n f.Significand))
        {f | float_is_finite f /\
             (if nearest then T
              else if outward then f.Sign = sign /\ y <= &(w2n f.Significand)
              else (mode = RTZ \/ f.Sign = sign) ==>
                   &(w2n f.Significand) <= y)}
        sx ==>
  (if float_is_zero f then
     if sign = 1w then float_minus_zero (:'t # 'w)
     else float_plus_zero (:'t # 'w)
   else f) =
  <| Sign := sign; Exponent := 0w; Significand := n2w r |>
Proof
  strip_tac >>
  qpat_assum `f = closest_such _ _ _` (fn th =>
    let
      val candidates = rand (rator (rhs (concl th)))
      val law = Q.INST
        [`E` |-> `\same n. if nearest then T
          else if outward then same /\ y <= &n
          else (mode = RTZ \/ same) ==> &n <= y`,
         `p` |-> `\n. if mode = RNE then EVEN n else mode <> RNA \/ y <= &n`]
        degenerate_select
    in
      mp_tac (INST [mk_var ("candidates", type_of candidates) |-> candidates]
        law)
    end) >>
  impl_tac
  >- (asm_simp_tac bool_ss [] >>
      Cases_on `nearest`
      >- (fs [] >>
          qx_genl_tac [`n`, `same`] >> strip_tac >>
          mp_tac (Q.INST [`N` |-> `dimword (:'t)`]
            degenerate_nearest_distance) >>
          impl_tac >- asm_rewrite_tac [] >>
          strip_tac >> asm_rewrite_tac [] >>
          Cases_on `mode = RNE` >> fs [EVEN_ADD] >>
          TRY (qpat_assum `n + 1 = r` (fn th =>
                 qpat_assum `EVEN r` (mp_tac o REWRITE_RULE [GSYM th])) >>
               asm_simp_tac bool_ss
                 [EVEN_ADD, EVAL ``EVEN 1``, EVAL ``EVEN 0``] >>
               NO_TAC) >>
          TRY (qpat_assum `r + 1 = n` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
               asm_simp_tac bool_ss [EVEN_ADD, EVAL ``EVEN 1``] >> NO_TAC) >>
          TRY (`(&n : real) + 1 = &r` by
                 (rewrite_tac [REAL_OF_NUM_ADD, REAL_OF_NUM_EQ] >> simp []) >>
               MAP_EVERY (fn tm => qpat_assum tm mp_tac)
                 [`(&n : real) + 1 = &r`, `y = &r - 1 / 2`] >>
               realLib.REAL_ARITH_TAC >> NO_TAC) >>
          `r + 1 < dimword (:'t)` by asm_rewrite_tac [] >>
          `y < &r + 1 / 2` by metis_tac [] >> fs []) >>
      `mode <> RNE /\ mode <> RNA` by metis_tac [] >>
      let
        fun directed flag same quantifiers =
          fs [] >> quantifiers >> strip_tac >>
          mp_tac (SIMP_RULE bool_ss [REAL_OF_NUM_ADD] (Q.INST
            [`N` |-> `dimword (:'t)`, `outward` |-> flag, `same` |-> same]
            degenerate_directed_distance)) >>
          impl_tac
          >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
              strip_tac >>
              qpat_assum `(mode = RTZ \/ same) ==> _` MATCH_MP_TAC >>
              asm_rewrite_tac []) >>
          disch_then ACCEPT_TAC
      in
        Cases_on `outward`
        >- directed `T` `T` (qx_gen_tac `n`) >>
        directed `F` `same` (qx_genl_tac [`n`, `same`])
      end) >>
  disch_then ACCEPT_TAC
QED

Theorem degenerate_above_grid[local]:
  dimindex (:'w) = 1 /\ P = 2 ** dimindex (:'t) /\ 0 < y /\ &P - 1 < y /\
  x = y * ulp (:'t # 'w) /\ nearest = (mode = RNE \/ mode = RNA) /\
  outward = smtfp_word_round_increment mode sign F F T ==>
  (let (s,e,f) =
      if nearest /\ &P - 1 / 4 <= y \/ outward /\ &P - 1 / 2 < y then
        (sign, UINT_MAXw, 0w)
      else if outward then smtfp_word_round_degenerate_empty sign
      else (sign, 0w, UINT_MAXw)
   in smtfp_bits s e f) =
  (SmtFp (canon (smt_float_round mode (sign = 1w)
      (if sign = 0w then x else -x))) : ('t,'w) smtfp)
Proof
  strip_tac >>
  qabbrev_tac `sx = (if sign = 0w then y else -y) * ulp (:'t # 'w)` >>
  `(if sign = 0w then x else -x) = sx` by
    (qunabbrev_tac `sx` >> Cases_on `sign = 0w` >> simp [REAL_MUL_LNEG]) >>
  simp_tac bool_ss [smt_float_round_def, LET_THM] >>
  qpat_x_assum `_ = (sx : real)` (fn th => rewrite_tac [th]) >>
  qpat_assum `Abbrev (sx = _)` (assume_tac o
    REWRITE_RULE [markerTheory.Abbrev_def]) >>
  mp_tac degenerate_round_choices >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (fn th => PURE_REWRITE_TAC [th]) >>
  qabbrev_tac `overflow =
    (nearest /\ &P - 1 / 4 <= y \/ outward /\ &P - 1 / 2 < y)` >>
  Cases_on `overflow`
  >- (rewrite_tac [COND_CLAUSES, degenerate_correct_record] >>
      CONV_TAC (REDEPTH_CONV (pairLib.PAIRED_BETA_CONV ORELSEC BETA_CONV)) >>
      rewrite_tac [smtfp_bits_def]) >>
  rewrite_tac [COND_CLAUSES] >>
  qabbrev_tac `directed_top = (~nearest /\ &P - 1 / 2 < y)` >>
  Cases_on `directed_top`
  >- (`~outward` by
        (qpat_x_assum `Abbrev (F = _)` mp_tac >>
         qpat_x_assum `Abbrev (T = _)` mp_tac >>
         rewrite_tac [markerTheory.Abbrev_def] >> metis_tac []) >>
      qpat_assum `~outward` (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) >>
      rewrite_tac [COND_CLAUSES, degenerate_correct_record] >>
      CONV_TAC (REDEPTH_CONV (pairLib.PAIRED_BETA_CONV ORELSEC BETA_CONV)) >>
      rewrite_tac [smtfp_bits_def]) >>
  rewrite_tac [COND_CLAUSES] >>
  Cases_on `outward`
  >- (`~nearest` by
        (Cases_on `mode` >> fs [smtfp_word_round_increment_def]) >>
      qpat_assum `~nearest` (fn th => PURE_REWRITE_TAC [th, COND_CLAUSES]) >>
      qpat_assum `&P - 1 < y` (fn th =>
        qpat_assum `P = 2 ** dimindex (:'t)` (fn pth =>
          PURE_REWRITE_TAC
            [MATCH_MP degenerate_choice_empty (CONJ th pth)])) >>
      mp_tac degenerate_empty_bits >>
      rewrite_tac [LET_THM] >>
      CONV_TAC (DEPTH_CONV BETA_CONV) >>
      rewrite_tac []) >>
  rewrite_tac [COND_CLAUSES] >>
  CONV_TAC (REDEPTH_CONV (pairLib.PAIRED_BETA_CONV ORELSEC BETA_CONV)) >>
  rewrite_tac [smtfp_bits_def] >>
  qabbrev_tac `r = P - 1` >>
  `0 < P` by simp [] >>
  `r + 1 = P /\ r < dimword (:'t)` by
    (fs [Abbr `r`, dimword_def] >> decide_tac) >>
  `(&r : real) = &P - 1` by simp [Abbr `r`, REAL_OF_NUM_SUB] >>
  `(UINT_MAXw : 't word) = n2w r` by
    simp [word_T_def, wordsTheory.UINT_MAX_def, dimword_def, Abbr `r`] >>
  qpat_x_assum `(UINT_MAXw : 't word) = _` (fn th => rewrite_tac [th]) >>
  AP_TERM_TAC >> AP_TERM_TAC >> sym_tac >>
  `r + 1 = dimword (:'t)` by
    (qpat_assum `r + 1 = P` (fn th => PURE_REWRITE_TAC [th, dimword_def]) >>
     first_assum ACCEPT_TAC) >>
  `~(r + 1 < dimword (:'t))` by
    (pop_assum (fn th => rewrite_tac [th, DECIDE ``!(n : num). ~(n < n)``])) >>
  `(&r : real) < y` by
    (qpat_assum `(&r : real) = _` (fn th => PURE_REWRITE_TAC [th]) >>
     first_assum ACCEPT_TAC) >>
  `&r <= y /\ &r - 1 / 2 <= y /\ y <> &r - 1 / 2` by
    (qpat_assum `(&r : real) < y` mp_tac >> realLib.REAL_ARITH_TAC) >>
  irule degenerate_selected_index >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`mode`, `nearest`, `F`, `sx`, `y`] >>
  rewrite_tac [COND_CLAUSES] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  Cases_on `nearest` >>
  qpat_assum `~(r + 1 < dimword (:'t))` (fn width =>
    qpat_assum `y <> &r - 1 / 2` (fn tie =>
      qpat_assum `&r - 1 / 2 <= y` (fn lower =>
        qpat_assum `&r <= y` (fn bound =>
          rewrite_tac [COND_CLAUSES, width, tie, lower, bound]))))
QED

Theorem smtfp_word_round_degenerate_fields_exact:
  dimindex (:'w) = 1 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  2 ** (dimindex (:'t) + 3) <= w2n (sig : 's word) /\
  w2n sig < 2 ** (dimindex (:'t) + 4) /\
  w2i (exp : 'c word) = &a - &b /\ b <= words$INT_MAX (:'c) /\
  dimindex (:'t) + 3 < dimword (:'c) /\ 0 < x /\
  smtfp_round_to_odd (dimindex (:'t)) (w2n sig)
    (x * 2 pow (b + dimindex (:'t) + 3) / 2 pow a) ==>
  (let (s,e,f) = smtfp_word_round_degenerate_fields mode sign sig exp in
     smtfp_bits s e f) =
  (SmtFp (canon (smt_float_round mode (sign = 1w)
      (if sign = 0w then x else -x))) : ('t,'w) smtfp)
Proof
  strip_tac >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `P = 2 ** t` >>
  qabbrev_tac `n = w2n sig` >>
  qabbrev_tac `y = x / ulp (:'t # 'w)` >>
  qabbrev_tac `z = x * 2 pow (b + t + 3) / 2 pow a` >>
  qabbrev_tac `top = n2w (2 ** (t + 4)) : 's word` >>
  `0 < t /\ P = dimword (:'t) /\ P = 2 ** dimindex (:'t)` by
    simp [Abbr `t`, Abbr `P`, dimword_def] >>
  `0 < P` by (qunabbrev_tac `P` >> simp []) >>
  `2 ** (t + 3) = 8 * P /\ 2 ** (t + 4) = 16 * P /\
   dimword (:'s) = 32 * P` by
    (qunabbrev_tac `P` >>
     qpat_assum `dimindex (:'s) = t + 5` (fn th =>
       rewrite_tac [dimword_def, th, EXP_ADD]) >>
     simp_tac bool_ss
       [EVAL ``2n ** 3``, EVAL ``2n ** 4``, EVAL ``2n ** 5``,
        AC MULT_ASSOC MULT_COMM]) >>
  `8 * P <= n /\ n < 16 * P` by fs [] >>
  `0 < y /\ x = y * ulp (:'t # 'w)` by
    simp [Abbr `y`, REAL_LT_DIV, REAL_DIV_RMUL] >>
  `(a <= b ==> z = y * &(4 * 2 ** (b - a + 2))) /\
   (b <= a ==> z * 2 pow (a - b) = 16 * y)` by
    (irule degenerate_scaled_sig >> simp [Abbr `t`, Abbr `y`, Abbr `z`]) >>
  `(&P - 1 / 4 <= y <=> b < a \/ a = b /\ 16 * P - 4 <= n) /\
   (&P - 1 / 2 < y <=> b < a \/ a = b /\ 16 * P - 8 < n) /\
   (&P - 1 < y <=> b < a \/ a = b /\ 16 * P - 16 < n)` by
    (irule degenerate_sticky_thresholds >> asm_rewrite_tac [] >>
     qexistsl [`t`, `z`] >>
     asm_simp_tac bool_ss [Abbr `P`, Abbr `t`]) >>
  `(0w < exp \/ exp = 0w /\ top - 4w <=+ sig <=> &P - 1 / 4 <= y) /\
   (0w < exp \/ exp = 0w /\ top - 8w <+ sig <=> &P - 1 / 2 < y) /\
   (0w < exp \/ exp = 0w /\ top - 16w <+ sig <=> &P - 1 < y)` by
    (irule degenerate_word_thresholds >> asm_rewrite_tac [] >>
     conj_tac
     >- metis_tac [markerTheory.Abbrev_def] >>
     qexistsl [`a`, `b`, `n`] >> simp [Abbr `n`]) >>
  simp_tac bool_ss [smtfp_word_round_degenerate_fields_def, LET_THM] >>
  BETA_TAC >>
  qpat_assum `Abbrev (t = _)` (fn th =>
    rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (top = _)` (fn th =>
    rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  MAP_EVERY (fn p => qpat_assum p (fn th => once_rewrite_tac [th]))
    [`(0w < exp \/ _ <=> &P - 1 / 4 <= y)`,
     `(0w < exp \/ _ <=> &P - 1 / 2 < y)`,
     `(0w < exp \/ _ <=> &P - 1 < y)`] >>
  qabbrev_tac `nearest = (mode = RNE \/ mode = RNA)` >>
  qabbrev_tac `outward = smtfp_word_round_increment mode sign F F T` >>
  Cases_on `&P - 1 < y`
  >- (qpat_assum `&P - 1 < y` (fn th => rewrite_tac [th]) >>
      MATCH_MP_TAC
        (CONV_RULE (RAND_CONV (SIMP_CONV bool_ss [LET_THM]))
          degenerate_above_grid) >>
      rpt conj_tac >>
      (first_assum ACCEPT_TAC ORELSE
       simp_tac bool_ss [Abbr `nearest`, Abbr `outward`])) >>
  `~(&P - 1 / 4 <= y) /\ ~(&P - 1 / 2 < y) /\ y <= &P - 1` by
    (qpat_assum `~(&P - 1 < y)` mp_tac >> realLib.REAL_ARITH_TAC) >>
  `a <= b` by fs [NOT_LESS] >>
  MAP_EVERY (fn tm => qpat_assum tm (fn th => rewrite_tac [th]))
    [`~(&P - 1 / 4 <= y)`, `~(&P - 1 / 2 < y)`, `~(&P - 1 < y)`] >>
  `4 < dimword (:'c)` by decide_tac >>
  `w2n (2w - exp) = b - a + 2` by
    (irule degenerate_word_shift >> asm_rewrite_tac [] >>
     qexistsl [`a`, `b`] >> asm_rewrite_tac []) >>
  `3 <= dimindex (:'s)` by decide_tac >>
  `y <= &(dimword (:'t)) - 1` by metis_tac [] >>
  `y * &(4 * 2 ** (b - a + 2)) = z` by metis_tac [] >>
  `?r. (smtfp_word_round_degenerate_grid mode sign
          (smtfp_word_jam_bv sig (2w - exp)) : 't word) = n2w r /\
       r < dimword (:'t) /\
       (if nearest then
          &r - 1 / 2 <= y /\ y <= &r + 1 / 2 /\
          (mode = RNE /\ (y = &r - 1 / 2 \/ y = &r + 1 / 2) ==> EVEN r) /\
          (mode = RNA ==> y < &r + 1 / 2)
        else if outward then &r - 1 < y /\ y <= &r
        else &r <= y /\ y < &r + 1)` by
    (irule degenerate_word_index >> rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- simp_tac bool_ss [Abbr `nearest`]
     >- simp_tac bool_ss [Abbr `outward`]
     >- first_assum ACCEPT_TAC
     >- first_assum ACCEPT_TAC >>
     qexistsl [`2 ** (b - a + 2)`, `b - a + 2`, `n`, `t`] >>
     rpt conj_tac
     >- REFL_TAC
     >- (sym_tac >> first_assum ACCEPT_TAC)
     >- simp_tac bool_ss [Abbr `n`] >>
     asm_rewrite_tac []) >>
  qpat_assum `smtfp_word_round_degenerate_grid mode sign _ = n2w r`
    (fn th => simp_tac bool_ss
      [th, LET_THM, pairTheory.UNCURRY_DEF, smtfp_bits_def]) >>
  AP_TERM_TAC >> AP_TERM_TAC >> sym_tac >>
  qabbrev_tac `sx = (if sign = 0w then y else -y) * ulp (:'t # 'w)` >>
  `(if sign = 0w then x else -x) = sx` by
    (qunabbrev_tac `sx` >> Cases_on `sign = 0w` >> simp [REAL_MUL_LNEG]) >>
  simp_tac bool_ss [smt_float_round_def, LET_THM] >>
  qpat_assum `(if sign = 0w then x else -x) = sx` (fn th =>
    rewrite_tac [th]) >>
  `nearest = (mode = RNE \/ mode = RNA) /\
   outward = smtfp_word_round_increment mode sign F F T /\
   sx = (if sign = 0w then y else -y) * ulp (:'t # 'w)` by
    simp [Abbr `nearest`, Abbr `outward`, Abbr `sx`] >>
  drule_all degenerate_round_choices >>
  disch_then (fn th => rewrite_tac [th]) >>
  asm_rewrite_tac [] >>
  irule degenerate_selected_index >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC >>
  qexistsl [`mode`, `nearest`, `outward`, `sx`, `y`] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- asm_rewrite_tac []
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC >>
  qpat_assum `(if nearest then _ else _)` mp_tac >>
  Cases_on `nearest` >> Cases_on `outward` >> rewrite_tac [] >>
  metis_tac []
QED


Definition smtfp_word_convert_round_fields_def:
  smtfp_word_convert_round_fields mode (sign : word1) (sig : 's word)
      (exp : 'c word) (shape : 'd word) : word1 # 'w word # 't word =
    if dimindex (:'w) = 1 then
      smtfp_word_round_degenerate_fields mode sign sig exp
    else
      let (exponent, fraction) =
        smtfp_word_round_fields mode sign sig exp shape in
      (sign, exponent, fraction)
End

Definition smtfp_word_convert_round_def:
  smtfp_word_convert_round mode (sign : word1) (sig : 's word)
      (exp : 'c word) (shape : 'd word) : ('t,'w) smtfp =
    let (s, e, f) = smtfp_word_convert_round_fields mode sign sig exp shape in
    smtfp_bits s e f
End


(* The incoming significand is normalised. Its exponent is a difference of
   natural numbers so that the value is expressed using natural powers. *)
Theorem smtfp_word_convert_round_exact[local]:
  dimindex (:'j) = dimindex (:'t) + 4 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\ dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * INT_MAX (:'w) <= INT_MAX (:'c) /\
  dimindex (:'t) + 3 < dimword (:'c) /\ b <= INT_MAX (:'c) /\
  2 ** (dimindex (:'m) - 1) <= w2n (v : 'm word) /\
  w2i (exp : 'c word) = &a - &b ==>
  let x = &(w2n v) * 2 pow a / 2 pow (b + (dimindex (:'m) - 1)) in
    smtfp_word_convert_round mode sign
      (smtfp_word_convert_significand v (:'j) : 's word) exp
      (shape : 'd word) =
    (SmtFp (canon (smt_float_round mode (sign = 1w)
      (if sign = 0w then x else -x))) : ('t,'w) smtfp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  qabbrev_tac `B = words$INT_MAX (:'w)` >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `M = dimindex (:'m) - 1` >>
  qabbrev_tac `x = &(w2n v) * 2 pow a / (2 : real) pow (b + M)` >>
  `0 < w2n v` by
    (irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** M` >>
     asm_simp_tac arith_ss [ZERO_LT_EXP]) >>
  `!k. (0 : real) < 2 pow k` by
    (gen_tac >> irule realTheory.REAL_POW_LT >>
     rewrite_tac [realTheory.REAL_OF_NUM_LT] >> decide_tac) >>
  `(0 : real) < &(w2n v)` by simp [realTheory.REAL_OF_NUM_LT] >>
  `(0 : real) < x` by
    (qunabbrev_tac `x` >> MATCH_MP_TAC realTheory.REAL_LT_DIV >>
     conj_tac >- (MATCH_MP_TAC realTheory.REAL_LT_MUL >>
       conj_tac >- first_assum ACCEPT_TAC >>
       qpat_x_assum `!k. (0:real) < 2 pow k` (qspec_then `a` ACCEPT_TAC)) >>
     qpat_x_assum `!k. (0:real) < 2 pow k` (qspec_then `b + M` ACCEPT_TAC)) >>
  qabbrev_tac `sig = smtfp_word_convert_significand v (:'j) : 's word` >>
  `2 ** (t + 3) <= w2n sig /\ w2n sig < 2 ** (t + 4) /\
   smtfp_round_to_odd t (w2n sig) (&(w2n v) * 2 pow (t + 3) / 2 pow M)` by
    (mp_tac (Q.INST [`t` |-> `t`] smtfp_word_convert_significand_value) >>
     simp_tac bool_ss [LET_THM] >> BETA_TAC >> fs [Abbr `sig`, Abbr `M`,
       Abbr `t`]) >>
  `smtfp_round_to_odd t (w2n sig) (x * 2 pow (b + t + 3) / 2 pow a)` by
    (`(2 : real) pow (b + t + 3) = 2 pow b * 2 pow (t + 3)` by
       (rewrite_tac [GSYM realTheory.REAL_POW_ADD] >>
        AP_TERM_TAC >> decide_tac) >>
     `(2 : real) pow (b + M) = 2 pow b * 2 pow M` by
       MATCH_ACCEPT_TAC realTheory.REAL_POW_ADD >>
     qunabbrev_tac `x` >> asm_rewrite_tac [] >>
     `(&(w2n v) * 2 pow a / (2 pow b * 2 pow M) *
       (2 pow b * 2 pow (t + 3)) / (2 : real) pow a) =
      &(w2n v) * 2 pow (t + 3) / 2 pow M` by
       (irule (RealField.REAL_FIELD ``(a:real) <> 0 /\ b <> 0 /\ m <> 0 ==>
          y * a / (b * m) * (b * t) / a = y * t / m``) >> simp []) >>
     asm_rewrite_tac []) >>
  Cases_on `dimindex (:'w) = 1`
  >- (qunabbrev_tac `t` >>
      asm_simp_tac bool_ss [smtfp_word_convert_round_def,
        smtfp_word_convert_round_fields_def] >>
      mp_tac smtfp_word_round_degenerate_fields_exact >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  `2 <= dimindex (:'w)` by
    (`0 < dimindex (:'w)` by simp [] >> decide_tac) >>
  `smtfp_word_convert_round mode sign sig exp shape =
   (smtfp_word_round mode sign sig exp shape : ('t,'w) smtfp)` by
    (rewrite_tac [smtfp_word_convert_round_def,
       smtfp_word_convert_round_fields_def, smtfp_word_round_def, LET_THM] >>
     asm_rewrite_tac [] >>
     Cases_on `smtfp_word_round_fields mode sign sig exp shape :
         'w word # 't word` >> simp []) >>
  asm_rewrite_tac [] >>
  `words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1` by
    rewrite_tac [wordsTheory.INT_MAX_def] >>
  `0 < words$INT_MIN (:'c)` by simp [] >>
  `B < words$INT_MIN (:'c)` by decide_tac >>
  `(n2w B : 'c word) < exp <=> &B < w2i exp` by
    asm_simp_tac bool_ss [integer_wordTheory.WORD_LTi,
      integer_wordTheory.w2i_n2w_pos] >>
  Cases_on `&B < w2i exp`
  >- (`B + 1 + b <= a` by
        (qpat_x_assum `&B < _` mp_tac >>
         asm_rewrite_tac [GSYM integerTheory.INT_ADD,
           GSYM integerTheory.INT_LE] >>
         intLib.ARITH_TAC) >>
      `(2 : real) pow (B + 1) <= x` by
        (`(0 : real) < 2 pow (b + M)` by simp [] >>
         qunabbrev_tac `x` >>
         asm_simp_tac bool_ss [realTheory.REAL_LE_RDIV_EQ] >>
         `(2 : real) pow (B + 1) * 2 pow (b + M) =
          2 pow M * 2 pow (B + 1 + b)` by
           (rewrite_tac [GSYM realTheory.REAL_POW_ADD] >> AP_TERM_TAC >>
            decide_tac) >>
         asm_rewrite_tac [] >>
         MATCH_MP_TAC realTheory.REAL_LE_MUL2 >>
         conj_tac >- (irule realTheory.REAL_LT_IMP_LE >>
           qpat_x_assum `!k. (0:real) < 2 pow k`
             (qspec_then `M` ACCEPT_TAC)) >>
         conj_tac >- (irule realTheory.REAL_LT_IMP_LE >>
           qpat_x_assum `!k. (0:real) < 2 pow k`
             (qspec_then `B + 1 + b` ACCEPT_TAC)) >>
         conj_tac >- (rewrite_tac [realTheory.REAL_OF_NUM_POW,
           realTheory.REAL_OF_NUM_LE] >> first_assum ACCEPT_TAC) >>
         irule realTheory.REAL_POW_MONO >>
         asm_simp_tac arith_ss [realTheory.REAL_OF_NUM_LE]) >>
      `smtfp_word_round mode sign
        sig exp shape =
       smtfp_circuit_overflow mode (ARB : ('t,'w) smtfp) sign` by
        (irule smtfp_word_round_overflow >> fs [Abbr `B`]) >>
      `smt_float_round mode (sign = 1w) (if sign = 0w then x else -x) =
       smtfp_rep (smtfp_circuit_overflow mode (ARB : ('t,'w) smtfp) sign)` by
        (irule smtfp_round_overflow >> fs [Abbr `B`]) >>
      asm_rewrite_tac [] >> simp [canon_def, smtfp_rep_canonical]) >>
  `w2i exp <= &B` by intLib.ARITH_TAC >>
  `LOG2 (w2n sig) = t + 3` by
    (`t + 4 = SUC (t + 3)` by decide_tac >>
     metis_tac [bitTheory.LOG2_UNIQUE]) >>
  `sig <> 0w` by
    (strip_tac >> `0 < 2 ** (t + 3)` by simp [] >> fs [] >> decide_tac) >>
  `smtfp_word_round_capacity (:'t # 'w) exp
     (dimindex (:'s) - 1 - LOG2 (w2n sig))` by
    (`dimindex (:'s) - 1 - LOG2 (w2n sig) = 1` by fs [Abbr `t`] >>
     asm_simp_tac bool_ss [smtfp_word_round_capacity_def,
       integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def] >>
     rpt conj_tac >- fs [Abbr `B`] >>
     `&(b + 1) <= &words$INT_MIN (:'c) : int` by
       (rewrite_tac [integerTheory.INT_LE] >>
        `0 < words$INT_MIN (:'c)` by simp [] >>
        fs [wordsTheory.INT_MAX_def] >> decide_tac) >>
     fs [GSYM integerTheory.INT_ADD, Abbr `B`] >> intLib.ARITH_TAC) >>
  `smtfp_word_round mode sign sig exp shape =
   (SmtFp (canon (smt_float_round mode (sign = 1w)
     (if sign = 0w then &(w2n sig) * 2 pow a / 2 pow (b + t + 3)
      else -(&(w2n sig) * 2 pow a / 2 pow (b + t + 3))))) : ('t,'w) smtfp)` by
    (qunabbrev_tac `t` >> qunabbrev_tac `B` >>
     MATCH_MP_TAC smtfp_word_round_exact >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `(0 : real) <= x` by simp [realTheory.REAL_LT_IMP_LE] >>
  asm_rewrite_tac [] >> AP_TERM_TAC >> AP_TERM_TAC >>
  CONV_TAC SYM_CONV >> qunabbrev_tac `t` >>
  MATCH_MP_TAC smtfp_round_alike >> rpt conj_tac >> first_assum ACCEPT_TAC
QED


(* Normalising shifts the incoming magnitude by [b] and subtracts [b]
   from the exponent. The incoming exponent and shift fit as signed words. *)
Theorem smtfp_word_unpack_magnitude_exact[local]:
  v <> 0w /\ a <= INT_MAX (:'c) /\ dimindex (:'m) - 1 <= INT_MAX (:'c) /\
  smtfp_word_unpack_significand (n2w a : 'c word)
    (v : 'm word) = (sig, exp) ==>
  2 ** (dimindex (:'m) - 1) <= w2n sig /\
  ?b. b <= INT_MAX (:'c) /\ w2i exp = &a - &b /\
    w2n sig = w2n v * 2 ** b
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `k = dimindex (:'m) - 1` >>
  qabbrev_tac `p = LOG2 (w2n v)` >>
  `p < dimindex (:'m)` by simp [Abbr `p`, LOG2_w2n_lt] >>
  `p <= k /\ k + 1 = dimindex (:'m)` by
    (`0 < dimindex (:'m)` by simp [] >> fs [Abbr `k`] >> decide_tac) >>
  qabbrev_tac `b = k - p` >>
  `p + b = k /\ b <= k` by simp [Abbr `b`] >>
  `b <= words$INT_MAX (:'c)` by decide_tac >>
  `words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1` by
    rewrite_tac [wordsTheory.INT_MAX_def] >>
  `0 < words$INT_MIN (:'c)` by simp [] >>
  `a < words$INT_MIN (:'c) /\ b < words$INT_MIN (:'c)` by decide_tac >>
  `smtfp_word_leading_zeros v = (n2w b : 'c word)` by
    fs [smtfp_word_leading_zeros_value, Abbr `b`, Abbr `p`, Abbr `k`] >>
  `w2n (n2w b : 'c word) = b` by
    (`b < dimword (:'c)` by
       (rewrite_tac [dimword_IS_TWICE_INT_MIN] >> decide_tac) >>
     simp [w2n_n2w, LESS_MOD]) >>
  `sig = v << b /\ exp = (n2w a - n2w b : 'c word)` by
    (qpat_x_assum `smtfp_word_unpack_significand _ _ = _` mp_tac >>
     asm_simp_tac bool_ss [smtfp_word_unpack_significand_def,
       smtfp_word_normalise_def,
       smtfloatReplayWordTheory.smtfp_word_lsl_bv_exact,
       pairTheory.PAIR_EQ]) >>
  `0 < w2n v` by (Cases_on `w2n v` >> fs []) >>
  `2 ** p <= w2n v /\ w2n v < 2 ** (p + 1)` by
    (qunabbrev_tac `p` >>
     qpat_x_assum `0 < w2n v`
       (mp_tac o MATCH_MP logrootTheory.LOG2_PROPERTY) >>
     simp_tac bool_ss [bitTheory.LOG2_def, ADD1]) >>
  `w2n v * 2 ** b < dimword (:'m)` by
    (rewrite_tac [dimword_def] >>
     `dimindex (:'m) = p + 1 + b` by decide_tac >>
     pop_assum SUBST1_TAC >> ONCE_REWRITE_TAC [EXP_ADD] >>
     simp [LT_MULT_RCANCEL]) >>
  `w2n sig = w2n v * 2 ** b` by
    (qpat_x_assum `sig = _` SUBST1_TAC >>
     Cases_on `v` >> fs [WORD_MUL_LSL, word_mul_n2w, w2n_n2w,
       LESS_MOD, Once MULT_COMM]) >>
  conj_tac
  >- (`2 ** k = 2 ** p * 2 ** b` by metis_tac [EXP_ADD] >>
      asm_simp_tac bool_ss [LE_MULT_RCANCEL, ZERO_LT_EXP]) >>
  qexists_tac `b` >> asm_rewrite_tac [] >>
  asm_simp_tac bool_ss [GSYM integer_wordTheory.word_sub_i2w,
    integer_wordTheory.w2i_n2w_pos] >>
  irule integer_wordTheory.w2i_i2w >>
  `&a <= &words$INT_MAX (:'c) /\ &b <= &words$INT_MAX (:'c) /\
    0 <= &words$INT_MAX (:'c) : int` by simp [integerTheory.INT_LE] >>
  `&words$INT_MAX (:'c) <= &words$INT_MIN (:'c) : int` by
    simp [integerTheory.INT_LE, wordsTheory.INT_MAX_def] >>
  rewrite_tac [integer_wordTheory.INT_MAX, integer_wordTheory.INT_MIN] >>
  intLib.ARITH_TAC
QED


(* A one-bit exponent represents only subnormals among finite nonzero
   encodings. The exponent +1 is formed directly in the auxiliary word. *)
Theorem smtfp_word_convert_unpack_exact[local]:
  dimindex (:'m) = dimindex (:'u) + 1 /\
  INT_MAX (:'v) + dimindex (:'u) <= INT_MAX (:'c) /\
  e <> UINT_MAXw /\ ~(e = 0w /\ f = 0w) /\
  smtfp_word_convert_unpack (e : 'v word) (f : 'u word) =
    (sig : 'm word, exp : 'c word) ==>
  2 ** dimindex (:'u) <= w2n sig /\
  ?a b. w2i exp = &a - &b /\ b <= INT_MAX (:'c) /\
    float_to_real <|Sign := s; Exponent := e; Significand := f |> =
    (if s = 0w then 1 else -1) *
      (&(w2n sig) * 2 pow a / 2 pow (b + dimindex (:'u)))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  Cases_on `dimindex (:'v) = 1`
  >- (`dimword (:'v) = 2 /\ words$INT_MAX (:'v) = 0` by
        simp [dimword_def, wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def] >>
      `w2n (UINT_MAXw : 'v word) = 1` by
        simp [word_T_def, wordsTheory.UINT_MAX_def, w2n_n2w] >>
      `w2n e <> 1` by metis_tac [w2n_11] >>
      `w2n e < 2` by metis_tac [w2n_lt] >>
      `e = 0w` by (`w2n e = 0` by decide_tac >> fs []) >>
      `f <> 0w` by fs [] >>
      `dimindex (:'u) <= words$INT_MAX (:'c)` by
        (qpat_x_assum `words$INT_MAX (:'v) + _ <= _` mp_tac >>
         asm_rewrite_tac [ADD_CLAUSES]) >>
      `dimindex (:'m) - 1 = dimindex (:'u)` by simp [] >>
      `0 < dimindex (:'u)` by simp [] >>
      `1 <= words$INT_MAX (:'c) /\
       dimindex (:'m) - 1 <= words$INT_MAX (:'c)` by decide_tac >>
      `w2n (w2w f : 'm word) = w2n f` by
        (rewrite_tac [w2n_w2w] >>
         `dimindex (:'u) <= dimindex (:'m)` by decide_tac >>
         asm_rewrite_tac []) >>
      `(w2w f : 'm word) <> 0w` by
        (strip_tac >> qpat_x_assum `w2n (w2w f : 'm word) = _` mp_tac >>
         asm_rewrite_tac [w2n_n2w, ZERO_MOD] >> simp [EQ_SYM_EQ]) >>
      `smtfp_word_unpack_significand (n2w 1 : 'c word)
        (w2w f : 'm word) = (sig, exp)` by
        fs [smtfp_word_convert_unpack_def] >>
      mp_tac (Q.INST [`a` |-> `1`, `v` |-> `w2w (f : 'u word) : 'm word`]
        smtfp_word_unpack_magnitude_exact) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      asm_simp_tac bool_ss [] >> strip_tac >>
      qexistsl_tac [`1`,`b`] >> asm_rewrite_tac [] >>
      `(-1 : real) pow w2n s = if s = 0w then 1 else -1` by
        (wordsLib.Cases_on_word_value `s` >> simp [realTheory.POW_1]) >>
      `float_to_real
          <|Sign := s; Exponent := 0w : 'v word; Significand := f|> =
       (if s = 0w then 1 else -1) * (2 * (&(w2n f) / 2 pow dimindex (:'u)))` by
        (rewrite_tac [float_to_real_def] >> BETA_TAC >>
         asm_simp_tac bool_ss [float_accfupds, float_accessors,
           combinTheory.K_THM,
           realTheory.pow0, realTheory.real_div, realTheory.REAL_INV1,
           realTheory.REAL_MUL_RID, realTheory.REAL_MUL_ASSOC]) >>
      `(&(w2n f) * (2 : real) pow b * 2 / 2 pow (b + dimindex (:'u))) =
        2 * (&(w2n f) / 2 pow dimindex (:'u))` by
        (rewrite_tac [realTheory.REAL_POW_ADD] >>
         irule (RealField.REAL_FIELD ``(y:real) <> 0 /\ z <> 0 ==>
           x * y * 2 / (y * z) = 2 * (x / z)``) >> simp []) >>
      asm_rewrite_tac [GSYM realTheory.REAL_OF_NUM_MUL,
        GSYM realTheory.REAL_OF_NUM_POW, realTheory.POW_1]) >>
  `2 <= dimindex (:'v)` by
    (`0 < dimindex (:'v)` by simp [] >> decide_tac) >>
  `smtfp_word_unpack e f = (sig : 'm word, exp : 'c word)` by
    fs [smtfp_word_convert_unpack_def] >>
  mp_tac (INST_TYPE [``:'w`` |-> ``:'v``, ``:'t`` |-> ``:'u``]
    smtfp_word_unpack_exact) >>
  impl_tac >- asm_rewrite_tac [] >>
  strip_tac >> asm_rewrite_tac [] >> qexistsl_tac [`a`,`b`] >>
  asm_rewrite_tac [] >> decide_tac
QED

Definition smtfp_word_to_fp_fields_def:
  smtfp_word_to_fp_fields mode (s : word1) (e : 'v word) (f : 'u word)
      (widths : ('m # 'j # 's # 'd # 'c) itself) :
      word1 # 'w word # 't word =
    if e = UINT_MAXw then
      if f = 0w then (s, UINT_MAXw, 0w) else (0w, UINT_MAXw, 1w)
    else if e = 0w /\ f = 0w then (s, 0w, 0w)
    else
      let (sig, exp) = smtfp_word_convert_unpack e f : 'm word # 'c word in
      smtfp_word_convert_round_fields mode s
        (smtfp_word_convert_significand sig (:'j) : 's word) exp
        (ARB : 'd word)
End

Definition smtfp_word_to_fp_def:
  smtfp_word_to_fp mode s e f (widths : ('m # 'j # 's # 'd # 'c) itself) :
      ('t,'w) smtfp =
    let (sign, exponent, fraction) =
      smtfp_word_to_fp_fields mode s e f widths in
    smtfp_bits sign exponent fraction
End



Theorem smtfp_word_to_fp_exact:
  dimindex (:'m) = dimindex (:'u) + 1 /\
  dimindex (:'j) = dimindex (:'t) + 4 /\ dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * INT_MAX (:'w) <= INT_MAX (:'c) /\
  dimindex (:'t) + 3 < dimword (:'c) /\
  INT_MAX (:'v) + dimindex (:'u) <= INT_MAX (:'c) ==>
  (smtfp_word_to_fp mode s (e : 'v word) (f : 'u word)
    (:'m # 'j # 's # 'd # 'c) : ('t,'w) smtfp) =
  smtfp_to_fp mode (smtfp_bits s e f)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  rewrite_tac [smtfp_word_to_fp_def, smtfp_word_to_fp_fields_def,
    smtfp_to_fp_def, LET_THM] >> BETA_TAC >>
  Cases_on `e = UINT_MAXw`
  >- (Cases_on `f = 0w`
      >- (wordsLib.Cases_on_word_value `s` >>
          simp [smtfp_bits_def, canon_def, smtfp_nan_pattern_def,
            smt_float_to_fp_def, float_value_def, float_plus_infinity_def,
            float_minus_infinity_def, float_negate_def, float_tests] >>
          EVAL_TAC) >>
      asm_simp_tac (srw_ss()) [smtfp_bits_def, canon_def,
        smtfp_nan_pattern_def, float_tests, float_value_def]) >>
  `smtfp_rep (smtfp_bits s e f) =
    <|Sign := s; Exponent := e; Significand := f|>` by
    simp [smtfp_rep_bits, canon_def, smtfp_nan_pattern_def] >>
  `smt_float_to_fp mode (smtfp_rep (smtfp_bits s e f)) =
   (smt_float_round mode (s = 1w)
     (float_to_real <|Sign := s; Exponent := e; Significand := f|>) :
      ('t,'w) float)` by
    (qpat_assum `smtfp_rep _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
     asm_simp_tac bool_ss [smt_float_to_fp_def, float_value_def,
       float_accfupds, combinTheory.K_THM, float_value_case_def]) >>
  Cases_on `e = 0w /\ f = 0w`
  >- (`float_to_real <|Sign := s; Exponent := e; Significand := f|> = 0` by
        simp [GSYM float_is_zero_to_real, float_is_zero] >>
      qpat_assum `smt_float_to_fp _ _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
      asm_rewrite_tac [smt_float_round_zero] >>
      wordsLib.Cases_on_word_value `s` >>
      simp [smtfp_bits_def, float_minus_zero_def, float_plus_zero_def,
        float_negate_def] >> EVAL_TAC) >>
  `?sig exp. smtfp_word_convert_unpack e f = (sig : 'm word, exp : 'c word)` by
    metis_tac [pairTheory.PAIR] >>
  mp_tac (Q.INST [`s` |-> `s`] (SPEC_ALL smtfp_word_convert_unpack_exact)) >>
  impl_tac >- asm_rewrite_tac [] >>
  strip_tac >>
  rename [`w2i exp = &a - &b`] >>
  `!shape : 'd word.
    (\(s,e,f). smtfp_bits s e f : ('t,'w) smtfp)
      (smtfp_word_convert_round_fields mode s
         (smtfp_word_convert_significand sig (:'j) : 's word) exp shape) =
    smtfp_word_convert_round mode s
      (smtfp_word_convert_significand sig (:'j) : 's word) exp shape` by
    simp [smtfp_word_convert_round_def, LET_THM] >>
  asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF] >> BETA_TAC >>
  mp_tac (Q.INST [`v` |-> `sig`, `sign` |-> `s`, `shape` |-> `ARB :'d word`]
    smtfp_word_convert_round_exact) >>
  impl_tac
  >- (`dimindex (:'m) - 1 = dimindex (:'u)` by simp [] >>
      `b <= words$INT_MAX (:'c)` by decide_tac >> asm_rewrite_tac []) >>
  simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  `dimindex (:'m) - 1 = dimindex (:'u)` by simp [] >>
  asm_rewrite_tac [] >>
  Cases_on `s = 0w` >> simp [realTheory.REAL_NEG_LMUL, realTheory.real_div]
QED


(* The sign and magnitude are formed at the input width, so the magnitude
   of the most negative signed word is representable as an unsigned word. *)
Definition smtfp_word_from_bv_fields_def:
  smtfp_word_from_bv_fields signed mode (v : 'a word)
      (widths : ('j # 's # 'd # 'c) itself) : word1 # 'w word # 't word =
    if v = 0w then (0w, 0w, 0w)
    else
      let neg = (signed /\ word_msb v) in
      let sign = if neg then 1w else 0w in
      let magnitude = if neg then -v else v in
      let (sig, exp) =
        smtfp_word_unpack_significand (n2w (dimindex (:'a) - 1) : 'c word)
          magnitude in
      smtfp_word_convert_round_fields mode sign
        (smtfp_word_convert_significand sig (:'j) : 's word) exp
        (ARB : 'd word)
End

Definition smtfp_word_from_ubv_def:
  smtfp_word_from_ubv mode (v : 'a word) (widths : ('j # 's # 'd # 'c) itself)
      : ('t,'w) smtfp =
    let (sign, exponent, fraction) =
      smtfp_word_from_bv_fields F mode v widths in
    smtfp_bits sign exponent fraction
End

Definition smtfp_word_from_sbv_def:
  smtfp_word_from_sbv mode (v : 'a word) (widths : ('j # 's # 'd # 'c) itself)
      : ('t,'w) smtfp =
    let (sign, exponent, fraction) =
      smtfp_word_from_bv_fields T mode v widths in
    smtfp_bits sign exponent fraction
End

Theorem smtfp_word_unpack_integer_exact[local]:
  v <> 0w /\ dimindex (:'a) - 1 <= INT_MAX (:'c) /\
  smtfp_word_unpack_significand (n2w (dimindex (:'a) - 1) : 'c word)
    (v : 'a word) = (sig, exp) ==>
  2 ** (dimindex (:'a) - 1) <= w2n sig /\
  ?b. b <= INT_MAX (:'c) /\ w2i exp = &(dimindex (:'a) - 1) - &b /\
    (&(w2n sig) * 2 pow (dimindex (:'a) - 1) /
      2 pow (b + (dimindex (:'a) - 1)) = (&(w2n v) : real))
Proof
  strip_tac >> drule_all smtfp_word_unpack_magnitude_exact >>
  strip_tac >> asm_rewrite_tac [] >> qexists_tac `b` >>
  asm_rewrite_tac [GSYM realTheory.REAL_OF_NUM_MUL,
    GSYM realTheory.REAL_OF_NUM_POW, realTheory.REAL_POW_ADD] >>
  irule (RealField.REAL_FIELD ``(p:real) <> 0 /\ q <> 0 ==>
    n * p * q / (p * q) = n``) >> simp []
QED

Theorem smtfp_word_from_bv_magnitude[local]:
  (smtfp_word_from_bv_fields signed mode (v : 'a word)
      (:'j # 's # 'd # 'c) : word1 # 'w word # 't word) =
  (let neg = (signed /\ word_msb v) in
   let sign = if neg then 1w else 0w in
   let magnitude = if neg then -v else v in
   if v = 0w then (0w, 0w, 0w)
   else let (sig, exp) =
        smtfp_word_unpack_significand (n2w (dimindex (:'a) - 1) : 'c word)
          magnitude in
      smtfp_word_convert_round_fields mode sign
        (smtfp_word_convert_significand sig (:'j) : 's word) exp
        (ARB : 'd word))
Proof
  Cases_on `v = 0w` >> simp [smtfp_word_from_bv_fields_def, LET_THM]
QED

Theorem smtfp_word_from_bv_exact[local]:
  dimindex (:'j) = dimindex (:'t) + 4 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\ dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * INT_MAX (:'w) <= INT_MAX (:'c) /\
  dimindex (:'t) + 3 < dimword (:'c) /\
  dimindex (:'a) - 1 <= INT_MAX (:'c) ==>
  (let (s,e,f) = smtfp_word_from_bv_fields signed mode (v : 'a word)
         (:'j # 's # 'd # 'c) in smtfp_bits s e f : ('t,'w) smtfp) =
  smtfp_from_real mode
    (if signed then real_of_int (w2i v) else &(w2n v))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  rewrite_tac [smtfp_word_from_bv_magnitude, smtfp_from_real_def,
    smt_real_to_fp_def, LET_THM] >> BETA_TAC >>
  Cases_on `v = 0w`
  >- (Cases_on `signed` >> simp [integer_wordTheory.word_0_w2i,
      intrealTheory.real_of_int_num, smt_float_round_zero, smtfp_bits_def,
      float_plus_zero_def]) >>
  qabbrev_tac `neg = (signed /\ word_msb v)` >>
  qabbrev_tac `mag = if neg then -v else v` >>
  `mag <> 0w` by (Cases_on `neg` >> fs [Abbr `mag`]) >>
  `?sig exp. smtfp_word_unpack_significand
    (n2w (dimindex (:'a) - 1) : 'c word) mag = (sig : 'a word, exp)` by
    metis_tac [pairTheory.PAIR] >>
  drule_all smtfp_word_unpack_integer_exact >> strip_tac >>
  rename [`w2i exp = _ - &b`] >>
  qabbrev_tac `s : word1 = if neg then 1w else 0w` >>
  `!shape : 'd word.
    (\(s,e,f). smtfp_bits s e f : ('t,'w) smtfp)
      (smtfp_word_convert_round_fields mode s
         (smtfp_word_convert_significand sig (:'j) : 's word) exp shape) =
    smtfp_word_convert_round mode s
      (smtfp_word_convert_significand sig (:'j) : 's word) exp shape` by
    simp [smtfp_word_convert_round_def, LET_THM] >>
  asm_simp_tac bool_ss [pairTheory.pair_CASE_def] >> BETA_TAC >>
  mp_tac (Q.INST [`v` |-> `sig`, `sign` |-> `s`, `shape` |-> `ARB :'d word`,
    `a` |-> `dimindex (:'a) - 1`] (INST_TYPE [``:'m`` |-> ``:'a``]
       smtfp_word_convert_round_exact)) >>
  asm_simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  disch_then assume_tac >>
  `0 < w2n mag` by (Cases_on `mag` >> fs []) >>
  `s = 0w <=> ~neg` by (Cases_on `neg` >> fs [Abbr `s`]) >>
  `s = 1w <=> neg` by (Cases_on `neg` >> fs [Abbr `s`]) >>
  asm_rewrite_tac [] >>
  `real_of_int (w2i v) =
     (if word_msb v then -(&(w2n (-v))) else &(w2n v))` by
    (Cases_on `word_msb v` >> simp [integer_wordTheory.w2i_def,
       intrealTheory.real_of_int_neg,
       intrealTheory.real_of_int_num]) >>
  Cases_on `signed` >> Cases_on `word_msb v` >>
  fs [Abbr `s`, Abbr `neg`, Abbr `mag`, realTheory.REAL_OF_NUM_LT]
QED

Theorem smtfp_word_from_ubv_exact:
  dimindex (:'j) = dimindex (:'t) + 4 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\ dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * INT_MAX (:'w) <= INT_MAX (:'c) /\
  dimindex (:'t) + 3 < dimword (:'c) /\
  dimindex (:'a) - 1 <= INT_MAX (:'c) ==>
  (smtfp_word_from_ubv mode (v : 'a word) (:'j # 's # 'd # 'c) :
    ('t,'w) smtfp) = smtfp_from_ubv mode v
Proof
  strip_tac >>
  mp_tac (Q.INST [`signed` |-> `F`] smtfp_word_from_bv_exact) >>
  asm_rewrite_tac [smtfp_word_from_ubv_def, smtfp_from_ubv_def,
    smt_ubv_to_fp_def, smtfp_from_real_def]
QED

Theorem smtfp_word_from_sbv_exact:
  dimindex (:'j) = dimindex (:'t) + 4 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\ dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * INT_MAX (:'w) <= INT_MAX (:'c) /\
  dimindex (:'t) + 3 < dimword (:'c) /\
  dimindex (:'a) - 1 <= INT_MAX (:'c) ==>
  (smtfp_word_from_sbv mode (v : 'a word) (:'j # 's # 'd # 'c) :
    ('t,'w) smtfp) = smtfp_from_sbv mode v
Proof
  strip_tac >>
  mp_tac (Q.INST [`signed` |-> `T`] smtfp_word_from_bv_exact) >>
  asm_rewrite_tac [smtfp_word_from_sbv_def, smtfp_from_sbv_def,
    smt_sbv_to_fp_def, smtfp_from_real_def]
QED
