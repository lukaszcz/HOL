(* Copyright (c) 2026 The HOL4 contributors. *)

Theory smtfloatWordSqrt
Ancestors
  smtfloatWordMul smtfloatWordRound smtfloatRound smtfloat binary_ieee
  integer integer_word real words bit arithmetic
Libs
  wordsLib intLib realLib Normalizer

val _ = intLib.deprecate_int ();

val num_poly_tac = CONV_TAC
  (BINOP_CONV Normalizer.NUM_NORMALIZE_CONV) >> REFL_TAC;

(* Trial subtraction in a word one bit wider than the remainder. The
   sign bit records rejection, even when doubling the remainder needs
   the extra bit. *)
Definition smtfp_word_sqrt_step_def:
  smtfp_word_sqrt_step (width : 'u itself)
      (state : 'p word # 'p word # 'p word) =
    let (q, r, s) = state in
    let diff = ((w2w r : 'u word) << 1) -
               (((w2w q : 'u word) << 1) + w2w s) in
    if word_msb diff then (q, r << 1, s >>> 1)
    else (q || s, w2w diff, s >>> 1)
End

Definition smtfp_word_sqrt_loop_def:
  smtfp_word_sqrt_loop (width : 'u itself) k (state :
      'p word # 'p word # 'p word) =
    FUNPOW (smtfp_word_sqrt_step width) k state
End

(* With k steps left, the remainder is stored in units of 2^k. The
   bound on r is the square bound n < (q + 2^k)^2 in these units. *)
Definition smtfp_sqrt_invariant_def:
  smtfp_sqrt_invariant n bound k q (r : num) <=>
    (?h. q = h * 2 ** k) /\ q + 2 ** k <= bound /\
    n = q * q + r * 2 ** k /\ r < 2 * q + 2 ** k
End

Theorem smtfp_sqrt_invariant_step[local]:
  smtfp_sqrt_invariant n bound (SUC k) q r ==>
  let s = 2 ** k in
  let trial = 2 * q + s in
  if 2 * r < trial then smtfp_sqrt_invariant n bound k q (2 * r)
  else smtfp_sqrt_invariant n bound k (q + s) (2 * r - trial)
Proof
  simp_tac bool_ss [smtfp_sqrt_invariant_def, LET_THM, EXP] >>
  BETA_TAC >> strip_tac >> qabbrev_tac `s = 2 ** k` >>
  IF_CASES_TAC
  >- (conj_tac >- (qexists_tac `2 * h` >>
        qpat_assum `q = _` (fn th => once_rewrite_tac [th]) >>
        CONV_TAC (AC_CONV (MULT_ASSOC, MULT_COMM))) >>
      conj_tac >- decide_tac >>
      num_poly_tac) >>
  conj_tac >- (qexists_tac `2 * h + 1` >>
    qpat_assum `q = _` (fn th => once_rewrite_tac [th]) >>
    num_poly_tac) >>
  conj_tac >- decide_tac >>
  conj_tac >- (
    qabbrev_tac `d = 2 * r - (2 * q + s)` >>
    `2 * r = 2 * q + s + d` by (qunabbrev_tac `d` >> decide_tac) >>
    `q * q + r * (2 * s) = q * q + (2 * r) * s` by
      num_poly_tac >>
    qpat_assum `q * q + _ = _` (fn th => once_rewrite_tac [th]) >>
    qpat_assum `2 * r = _` (fn th => once_rewrite_tac [th]) >>
    num_poly_tac) >>
  decide_tac
QED

Theorem smtfp_sqrt_or_pow2[local]:
  ~BIT k q ==>
  (n2w q || n2w (2 ** k) : 'p word) = n2w (q + 2 ** k)
Proof
  strip_tac >>
  `(n2w q && n2w (2 ** k) : 'p word) = 0w` by
    simp [fcpTheory.CART_EQ, fcpTheory.FCP_BETA, word_and_def,
      n2w_def, word_0] >>
  drule WORD_ADD_OR >> simp [word_add_n2w, EQ_SYM_EQ]
QED

Theorem smtfp_sqrt_w2w_n2w[local]:
  x < dimword (:'p) ==> (w2w (n2w x : 'p word) : 'u word) = n2w x
Proof
  simp [w2w_def, LESS_MOD]
QED

Theorem smtfp_sqrt_lsr1_n2w[local]:
  x < dimword (:'p) ==> (n2w x : 'p word) >>> 1 = n2w (x DIV 2)
Proof
  strip_tac >>
  `w2n ((n2w x : 'p word) >>> 1) = x DIV 2` by
    asm_simp_tac bool_ss [w2n_lsr, EXP_1, w2n_n2w, LESS_MOD] >>
  pop_assum (ACCEPT_TAC o REWRITE_RULE [n2w_w2n] o
    AP_TERM ``n2w : num -> 'p word``)
QED

Theorem smtfp_sqrt_sub_msb[local]:
  a < dimword (:'u) /\ b < dimword (:'u) /\
  a < b + words$INT_MIN (:'u) /\ b <= a + words$INT_MIN (:'u) ==>
  (word_msb (n2w a - n2w b : 'u word) <=> a < b)
Proof
  strip_tac >>
  `(n2w a - n2w b : 'u word) = i2w (&a - &b)` by
    (once_rewrite_tac [GSYM word_sub_i2w_w2n] >> simp [LESS_MOD]) >>
  pop_assum SUBST1_TAC >>
  `integer_word$INT_MIN (:'u) <= &a - &b /\
   &a - &b <= integer_word$INT_MAX (:'u)` by
    (simp_tac bool_ss [integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def] >> intLib.ARITH_TAC) >>
  asm_simp_tac bool_ss [word_msb_i2w_lt_0] >> intLib.ARITH_TAC
QED

Theorem smtfp_word_sqrt_step_value[local]:
  dimindex (:'u) = SUC (dimindex (:'p)) /\ 2 * bound <= dimword (:'p) /\
  smtfp_sqrt_invariant n bound (SUC k) q r ==>
  let s = 2 ** k in
  let trial = 2 * q + s in
  smtfp_word_sqrt_step (:'u) (n2w q, n2w r, n2w s) =
    ((if 2 * r < trial then n2w q else n2w (q + s)) : 'p word,
     (if 2 * r < trial then n2w (2 * r) else n2w (2 * r - trial)),
     n2w (s DIV 2))
Proof
  simp_tac bool_ss [LET_THM] >> BETA_TAC >>
  strip_tac >>
  `(?h. q = h * 2 ** SUC k) /\ q + 2 ** SUC k <= bound /\
   r < 2 * q + 2 ** SUC k` by fs [smtfp_sqrt_invariant_def] >>
  qabbrev_tac `s = 2 ** k` >>
  `2 ** SUC k = 2 * s` by simp [EXP, Abbr `s`] >>
  `0 < s` by simp [Abbr `s`] >>
  `q < dimword (:'p) /\ r < dimword (:'p) /\ s < dimword (:'p)` by
    decide_tac >>
  `words$INT_MIN (:'u) = dimword (:'p)` by
    simp [wordsTheory.INT_MIN_def, dimword_def] >>
  `dimword (:'u) = 2 * dimword (:'p)` by
    simp [dimword_def, EXP] >>
  `word_msb (n2w (2 * r) - n2w (2 * q + s) : 'u word) <=>
     2 * r < 2 * q + s` by
    (irule smtfp_sqrt_sub_msb >> decide_tac) >>
  `(n2w s : 'p word) >>> 1 = n2w (s DIV 2)` by
    (irule smtfp_sqrt_lsr1_n2w >> asm_rewrite_tac []) >>
  `(n2w q || n2w s : 'p word) = n2w (q + s)` by
    (qpat_assum `q = h * _` (fn th => once_rewrite_tac [th]) >>
     qunabbrev_tac `s` >> irule smtfp_sqrt_or_pow2 >>
     irule bitTheory.BIT_SHIFT_THM3 >> decide_tac) >>
  qpat_x_assum `q = h * _` kall_tac >>
  simp_tac bool_ss [smtfp_word_sqrt_step_def, LET_THM, pairTheory.UNCURRY] >>
  BETA_TAC >>
  asm_simp_tac bool_ss [pairTheory.FST, pairTheory.SND,
    smtfp_sqrt_w2w_n2w, WORD_MUL_LSL, word_mul_n2w, word_add_n2w, EXP_1] >>
  Cases_on `2 * r < 2 * q + s` >> asm_rewrite_tac [] >>
  `2 * q + s <= 2 * r` by decide_tac >>
  `2 * r - (2 * q + s) < dimword (:'u)` by decide_tac >>
  asm_simp_tac bool_ss [GSYM n2w_sub, smtfp_sqrt_w2w_n2w]
QED

Theorem smtfp_word_sqrt_loop_invariant[local]:
  !k q r. dimindex (:'u) = SUC (dimindex (:'p)) /\
    2 * bound <= dimword (:'p) /\ smtfp_sqrt_invariant n bound k q r ==>
    ?root remainder. smtfp_word_sqrt_loop (:'u) k
      (n2w q : 'p word, n2w r, n2w (2 ** k DIV 2)) =
        (n2w root, n2w remainder, 0w) /\
      smtfp_sqrt_invariant n bound 0 root remainder
Proof
  Induct >> simp_tac bool_ss [smtfp_word_sqrt_loop_def, FUNPOW_0] >-
    (rpt strip_tac >> map_every qexists_tac [`q`, `r`] >> simp []) >>
  rpt strip_tac >>
  drule_all smtfp_word_sqrt_step_value >>
  simp_tac bool_ss [LET_THM] >> BETA_TAC >> strip_tac >>
  drule smtfp_sqrt_invariant_step >>
  simp_tac bool_ss [LET_THM] >> BETA_TAC >> strip_tac >>
  `2 ** SUC k DIV 2 = 2 ** k` by simp [EXP, MULT_DIV] >>
  asm_rewrite_tac [arithmeticTheory.FUNPOW] >>
  Cases_on `2 * r < 2 * q + 2 ** k` >> fs [] >>
  rewrite_tac [GSYM smtfp_word_sqrt_loop_def] >>
  first_x_assum irule >> asm_rewrite_tac []
QED

Theorem smtfp_word_sqrt_loop_correct:
  dimindex (:'u) = SUC (dimindex (:'p)) /\
  2 * bound <= dimword (:'p) /\ smtfp_sqrt_invariant n bound k q r ==>
  let (q', r', _) = smtfp_word_sqrt_loop (:'u) k
    (n2w q : 'p word, n2w r, n2w (2 ** k DIV 2)) in
  w2n q' * w2n q' <= n /\ n < (w2n q' + 1) ** 2 /\
  w2n q' < bound /\ (r' = 0w <=> n = w2n q' * w2n q')
Proof
  strip_tac >> drule_all smtfp_word_sqrt_loop_invariant >> strip_tac >>
  `root + 1 <= bound /\ n = root * root + remainder /\
   remainder < 2 * root + 1` by
    fs [smtfp_sqrt_invariant_def] >>
  `root < dimword (:'p) /\ remainder < dimword (:'p)` by decide_tac >>
  `(root + 1) ** 2 = root * root + (2 * root + 1)` by
    num_poly_tac >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY] >> BETA_TAC >>
  asm_simp_tac bool_ss [pairTheory.FST, pairTheory.SND, w2n_n2w,
    LESS_MOD, GSYM w2n_eq_0] >> decide_tac
QED

(* The leading bit of the root is known for a normalised operand.
   Remove its square before starting the trial subtractions. *)
Definition smtfp_word_sqrt_significand_def:
  smtfp_word_sqrt_significand (sig : 'm word) odd
      (widths : ('t # 'p # 'u) itself) : 's word =
    let x = w2w sig : 'p word in
    let radicand = (if odd then x << 1 else x) << 4 in
    let first = (1w : 'p word) << (dimindex (:'t) + 4) in
    let (q, r, _) = smtfp_word_sqrt_loop (:'u) (dimindex (:'t) + 4)
      (first, radicand - first, first >>> 1) in
    w2w (q >>> 1) || if r <> 0w \/ word_lsb q then 1w else 0w
End

Definition smtfp_word_sqrt_fields_def:
  smtfp_word_sqrt_fields mode (sx : word1) (ex : 'w word) (fx : 't word)
      (widths : ('m # 'p # 'u # 's # 'd # 'c) itself) :
      word1 # 'w word # 't word =
    let zero = (ex = 0w /\ fx = 0w) in
    if smtfp_nan_pattern ex fx \/ (sx <> 0w /\ ~zero) then
      (0w, UINT_MAXw, 1w)
    else if ex = UINT_MAXw \/ zero then (sx, ex, fx)
    else
      let (sig, exp) = smtfp_word_unpack ex fx : 'm word # 'c word in
      let z = smtfp_word_sqrt_significand sig (word_lsb exp)
        (:'t # 'p # 'u) : 's word in
      let (e, f) = smtfp_word_round_fields mode 0w z (exp >> 1)
        (ARB : 'd word) in
      (0w, e, f)
End

Definition smtfp_word_sqrt_def:
  smtfp_word_sqrt mode (sx : word1) (ex : 'w word) (fx : 't word)
      (widths : ('m # 'p # 'u # 's # 'd # 'c) itself) : ('t,'w) smtfp =
    let (s, e, f) = smtfp_word_sqrt_fields mode sx ex fx widths in
    smtfp_bits s e f
End

(* The remainder at entry is in units of the leading root bit, so the
   shifted significand represents x * 2^(t+8). *)
Theorem smtfp_sqrt_initial_invariant[local]:
  2 ** t <= x /\ x < 2 ** (t + 2) ==>
  smtfp_sqrt_invariant (x * 2 ** (t + 8)) (2 ** (t + 5)) (t + 4)
    (2 ** (t + 4)) (16 * x - 2 ** (t + 4))
Proof
  strip_tac >>
  `2 ** (t + 2) = 4 * 2 ** t /\ 2 ** (t + 4) = 16 * 2 ** t` by
    simp_tac bool_ss [EXP_ADD, EVAL ``2n ** 2``, EVAL ``2n ** 4``,
      MULT_COMM] >>
  `2 ** (t + 5) = 2 * 2 ** (t + 4)` by
    simp [DECIDE ``(t : num) + 5 = SUC (t + 4)``, EXP] >>
  `2 ** (t + 8) = 16 * 2 ** (t + 4)` by
    (once_rewrite_tac [DECIDE ``(t : num) + 8 = 4 + (t + 4)``] >>
     simp_tac bool_ss [EXP_ADD, EVAL ``2n ** 4``]) >>
  simp_tac bool_ss [smtfp_sqrt_invariant_def] >>
  conj_tac >- (qexists_tac `1` >> simp []) >>
  conj_tac >- decide_tac >>
  reverse conj_tac >- decide_tac >>
  qabbrev_tac `u = 2 ** (t + 4)` >>
  `16 * x = u + (16 * x - u)` by decide_tac >>
  `x * 2 ** (t + 8) = (16 * x) * u` by
    (qpat_assum `2 ** (t + 8) = _` (fn th => once_rewrite_tac [th]) >>
     num_poly_tac) >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  qpat_assum `16 * x = _` (fn th => CONV_TAC (LAND_CONV
    (ONCE_REWRITE_CONV [th]))) >>
  num_poly_tac
QED

Theorem smtfp_sqrt_div2_parity[local]:
  n = 2 * (n DIV 2) + (if ODD n then 1 else 0)
Proof
  `n = n DIV 2 * 2 + n MOD 2 /\ n MOD 2 < 2` by
    MATCH_ACCEPT_TAC (Q.SPEC `n : num`
      (MP (Q.SPEC `2` DIVISION) (DECIDE ``0n < 2``))) >>
  `(if ODD n then 1 else 0) = n MOD 2` by
    (Q.SPEC_THEN `n` strip_assume_tac MOD_2 >>
     asm_simp_tac bool_ss [bitTheory.ODD_MOD2_LEM] >> decide_tac) >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  qpat_assum `n = _` (fn th =>
    CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  num_poly_tac
QED

Theorem smtfp_sqrt_floor_half[local]:
  q * q <= n /\ n < (q + 1) ** 2 ==>
  q DIV 2 = NUM_FLOOR (sqrt (&n) / 2) /\
  (sqrt (&n) / 2 = &(q DIV 2) <=> n = q * q /\ ~ODD q)
Proof
  strip_tac >>
  `sqrt (&(q * q)) = &q /\ sqrt (&((q + 1) ** 2)) = &(q + 1)` by
    (conj_tac >> irule SQRT_POS_UNIQ >>
     simp [REAL_OF_NUM_POW, REAL_OF_NUM_MUL, POW_2]) >>
  `(&q : real) <= sqrt (&n) /\ sqrt (&n) < &q + 1` by
    (conj_tac
     >- (qpat_assum `sqrt (&(q * q)) = _`
           (fn th => once_rewrite_tac [GSYM th]) >>
         irule SQRT_MONO_LE >> simp []) >>
     `(&q : real) + 1 = &(q + 1)` by simp [] >>
     pop_assum (fn th => once_rewrite_tac [th]) >>
     qpat_assum `sqrt (&((q + 1) ** 2)) = _`
       (fn th => once_rewrite_tac [GSYM th]) >>
     irule SQRT_MONO_LT >> simp []) >>
  `sqrt (&n) = &q <=> n = q * q` by
    (eq_tac >> strip_tac
     >- (`sqrt (&n) pow 2 = &n` by simp [SQRT_POW2] >>
         qpat_x_assum `sqrt (&n) pow 2 = &n` mp_tac >>
         asm_simp_tac bool_ss [POW_2, REAL_OF_NUM_MUL, REAL_INJ] >>
         decide_tac) >>
     qpat_assum `n = q * q` (fn th => once_rewrite_tac [th]) >>
     first_assum ACCEPT_TAC) >>
  qabbrev_tac `h = q DIV 2` >>
  `0 <= sqrt (&n) / 2` by simp [REAL_LE_DIV, SQRT_POS_LE] >>
  `(&q : real) = 2 * &h + if ODD q then 1 else 0` by
    (`q = 2 * h + if ODD q then 1 else 0` by
       (qunabbrev_tac `h` >> MATCH_ACCEPT_TAC smtfp_sqrt_div2_parity) >>
     pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
     Cases_on `ODD q` >> asm_simp_tac bool_ss
       [REAL_OF_NUM_ADD, REAL_OF_NUM_MUL]) >>
  `&h <= sqrt (&n) / 2 /\ sqrt (&n) / 2 < &h + 1` by
    (Cases_on `ODD q` >>
     qpat_x_assum `(&q : real) = _` mp_tac >>
     asm_simp_tac bool_ss [] >> realLib.REAL_ASM_ARITH_TAC) >>
  conj_tac >-
    (`h <= NUM_FLOOR (sqrt (&n) / 2) /\ NUM_FLOOR (sqrt (&n) / 2) <= h` by
       asm_simp_tac bool_ss [NUM_FLOOR_LE2, NUM_FLOOR_LET] >> decide_tac) >>
  qpat_assum `sqrt (&n) = &q <=> _` (fn th => once_rewrite_tac [GSYM th]) >>
  Cases_on `ODD q` >> qpat_x_assum `(&q : real) = _` mp_tac >>
  asm_simp_tac bool_ss [] >> realLib.REAL_ASM_ARITH_TAC
QED

(* The arithmetic shift represents floor division by two, and the low
   bit supplies the parity correction for the significand. *)
Theorem smtfp_sqrt_half_exponent[local]:
  w2i (e : 'c word) =
    2 * w2i (e >> 1) + (if word_lsb e then 1 else 0)
Proof
  qabbrev_tac `h = words$INT_MIN (:'c)` >>
  qabbrev_tac `x = w2n (e : 'c word)` >>
  qabbrev_tac `q = x DIV 2` >>
  `dimword (:'c) = 2 * h` by simp [Abbr `h`, dimword_IS_TWICE_INT_MIN] >>
  `x < dimword (:'c)` by simp [Abbr `x`, w2n_lt] >>
  `q < h` by simp [Abbr `q`, DIV_LT_X] >>
  `e >>> 1 = (n2w q : 'c word)` by
    (`w2n (e >>> 1) = q` by
       simp_tac bool_ss [w2n_lsr, EXP_1, Abbr `q`, Abbr `x`] >>
     pop_assum (ACCEPT_TAC o REWRITE_RULE [n2w_w2n] o
       AP_TERM ``n2w : num -> 'c word``)) >>
  `MIN 1 (dimindex (:'c)) = 1` by
    (`1 <= dimindex (:'c)` by simp [] >> simp [MIN_DEF]) >>
  `2 ** (dimindex (:'c) - MIN 1 (dimindex (:'c))) = h` by
    asm_simp_tac bool_ss [Abbr `h`, wordsTheory.INT_MIN_def] >>
  `dimword (:'c) - 2 ** (dimindex (:'c) - MIN 1 (dimindex (:'c))) = h` by
    decide_tac >>
  `word_lsb e <=> ODD x` by
    (`e = (n2w x : 'c word)` by simp [Abbr `x`] >>
     pop_assum (fn th => once_rewrite_tac [th]) >>
     simp_tac bool_ss [word_lsb_n2w]) >>
  `word_msb e <=> h <= x` by
    (qunabbrev_tac `x` >> qunabbrev_tac `h` >>
     once_rewrite_tac [WORD_MSB_INT_MIN_LS] >>
     simp [WORD_LS, word_L_def, LESS_MOD, INT_MIN_LT_DIMWORD]) >>
  `(n2w h || n2w q : 'c word) = n2w (h + q)` by
    (once_rewrite_tac [WORD_OR_COMM, ADD_COMM] >> qunabbrev_tac `h` >>
     rewrite_tac [wordsTheory.INT_MIN_def] >>
     irule smtfp_sqrt_or_pow2 >> irule bitTheory.NOT_BIT_GT_TWOEXP >>
     fs [wordsTheory.INT_MIN_def]) >>
  `x = 2 * q + if ODD x then 1 else 0` by
    (qunabbrev_tac `q` >> MATCH_ACCEPT_TAC smtfp_sqrt_div2_parity) >>
  `h + q < dimword (:'c) /\ q < dimword (:'c) /\ ~(h + q < h)` by
    decide_tac >>
  `w2n e = x /\ words$INT_MIN (:'c) = h` by simp [Abbr `x`, Abbr `h`] >>
  `h <= x <=> ~(x < h)` by decide_tac >>
  once_rewrite_tac [word_asr_n2w] >>
  Cases_on `x < h` >> Cases_on `ODD x` >>
  qpat_x_assum `x = 2 * q + _` (fn th =>
    asm_simp_tac bool_ss [w2i_eq_w2n, w2n_n2w, LESS_MOD] >>
    mp_tac th >> asm_simp_tac bool_ss [] >> intLib.ARITH_TAC)
QED

Theorem smtfp_sqrt_rescale[local]:
  a + 2 * d = b + 2 * c + k ==>
  sqrt (&x * 2 pow a / 2 pow (b + t)) * 2 pow (d + t + 3) / 2 pow c =
  sqrt (&(x * 2 ** k * 2 ** (t + 8))) / 2
Proof
  strip_tac >>
  qabbrev_tac `v : real = &x * 2 pow a / 2 pow (b + t)` >>
  `0 <= v` by simp [Abbr `v`, REAL_LE_DIV, REAL_LE_MUL] >>
  qabbrev_tac `root = sqrt v * 2 pow (d + t + 4) / 2 pow c` >>
  `0 <= root` by simp [Abbr `root`, REAL_LE_DIV, REAL_LE_MUL, SQRT_POS_LE] >>
  `sqrt v pow 2 = v` by simp [SQRT_POW2] >>
  `2 pow (b + t) * 2 pow (c * 2) * 2 pow k * 2 pow (t + 8) =
   (2 : real) pow a * 2 pow ((d + t + 4) * 2)` by
    (rewrite_tac [GSYM REAL_POW_ADD] >> AP_TERM_TAC >> decide_tac) >>
  `root pow 2 = &(x * 2 ** k * 2 ** (t + 8))` by
    (asm_simp_tac bool_ss [Abbr `root`, REAL_POW_DIV, POW_MUL, REAL_POW_POW,
       GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW] >>
     simp_tac bool_ss [Abbr `v`] >>
     irule (RealField.REAL_FIELD
       ``(p : real) * q * r * s = u * v /\ p <> 0 /\ q <> 0 ==>
         ((x * u / p) * v) / q = x * r * s``) >> simp [REAL_MUL_ASSOC]) >>
  `sqrt (&(x * 2 ** k * 2 ** (t + 8))) = root` by
    (irule SQRT_POS_UNIQ >> simp []) >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  `2 pow (d + t + 4) = (2 : real) pow (d + t + 3) * 2` by
    simp [DECIDE ``(d : num) + t + 4 = d + t + 3 + 1``, REAL_POW_ADD] >>
  asm_simp_tac bool_ss [Abbr `root`] >>
  irule (RealField.REAL_FIELD
    ``(c : real) <> 0 ==> x * p / c = (x * (p * 2) / c) / 2``) >> simp []
QED

(* The discarded bit and the residual remainder together record whether
   the halved root is exact. *)
Theorem smtfp_sqrt_sticky_value[local]:
  q < dimword (:'p) /\ q DIV 2 + 1 < dimword (:'s) ==>
  w2n ((w2w ((n2w q : 'p word) >>> 1) : 's word) ||
      (if inexact \/ word_lsb (n2w q : 'p word) then 1w else 0w)) =
  let h = q DIV 2 in
    if (~inexact /\ ~ODD q) \/ ODD h then h else h + 1
Proof
  strip_tac >>
  `q DIV 2 < dimword (:'p)` by
    (`q DIV 2 <= q` by simp [DIV_LESS_EQ] >> decide_tac) >>
  `(n2w q : 'p word) >>> 1 = n2w (q DIV 2)` by
    (irule smtfp_sqrt_lsr1_n2w >> asm_rewrite_tac []) >>
  asm_simp_tac bool_ss [smtfp_sqrt_w2w_n2w, LET_THM, word_lsb_n2w] >>
  BETA_TAC >>
  qabbrev_tac `h = q DIV 2` >>
  `h < dimword (:'s)` by decide_tac >>
  `(n2w h || 1w : 's word) = if ODD h then n2w h else n2w (h + 1)` by
    (Cases_on `ODD h` >> asm_rewrite_tac []
     >- (once_rewrite_tac [GSYM WORD_EQ] >> rpt strip_tac >>
         simp_tac bool_ss [word_bit_or, word_bit_n2w,
           REWRITE_RULE [EXP_0] (Q.SPECL [`x`, `0`] bitTheory.BIT_TWO_POW)]
         >> Cases_on `x = 0` >> fs [bitTheory.BIT0_ODD]) >>
     MATCH_MP_TAC (SIMP_RULE bool_ss [bitTheory.BIT0_ODD, EXP_0]
       (Q.INST [`k` |-> `0`] (SPEC_ALL smtfp_sqrt_or_pow2))) >>
     first_assum ACCEPT_TAC) >>
  Cases_on `inexact` >> Cases_on `ODD q` >> Cases_on `ODD h` >>
  asm_simp_tac bool_ss [WORD_OR_CLAUSES, w2n_n2w, LESS_MOD]
QED

Theorem smtfp_word_sqrt_significand_value[local]:
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = dimindex (:'t) + 6 /\
  dimindex (:'u) = SUC (dimindex (:'p)) /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  2 ** dimindex (:'t) <= w2n (sig : 'm word) ==>
  let t = dimindex (:'t) in
  let k = if odd then 1 else 0 in
  let n = w2n sig * 2 ** k * 2 ** (t + 8) in
  let z = smtfp_word_sqrt_significand sig odd (:'t # 'p # 'u) : 's word in
  2 ** (t + 3) <= w2n z /\ w2n z < 2 ** (t + 4) /\
  smtfp_round_to_odd t (w2n z) (sqrt (&n) / 2)
Proof
  simp_tac bool_ss [LET_THM] >> BETA_TAC >> strip_tac >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `x = w2n (sig : 'm word) * 2 ** (if odd then 1 else 0)` >>
  qabbrev_tac `n = x * 2 ** (t + 8)` >>
  qabbrev_tac `leading = 2 ** (t + 4)` >>
  `2 ** (t + 2) = 2 * 2 ** (t + 1) /\
   2 ** (t + 4) = 16 * 2 ** t /\
   2 ** (t + 5) = 2 * leading /\
   2 ** (t + 6) = 2 * 2 ** (t + 5)` by
    (conj_tac >- simp [DECIDE ``(t : num) + 2 = SUC (t + 1)``, EXP] >>
     conj_tac >- simp_tac bool_ss [EXP_ADD, EVAL ``2n ** 4``, MULT_COMM] >>
     conj_tac >- simp [Abbr `leading`, DECIDE ``(t : num) + 5 = SUC (t + 4)``,
       EXP] >>
     simp [DECIDE ``(t : num) + 6 = SUC (t + 5)``, EXP]) >>
  `0 < leading` by simp [Abbr `leading`] >>
  `w2n sig < 2 ** (t + 1)` by
    (`w2n (sig : 'm word) < dimword (:'m)` by MATCH_ACCEPT_TAC w2n_lt >>
     `dimword (:'m) = 2 ** (t + 1)` by simp [dimword_def] >> decide_tac) >>
  `2 ** (t + 1) = 2 * 2 ** t` by
    simp [DECIDE ``(t : num) + 1 = SUC t``, EXP] >>
  `2 ** t <= x /\ x < 2 ** (t + 2)` by
    (Cases_on `odd` >> simp [Abbr `x`] >> decide_tac) >>
  `dimword (:'p) = 2 * 2 ** (t + 5) /\
   dimword (:'s) = 2 ** (t + 5)` by simp [dimword_def] >>
  `leading <= 16 * x /\ leading < dimword (:'p) /\
   16 * x < dimword (:'p)` by
    (qunabbrev_tac `leading` >> decide_tac) >>
  `smtfp_sqrt_invariant n (2 ** (t + 5)) (t + 4) leading
      (16 * x - leading)` by
    (simp_tac bool_ss [Abbr `n`, Abbr `leading`] >>
     irule smtfp_sqrt_initial_invariant >> asm_rewrite_tac []) >>
  `?root r s. smtfp_word_sqrt_loop (:'u) (t + 4)
      (n2w leading : 'p word, n2w (16 * x - leading), n2w (leading DIV 2)) =
      (root, r, s)` by metis_tac [pairTheory.PAIR] >>
  `w2n root * w2n root <= n /\ n < (w2n root + 1) ** 2 /\
   w2n root < 2 ** (t + 5) /\ (r = 0w <=> n = w2n root * w2n root)` by
    (mp_tac (Q.INST [`k` |-> `t + 4`, `q` |-> `leading`,
       `r` |-> `16 * x - leading`, `bound` |-> `2 ** (t + 5)`]
       (SPEC_ALL smtfp_word_sqrt_loop_correct)) >>
     simp_tac bool_ss [LET_THM] >> BETA_TAC >>
     qpat_assum `Abbrev (leading = _)` (fn th => once_rewrite_tac
       [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     asm_simp_tac bool_ss [pairTheory.UNCURRY] >> BETA_TAC >>
     asm_simp_tac bool_ss [pairTheory.FST, pairTheory.SND, LESS_EQ_REFL]) >>
  `leading * leading <= n` by
    (`2 ** (t + 8) = 16 * 2 ** (t + 4)` by
       (once_rewrite_tac [DECIDE ``(t : num) + 8 = 4 + (t + 4)``] >>
        simp_tac bool_ss [EXP_ADD, EVAL ``2n ** 4``]) >>
     `n = (16 * x) * leading` by
       (asm_simp_tac bool_ss [Abbr `n`, Abbr `leading`] >> num_poly_tac) >>
     asm_simp_tac bool_ss [LE_MULT_RCANCEL]) >>
  `leading <= w2n root` by
    (spose_not_then assume_tac >>
     `(w2n root + 1) ** 2 <= leading * leading` by
       (rewrite_tac [EXP_2] >> irule LESS_MONO_MULT2 >> decide_tac) >>
     decide_tac) >>
  qabbrev_tac `h = w2n root DIV 2` >>
  `2 ** (t + 3) <= h /\ h < leading` by
    (`leading = 2 * 2 ** (t + 3)` by
       (simp_tac bool_ss [Abbr `leading`, EXP_ADD,
          EVAL ``2n ** 3``, EVAL ``2n ** 4``] >> num_poly_tac) >>
     simp_tac bool_ss [Abbr `h`, X_LE_DIV, DIV_LT_X, DECIDE ``0n < 2``] >>
     decide_tac) >>
  `h + 1 < dimword (:'s)` by decide_tac >>
  `w2n (smtfp_word_sqrt_significand sig odd (:'t # 'p # 'u) : 's word) =
    if (r = 0w /\ ~ODD (w2n root)) \/ ODD h then h else h + 1` by
    (simp_tac bool_ss [smtfp_word_sqrt_significand_def, LET_THM] >> BETA_TAC >>
     `(1w : 'p word) << (t + 4) = n2w leading` by
       simp [Abbr `leading`, word_1_lsl] >>
     `(n2w leading : 'p word) >>> 1 = n2w (leading DIV 2)` by
       (irule smtfp_sqrt_lsr1_n2w >> asm_rewrite_tac []) >>
     `((if odd then (w2w sig : 'p word) << 1 else w2w sig) << 4) =
       n2w (16 * x)` by
       (Cases_on `odd` >>
        asm_simp_tac bool_ss [w2w_def, WORD_MUL_LSL, word_mul_n2w,
          Abbr `x`, EXP_1, EXP_0, MULT_RIGHT_1, EVAL ``2n ** 4``] >>
        AP_TERM_TAC >> num_poly_tac) >>
     `dimindex (:'t) = t` by simp [Abbr `t`] >>
     asm_simp_tac bool_ss [GSYM n2w_sub, pairTheory.UNCURRY] >> BETA_TAC >>
     mp_tac (Q.INST [`q` |-> `w2n (root : 'p word)`,
       `inexact` |-> `r <> (0w : 'p word)`]
       (SPEC_ALL smtfp_sqrt_sticky_value)) >>
     simp_tac bool_ss [LET_THM] >> BETA_TAC >>
     asm_simp_tac bool_ss [pairTheory.FST, pairTheory.SND, w2n_lt,
       n2w_w2n, boolTheory.NOT_CLAUSES, Abbr `h`]) >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  `EVEN leading` by simp [Abbr `leading`, EVEN_EXP] >>
  conj_tac >- (COND_CASES_TAC >> decide_tac) >>
  conj_tac >- (COND_CASES_TAC >> fs [] >>
    `ODD (h + 1)` by simp [ODD_ADD] >>
    `h + 1 <> leading` by metis_tac [ODD_EVEN] >> decide_tac) >>
  drule_all smtfp_sqrt_floor_half >>
  qpat_assum `Abbrev (h = _)` (fn th =>
    simp_tac bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  strip_tac >>
  `2 ** (t + 2) <= h` by
    (`2 ** (t + 3) = 2 * 2 ** (t + 2)` by
       simp [DECIDE ``(t : num) + 3 = SUC (t + 2)``, EXP] >> decide_tac) >>
  mp_tac (Q.SPECL [`t`, `sqrt (&n) / 2`, `h`] smtfp_round_to_odd_floor) >>
  impl_tac >- simp [REAL_LE_DIV, SQRT_POS_LE] >> asm_rewrite_tac []
QED

Theorem smtfp_sqrt_bits_cases[local]:
  smtfp_sqrt mode (smtfp_bits sx (ex : 'w word) (fx : 't word)) =
  if smtfp_nan_pattern ex fx \/ (sx <> 0w /\ ~(ex = 0w /\ fx = 0w)) then
    smtfp_bits 0w UINT_MAXw 1w
  else if ex = UINT_MAXw \/ (ex = 0w /\ fx = 0w) then smtfp_bits sx ex fx
  else SmtFp (canon (smt_float_round mode F
    (sqrt (float_to_real
      <| Sign := sx; Exponent := ex; Significand := fx |>))))
Proof
  `smtfp_bits 0w (UINT_MAXw : 'w word) (1w : 't word) = smtfp_nan` by
    (irule smtfp_bits_nan >> simp []) >>
  `!op. canon (float_some_qnan op : ('t,'w) float) =
    canon float_canon_qnan` by simp [canon_def, some_nan_properties] >>
  qabbrev_tac `x = <| Sign := sx; Exponent := ex; Significand := fx |>` >>
  `float_value (canon x) =
    if smtfp_nan_pattern ex fx then NaN else
    if ex = UINT_MAXw then Infinity else Float (float_to_real x)` by
    (Cases_on `smtfp_nan_pattern ex fx` >> simp [Abbr `x`, canon_def] >>
     Cases_on `ex = UINT_MAXw` >>
     gvs [float_value_def, smtfp_nan_pattern_def]) >>
  `(float_to_real x = 0 <=> ex = 0w /\ fx = 0w)` by
    (qunabbrev_tac `x` >> wordsLib.Cases_on_word_value `sx` >>
     simp [float_to_real_EQ0, float_plus_zero_def, float_minus_zero_def,
       float_negate_def, float_component_equality]) >>
  `!r. SND (float_round_with_flags roundTiesToEven F r) =
     (smt_float_round RNE F r : ('t,'w) float) /\
   SND (float_round_with_flags roundTowardPositive F r) =
     (smt_float_round RTP F r : ('t,'w) float) /\
   SND (float_round_with_flags roundTowardNegative F r) =
     (smt_float_round RTN F r : ('t,'w) float) /\
   SND (float_round_with_flags roundTowardZero F r) =
     (smt_float_round RTZ F r : ('t,'w) float)` by
    simp [float_round_with_flags_def, float_round_def, smt_float_round_def,
      smt_round_def] >>
  rewrite_tac [smtfp_sqrt_def, smtfp_rep_bits] >>
  qpat_assum `Abbrev (x = _)` (fn th => once_rewrite_tac
    [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `smtfp_nan_pattern ex fx`
  >- (`(canon x).Sign = 0w` by
        simp [Abbr `x`, canon_def, float_canon_qnan_def] >>
      Cases_on `mode` >> asm_simp_tac (srw_ss()) [smt_float_sqrt_def,
        to_binary_rounding_def, float_sqrt_def, smtfp_nan_def]) >>
  `canon x = x /\ x.Sign = sx` by simp [Abbr `x`, canon_def] >>
  wordsLib.Cases_on_word_value `sx` >> Cases_on `mode` >>
  Cases_on `ex = 0w` >> Cases_on `fx = 0w` >> Cases_on `ex = UINT_MAXw` >>
  fs [Abbr `x`, smt_float_sqrt_def, to_binary_rounding_def, float_sqrt_def,
    smtfp_nan_def, smtfp_bits_def, float_plus_zero_def, float_minus_zero_def,
    float_plus_infinity_def, float_negate_def, smt_float_round_zero, SQRT_0] >>
  fs [EVAL ``(-1w : word1)``, canon_def, smtfp_nan_pattern_def,
    float_is_nan_def]
QED

Theorem smtfp_word_sqrt_finite_exact[local]:
  2 <= dimindex (:'w) /\ dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = dimindex (:'t) + 6 /\
  dimindex (:'u) = SUC (dimindex (:'p)) /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * (words$INT_MAX (:'w) + dimindex (:'t)) <= words$INT_MIN (:'c) /\
  dimindex (:'t) + 3 < dimword (:'c) /\
  2 ** dimindex (:'t) <= w2n (sig : 'm word) /\
  w2i (exp : 'c word) = &a - &b /\ a <= 2 * words$INT_MAX (:'w) /\
  words$INT_MAX (:'w) <= b /\ b <= words$INT_MAX (:'w) + dimindex (:'t) ==>
  smtfp_word_round mode 0w
    (smtfp_word_sqrt_significand sig (word_lsb exp)
      (:'t # 'p # 'u) : 's word) (exp >> 1) (ARB : 'd word) =
  (SmtFp (canon (smt_float_round mode F (sqrt
    (&(w2n sig) * 2 pow a / 2 pow (b + dimindex (:'t)))))) : ('t,'w) smtfp)
Proof
  strip_tac >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `B = words$INT_MAX (:'w)` >>
  qabbrev_tac `e = exp >> 1` >>
  qabbrev_tac `odd = word_lsb (exp : 'c word)` >>
  qabbrev_tac `(k : num) = if odd then 1 else 0` >>
  qabbrev_tac `z = smtfp_word_sqrt_significand sig odd
    (:'t # 'p # 'u) : 's word` >>
  `w2i exp = 2 * w2i e + &k` by
    (simp_tac bool_ss [Abbr `e`, Abbr `k`, Abbr `odd`] >>
     CONV_TAC (LAND_CONV (REWR_CONV smtfp_sqrt_half_exponent)) >>
     Cases_on `word_lsb (exp : 'c word)` >> simp []) >>
  `k <= 1` by (Cases_on `odd` >> simp [Abbr `k`]) >>
  `0 < t` by simp [Abbr `t`] >>
  `?c d. w2i e = &c - &d` by
    (qspec_then `w2i e` strip_assume_tac INT_NUM_CASES
     >- (map_every qexists_tac [`n`, `0`] >> simp [])
     >- (map_every qexists_tac [`0`, `n`] >> simp []) >>
     map_every qexists_tac [`0`, `0`] >> simp []) >>
  `a + 2 * d = b + 2 * c + k` by intLib.ARITH_TAC >>
  `w2i e <= &B` by intLib.ARITH_TAC >>
  `2 ** (t + 3) <= w2n z /\ w2n z < 2 ** (t + 4) /\
   smtfp_round_to_odd t (w2n z)
     (sqrt (&(w2n sig * 2 ** k * 2 ** (t + 8))) / 2)` by
    (map_every qunabbrev_tac [`t`, `k`, `z`] >>
     mp_tac (SPEC_ALL smtfp_word_sqrt_significand_value) >>
     asm_simp_tac bool_ss [LET_THM] >> BETA_TAC >> simp_tac bool_ss []) >>
  `z <> 0w` by (simp_tac bool_ss [GSYM w2n_eq_0] >>
    `0 < 2 ** (t + 3)` by simp [] >> decide_tac) >>
  `t + 3 <= LOG2 (w2n z)` by
    (irule (CONJUNCT1 bitTheory.TWOEXP_LE_IMP_LE_LOG2) >>
     asm_rewrite_tac []) >>
  `smtfp_word_round_capacity (:'t # 'w) e
    (dimindex (:'s) - 1 - LOG2 (w2n z))` by
    (simp_tac bool_ss [smtfp_word_round_capacity_def] >>
     `words$INT_MAX (:'w) = B /\ dimindex (:'t) = t` by
       simp [Abbr `B`, Abbr `t`] >>
     asm_simp_tac bool_ss [integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def, wordsTheory.INT_MAX_def] >>
     conj_tac >- decide_tac >>
     `dimindex (:'s) - 1 - LOG2 (w2n z) <= 1` by decide_tac >>
     intLib.ARITH_TAC) >>
  `words$INT_MAX (:'w) = B /\ dimindex (:'t) = t` by
    simp [Abbr `B`, Abbr `t`] >>
  mp_tac (Q.INST [`exp_in` |-> `e`, `sig` |-> `z`, `a` |-> `c`,
    `b` |-> `d`, `shape` |-> `ARB : 'd word`, `sign` |-> `0w : word1`]
    (SPEC_ALL smtfp_word_round_exact)) >>
  impl_tac >-
    (map_every qunabbrev_tac [`B`, `t`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `v = sqrt (&(w2n sig) * 2 pow a / 2 pow (b + t))` >>
  `0 <= v` by simp [Abbr `v`, REAL_LE_DIV, REAL_LE_MUL, SQRT_POS_LE] >>
  `v * 2 pow (d + t + 3) / 2 pow c =
    sqrt (&(w2n sig * 2 ** k * 2 ** (t + 8))) / 2` by
    (simp_tac bool_ss [Abbr `v`] >> irule smtfp_sqrt_rescale >>
     asm_rewrite_tac []) >>
  mp_tac (Q.INST [`x` |-> `v`, `a` |-> `c`,
    `b` |-> `d + t + 3`, `n` |-> `w2n (z : 's word)`,
    `sign` |-> `0w : word1`] (SPEC_ALL smtfp_round_alike)) >>
  asm_simp_tac bool_ss [EVAL ``(0w : word1) = 1w``, ADD_ASSOC] >>
  disch_then (fn th => once_rewrite_tac [GSYM th]) >> simp_tac bool_ss []
QED

Theorem smtfp_word_sqrt_exact:
  2 <= dimindex (:'w) /\ dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = dimindex (:'t) + 6 /\
  dimindex (:'u) = SUC (dimindex (:'p)) /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * (words$INT_MAX (:'w) + dimindex (:'t)) <= words$INT_MIN (:'c) /\
  dimindex (:'w) + 2 <= dimindex (:'c) /\
  dimindex (:'t) + 3 < dimword (:'c) ==>
  smtfp_word_sqrt mode sx (ex : 'w word) (fx : 't word)
    (:'m # 'p # 'u # 's # 'd # 'c) = smtfp_sqrt mode (smtfp_bits sx ex fx)
Proof
  strip_tac >>
  rewrite_tac [smtfp_word_sqrt_def, smtfp_word_sqrt_fields_def,
    smtfp_sqrt_bits_cases, LET_THM] >> BETA_TAC >>
  simp_tac bool_ss [pairTheory.UNCURRY] >> BETA_TAC >>
  COND_CASES_TAC >> simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >>
  COND_CASES_TAC >> simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >>
  `sx = 0w /\ ex <> UINT_MAXw /\ ~(ex = 0w /\ fx = 0w)` by metis_tac [] >>
  `?sig exp. smtfp_word_unpack ex fx = (sig : 'm word, exp : 'c word)` by
    metis_tac [pairTheory.PAIR] >>
  `words$INT_MAX (:'w) + dimindex (:'t) <= words$INT_MAX (:'c)` by
    (CONV_TAC (RAND_CONV (REWR_CONV wordsTheory.INT_MAX_def)) >>
     `0 < words$INT_MIN (:'c)` by simp [] >> decide_tac) >>
  mp_tac (Q.INST [`e` |-> `ex`, `f` |-> `fx`, `s` |-> `sx`,
    `sig` |-> `sig`, `exp` |-> `exp`] (SPEC_ALL smtfp_word_unpack_exact)) >>
  impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY, pairTheory.FST,
    pairTheory.SND, REAL_MUL_LID] >> BETA_TAC >>
  qabbrev_tac `z = smtfp_word_sqrt_significand sig (word_lsb exp)
    (:'t # 'p # 'u) : 's word` >>
  `?e f. smtfp_word_round_fields mode 0w z (exp >> 1) (ARB : 'd word) =
    (e : 'w word, f : 't word)` by metis_tac [pairTheory.PAIR] >>
  mp_tac (Q.INST [`a` |-> `a`, `b` |-> `b`, `sig` |-> `sig`, `exp` |-> `exp`]
    (SPEC_ALL smtfp_word_sqrt_finite_exact)) >>
  qpat_assum `Abbrev (z = _)` (fn th =>
    asm_simp_tac bool_ss [smtfp_word_round_def, LET_THM, pairTheory.UNCURRY,
      GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >> BETA_TAC >>
  asm_simp_tac bool_ss [pairTheory.FST, pairTheory.SND]
QED
