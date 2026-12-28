(* Copyright (c) 2026 The HOL4 contributors. *)

Theory smtfloatWordSqrt
Ancestors
  smtfloatWordMul integer integer_word real words bit arithmetic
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
    (`s DIV 2 <= s` by simp [DIV_LESS_EQ] >>
     `s DIV 2 < dimword (:'p)` by decide_tac >>
     once_rewrite_tac [GSYM w2n_11] >>
     asm_simp_tac bool_ss [w2n_lsr, w2n_n2w, EXP_1, LESS_MOD]) >>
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
  `root + 1 <= bound /\ n = root * root + remainder /\ remainder < 2 * root + 1` by
    fs [smtfp_sqrt_invariant_def] >>
  `root < dimword (:'p) /\ remainder < dimword (:'p)` by decide_tac >>
  `(root + 1) ** 2 = root * root + (2 * root + 1)` by
    num_poly_tac >>
  asm_simp_tac bool_ss [LET_THM, pairTheory.UNCURRY] >> BETA_TAC >>
  asm_simp_tac bool_ss [pairTheory.FST, pairTheory.SND, w2n_n2w,
    LESS_MOD, GSYM w2n_eq_0] >> decide_tac
QED
