(* Copyright (c) 2026 The HOL4 contributors. *)

Theory smtfloatWordFma
Ancestors
  smtfloatWordMul integer real intreal
Libs
  intLib realLib

val _ = intLib.deprecate_int ();

Theorem smtfp_int_unit_interval[local]:
  !x:int. 0 <= x /\ x < 2 ==> x = 0 \/ x = 1
Proof
  intLib.COOPER_TAC
QED

Theorem smtfp_real_cut_identity[local]:
  (p:real) <> 0 /\ x = q * p + r ==> x / p = q + r / p
Proof
  ACCEPT_TAC (RealField.REAL_FIELD
    ``(p:real) <> 0 /\ x = q * p + r ==> x / p = q + r / p``)
QED

(* A nonzero remainder puts the exact result between consecutive integers.
   Of these endpoints exactly one is odd. Parity is independent of the
   direction of the operation because the unshifted operand is even. *)
Theorem smtfp_round_to_odd_addsub:
  ! (a:int) b (r:real).
    a % 2 = 0 /\ 0 < r /\ r < 1 ==>
    let add = if b % 2 = 0 then a + b + 1 else a + b in
    let sub = if b % 2 = 0 then a - b - 1 else a - b in
      add % 2 = 1 /\ sub % 2 = 1 /\
      real_of_int add - 1 < real_of_int a + real_of_int b + r /\
      real_of_int a + real_of_int b + r < real_of_int add + 1 /\
      real_of_int sub - 1 < real_of_int a - real_of_int b - r /\
      real_of_int a - real_of_int b - r < real_of_int sub + 1
Proof
  rpt strip_tac >>
  `((a % 2 + b % 2) % 2 = (a + b) % 2)` by
    (irule integerTheory.INT_MOD_PLUS >> simp []) >>
  `((a % 2 - b % 2) % 2 = (a - b) % 2)` by
    (irule integerTheory.INT_MOD_SUB >> simp []) >>
  `(((a + b) % 2 + 1 % 2) % 2 = (a + b + 1) % 2)` by
    (irule integerTheory.INT_MOD_PLUS >> simp []) >>
  `(((a - b) % 2 - 1 % 2) % 2 = (a - b - 1) % 2)` by
    (irule integerTheory.INT_MOD_SUB >> simp []) >>
  `(a + b) % 2 = b % 2` by
    (qpat_x_assum `((a % 2 + b % 2) % 2 = (a + b) % 2)`
       (fn theorem => rewrite_tac [GSYM theorem]) >>
     asm_simp_tac int_ss [integerTheory.INT_MOD_MOD]) >>
  `(a - b) % 2 = (0 - b % 2) % 2` by
    (qpat_x_assum `((a % 2 - b % 2) % 2 = (a - b) % 2)`
       (fn theorem => rewrite_tac [GSYM theorem]) >>
     asm_simp_tac int_ss []) >>
  `(a + b + 1) % 2 = (b % 2 + 1) % 2` by
    (qpat_x_assum
       `(((a + b) % 2 + 1 % 2) % 2 = (a + b + 1) % 2)`
       (fn theorem => rewrite_tac [GSYM theorem]) >>
     asm_simp_tac int_ss []) >>
  `(a - b - 1) % 2 = ((0 - b % 2) % 2 - 1) % 2` by
    (qpat_x_assum
       `(((a - b) % 2 - 1 % 2) % 2 = (a - b - 1) % 2)`
       (fn theorem => rewrite_tac [GSYM theorem]) >>
     asm_simp_tac int_ss []) >>
  `0 <= b % 2 /\ b % 2 < 2` by
    (mp_tac (Q.SPECL [`b`, `2`] integerTheory.INT_MOD_BOUNDS) >>
     simp []) >>
  `b % 2 = 0 \/ b % 2 = 1` by
    (irule smtfp_int_unit_interval >> asm_rewrite_tac []) >>
  Cases_on `b % 2 = 0` >>
  full_simp_tac bool_ss [] >>
  asm_simp_tac int_ss [LET_THM, real_of_int_add, real_of_int_sub,
    real_of_int_num] >>
  rpt conj_tac >> REAL_ASM_ARITH_TAC
QED

(* Cutting a nonnegative significand by [j] bits gives the quotient and a
   nonzero remainder precisely when its sticky bit is set.  The arithmetic
   witnesses above then identify the odd integer adjacent to the exact sum
   or difference. *)
Theorem smtfp_round_to_odd_addsub_cut:
  ! (a:int) b j.
    a % 2 = 0 /\ b MOD 2 ** j <> 0 ==>
    let p = 2 ** j in
    let q = &(b DIV p) : int in
    let add = if q % 2 = 0 then a + q + 1 else a + q in
    let sub = if q % 2 = 0 then a - q - 1 else a - q in
      add % 2 = 1 /\ sub % 2 = 1 /\
      real_of_int add - 1 < real_of_int a + &b / &p /\
      real_of_int a + &b / &p < real_of_int add + 1 /\
      real_of_int sub - 1 < real_of_int a - &b / &p /\
      real_of_int a - &b / &p < real_of_int sub + 1
Proof
  rpt strip_tac >>
  simp_tac bool_ss [LET_THM] >>
  qabbrev_tac `p = 2 ** j` >>
  `0 < p` by simp [Abbr `p`] >>
  `b MOD p <> 0` by fs [Abbr `p`] >>
  `0 < b MOD p /\ b MOD p < p` by
    (simp [] >> decide_tac) >>
  `0 < &(b MOD p) / &p /\ &(b MOD p) / &p < (1:real)` by
    (asm_simp_tac std_ss [realTheory.REAL_LT_DIV,
       realTheory.REAL_LT_LDIV_EQ] >> simp []) >>
  `b = b DIV p * p + b MOD p` by
    (mp_tac (Q.SPEC `p` arithmeticTheory.DIVISION) >>
     asm_rewrite_tac [] >> disch_then (mp_tac o Q.SPEC `b`) >>
     simp []) >>
  `(&b:real) = &(b DIV p) * &p + &(b MOD p)` by
    (qpat_x_assum `b = b DIV p * p + b MOD p`
       (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >>
     simp [REAL_OF_NUM_ADD, REAL_OF_NUM_MUL]) >>
  `(&b:real) / &p = &(b DIV p) + &(b MOD p) / &p` by
    (irule smtfp_real_cut_identity >>
     conj_tac >- simp [] >>
     qpat_x_assum `(&b:real) = _` ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`a`, `&(b DIV p) : int`,
    `&(b MOD p) / &p : real`] smtfp_round_to_odd_addsub) >>
  asm_simp_tac (srw_ss()) [LET_THM] >>
  rpt strip_tac >> rpt conj_tac >>
  (REAL_ASM_ARITH_TAC ORELSE metis_tac [])
QED

Theorem smtfp_real_cut_no_sticky:
  b MOD 2 ** j = 0 ==>
  (&b : real) / &(2 ** j) = &(b DIV 2 ** j)
Proof
  strip_tac >>
  `0 < 2 ** j` by simp [] >>
  `b = b DIV 2 ** j * 2 ** j` by
    (mp_tac (Q.SPEC `2 ** j` arithmeticTheory.DIVISION) >>
     asm_rewrite_tac [] >>
     disch_then (mp_tac o Q.SPEC `b`) >> simp []) >>
  `(&b : real) = &(b DIV 2 ** j) * &(2 ** j)` by
    (qpat_x_assum `b = _`
       (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >>
     simp [realTheory.REAL_OF_NUM_MUL]) >>
  irule (RealField.REAL_FIELD
    ``(p:real) <> 0 /\ x = q * p ==> x / p = q``) >>
  simp [realTheory.REAL_OF_NUM_EQ]
QED

(* Aligning two unbiased exponents changes only the low operand's scale.
   This form keeps every exponent natural, including negative unbiased
   exponents, so the subsequent word proof need not use integer powers. *)
Theorem smtfp_real_align_scale[local]:
  a_low + b_high + j = a_high + b_low ==>
  (&n:real) * 2 pow a_low / 2 pow (b_low + k) =
    (&n / 2 pow j) * 2 pow a_high / 2 pow (b_high + k)
Proof
  strip_tac >>
  `(2:real) pow a_low * 2 pow b_high * 2 pow j =
   2 pow a_high * 2 pow b_low` by
    (rewrite_tac [GSYM realTheory.REAL_POW_ADD] >>
     asm_rewrite_tac [arithmeticTheory.ADD_ASSOC]) >>
  `0 < (2:real) pow j /\ 0 < 2 pow b_low /\
   0 < 2 pow b_high /\ 0 < 2 pow k` by simp [] >>
  rewrite_tac [realTheory.REAL_POW_ADD] >>
  metis_tac [realTheory.REAL_LT_IMP_NE,
    RealField.REAL_FIELD
    ``(d:real) <> 0 /\ b <> 0 /\ c <> 0 /\ f <> 0 /\
      a * c * d = e * b ==>
      n * a / (b * f) = (n / d) * e / (c * f)``]
QED

Theorem smtfp_fma_aligned_real_scale:
  a_low + b_high + j = a_high + b_low ==>
  (if subtract then
     (&high : real) * 2 pow a_high / 2 pow (b_high + k) -
       &low * 2 pow a_low / 2 pow (b_low + k)
   else
     &high * 2 pow a_high / 2 pow (b_high + k) +
       &low * 2 pow a_low / 2 pow (b_low + k)) =
  (if subtract then &high - &low / 2 pow j
   else &high + &low / 2 pow j) *
    2 pow a_high / 2 pow (b_high + k)
Proof
  strip_tac >>
  `(&low : real) * 2 pow a_low / 2 pow (b_low + k) =
    (&low / 2 pow j) * 2 pow a_high / 2 pow (b_high + k)` by
    (irule smtfp_real_align_scale >> asm_rewrite_tac []) >>
  asm_rewrite_tac [] >>
  `(2:real) pow j <> 0 /\ 2 pow (b_high + k) <> 0` by
    simp [] >>
  Cases_on `subtract` >>
  RealField.REAL_FIELD_TAC
QED

Theorem smtfp_fma_product_working_scale[local]:
  ((&nx:real) * 2 pow ax / 2 pow (bx + t)) *
  (&ny * 2 pow ay / 2 pow (by + t)) =
  &(nx * ny * 2 ** 3) * 2 pow (ax + ay) /
    2 pow (bx + by + 2 * t + 3)
Proof
  rewrite_tac [GSYM realTheory.REAL_OF_NUM_MUL,
    GSYM realTheory.REAL_OF_NUM_POW,
    arithmeticTheory.TIMES2, realTheory.REAL_POW_ADD] >>
  `(2:real) pow bx <> 0 /\ 2 pow by <> 0 /\
   2 pow t <> 0 /\ 2 pow 3 <> 0` by simp [] >>
  RealField.REAL_FIELD_TAC
QED

Theorem smtfp_fma_addend_working_scale[local]:
  (&nz:real) * 2 pow az / 2 pow (bz + t) =
  &(nz * 2 ** (t + 3)) * 2 pow az /
    2 pow (bz + 2 * t + 3)
Proof
  rewrite_tac [GSYM realTheory.REAL_OF_NUM_MUL,
    GSYM realTheory.REAL_OF_NUM_POW,
    arithmeticTheory.TIMES2, realTheory.REAL_POW_ADD] >>
  `(2:real) pow bz <> 0 /\ 2 pow t <> 0 /\
   2 pow 3 <> 0` by simp [] >>
  irule (RealField.REAL_FIELD
    ``(p:real) <> 0 /\ q <> 0 /\ r <> 0 ==>
      x * a / (p * q) =
      x * (q * r) * a / (p * (q * q) * r)``) >>
  asm_simp_tac bool_ss []
QED

(* The right-shifted operand and the OR of every bit discarded by the shift.
   Reconstructing the operand from the quotient also detects shifts at or
   beyond the word width, when a fixed low-bit slice would miss information. *)
Definition smtfp_word_align_sticky_def:
  smtfp_word_align_sticky (data : 'a word) (amount : 'b word) =
    let quotient = smtfp_word_lsr_bv data amount in
    let sticky = ~(smtfp_word_lsl_bv quotient amount = data) in
      (quotient, sticky)
End

Theorem smtfp_word_align_sticky_exact:
  smtfp_word_align_sticky (data : 'a word) (amount : 'b word) =
    (quotient, sticky) ==>
  w2n quotient = w2n data DIV 2 ** w2n amount /\
  (sticky <=> w2n data MOD 2 ** w2n amount <> 0)
Proof
  rw [smtfp_word_align_sticky_def, LET_THM, pairTheory.PAIR_EQ] >>
  asm_simp_tac std_ss [
      smtfloatReplayWordTheory.smtfp_word_lsr_bv_exact,
      smtfloatReplayWordTheory.smtfp_word_lsl_bv_exact,
      smtfloatReplayWordTheory.smtfp_word_shift_reconstruct,
      wordsTheory.w2n_lsr]
QED

Theorem smtfp_word_align_sticky_jam:
  smtfp_word_align_sticky (data : 'a word) (amount : 'b word) =
    (quotient, sticky) ==>
  (if sticky /\ ~word_lsb quotient then quotient + 1w else quotient) =
    smtfp_word_jam_bv data amount
Proof
  rw [smtfp_word_align_sticky_def,
      smtfloatReplayWordTheory.smtfp_word_jam_bv_def,
      LET_THM, pairTheory.PAIR_EQ] >>
  metis_tac []
QED

Theorem smtfp_word_align_sticky_zero_gap:
  smtfp_word_align_sticky (data : 'a word) (0w : 'c word) =
    (data, F)
Proof
  simp [smtfp_word_align_sticky_def,
    smtfloatReplayWordTheory.smtfp_word_lsr_bv_exact,
    smtfloatReplayWordTheory.smtfp_word_lsl_bv_exact]
QED

Theorem smtfp_word_align_sticky_zero_data:
  smtfp_word_align_sticky (0w : 'a word) (amount : 'c word) =
    (0w, F)
Proof
  simp [smtfp_word_align_sticky_def,
    smtfloatReplayWordTheory.smtfp_word_lsr_bv_exact,
    smtfloatReplayWordTheory.smtfp_word_lsl_bv_exact]
QED

(* On the finite path both the native IEEE and RNA definitions perform one
   rounding of the exact sum.  The zero sign records the signs of both zero
   inputs, or the rounding mode after an exact nonzero cancellation. *)
Theorem smtfp_float_round_with_flags_snd[local]:
  SND (float_round_with_flags mode to_neg r) =
    (float_round mode to_neg r : ('t,'w) float)
Proof
  simp [binary_ieeeTheory.float_round_with_flags_def, LET_THM]
QED

Theorem smt_float_fma_nan_canon:
  float_is_nan x \/ float_is_nan y \/ float_is_nan z ==>
  canon (smt_float_fma mode (x : ('t,'w) float) y z) =
    float_canon_qnan
Proof
  Cases_on `mode` >>
  simp [smtfloatTheory.smt_float_fma_def,
    smtfloatTheory.to_binary_rounding_def,
    binary_ieeeTheory.float_mul_add_def,
    binary_ieeeTheory.some_nan_properties,
    smtfloatTheory.canon_def, LET_THM]
QED

Theorem smt_float_fma_invalid_canon:
  float_is_infinite x /\ float_is_zero y \/
  float_is_zero x /\ float_is_infinite y \/
  float_is_infinite z /\
    (float_is_infinite x \/ float_is_infinite y) /\
    (x.Sign ?? y.Sign) <> z.Sign ==>
  canon (smt_float_fma mode (x : ('t,'w) float) y z) =
    float_canon_qnan
Proof
  Cases_on `mode` >>
  Cases_on `float_is_nan x` >>
  Cases_on `float_is_nan y` >>
  Cases_on `float_is_nan z` >>
  simp [smtfloatTheory.smt_float_fma_def,
    smtfloatTheory.to_binary_rounding_def,
    binary_ieeeTheory.float_mul_add_def,
    binary_ieeeTheory.some_nan_properties,
    smtfloatTheory.canon_def, LET_THM]
QED

Theorem smtfp_fma_word1_cases[local]:
  (sign : word1) = 0w \/ sign = 1w
Proof
  wordsLib.Cases_on_word_value `sign` >> EVAL_TAC
QED

Theorem smt_float_fma_zinfinite_canon:
  ~float_is_nan x /\ ~float_is_nan y /\ ~float_is_nan z /\
  float_is_infinite z /\
  ~(float_is_infinite x /\ float_is_zero y) /\
  ~(float_is_zero x /\ float_is_infinite y) /\
  ~((float_is_infinite x \/ float_is_infinite y) /\
    (x.Sign ?? y.Sign) <> z.Sign) ==>
  canon (smt_float_fma mode (x : ('t,'w) float) y z) =
    (if z.Sign = 0w then float_plus_infinity (:'t # 'w)
     else float_minus_infinity (:'t # 'w))
Proof
  strip_tac >>
  `z.Sign = 0w \/ z.Sign = 1w` by
    metis_tac [smtfp_fma_word1_cases] >>
  Cases_on `z.Sign = 0w` >>
  Cases_on `mode` >>
  fs [smtfloatTheory.smt_float_fma_def,
    smtfloatTheory.to_binary_rounding_def,
    binary_ieeeTheory.float_mul_add_def,
    smtfloatTheory.canon_def, LET_THM]
QED

Theorem smt_float_fma_product_infinite_canon:
  ~float_is_nan x /\ ~float_is_nan y /\ ~float_is_nan z /\
  ~float_is_infinite z /\
  (float_is_infinite x \/ float_is_infinite y) /\
  ~(float_is_infinite x /\ float_is_zero y) /\
  ~(float_is_zero x /\ float_is_infinite y) ==>
  canon (smt_float_fma mode (x : ('t,'w) float) y z) =
    (if (x.Sign ?? y.Sign) = 0w then
       float_plus_infinity (:'t # 'w)
     else float_minus_infinity (:'t # 'w))
Proof
  strip_tac >>
  `(x.Sign ?? y.Sign) = 0w \/
   (x.Sign ?? y.Sign) = 1w` by
    metis_tac [smtfp_fma_word1_cases] >>
  Cases_on `(x.Sign ?? y.Sign) = 0w` >>
  Cases_on `float_is_infinite (x : ('t,'w) float)` >>
  Cases_on `float_is_infinite (y : ('t,'w) float)` >>
  Cases_on `mode` >>
  fs [smtfloatTheory.smt_float_fma_def,
    smtfloatTheory.to_binary_rounding_def,
    binary_ieeeTheory.float_mul_add_def,
    smtfloatTheory.canon_def, LET_THM]
QED

Theorem smt_float_fma_finite_round:
  x.Exponent <> UINT_MAXw /\ y.Exponent <> UINT_MAXw /\
  z.Exponent <> UINT_MAXw ==>
  smt_float_fma mode (x : ('t,'w) float) y z =
    let sign_product = x.Sign ?? y.Sign in
    let product = float_to_real x * float_to_real y in
    let addend = float_to_real z in
    let exact = product + addend in
      smt_float_round mode
        ((exact = 0 /\
          (if product = 0 /\ addend = 0 /\ sign_product = z.Sign
           then sign_product = 1w else mode = RTN)) \/ exact < 0)
        exact
Proof
  rpt strip_tac >>
  `float_is_finite x /\ float_is_finite y /\ float_is_finite z` by
    asm_simp_tac std_ss
      [binary_ieeeTheory.float_is_finite_Exponent] >>
  `~float_is_nan x /\ ~float_is_nan y /\ ~float_is_nan z /\
   ~float_is_infinite x /\ ~float_is_infinite y /\
   ~float_is_infinite z` by
    metis_tac [binary_ieeeTheory.float_distinct_finite] >>
  Cases_on `mode` >>
  simp [smtfloatTheory.smt_float_fma_def,
        smtfloatTheory.to_binary_rounding_def,
        binary_ieeeTheory.float_mul_add_def,
        smtfp_float_round_with_flags_snd,
        binary_ieeeTheory.float_round_def,
        smtfloatTheory.smt_float_round_def,
        smtfloatTheory.smt_round_def, LET_THM,
        realTheory.REAL_ENTIRE] >>
  metis_tac []
QED

Theorem smtfp_fma_finite_fields:
  ~smtfp_nan_pattern ex fx /\ ~smtfp_nan_pattern ey fy /\
  ~smtfp_nan_pattern ez fz /\
  ex <> UINT_MAXw /\ ey <> UINT_MAXw /\ ez <> UINT_MAXw ==>
  smtfp_fma mode
    (smtfp_bits sx (ex : 'w word) (fx : 't word))
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz) =
    let x = <|Sign := sx; Exponent := ex; Significand := fx|> in
    let y = <|Sign := sy; Exponent := ey; Significand := fy|> in
    let z = <|Sign := sz; Exponent := ez; Significand := fz|> in
    let product = float_to_real x * float_to_real y in
    let exact = product + float_to_real z in
    let sign_product = sx ?? sy in
      SmtFp (canon (smt_float_round mode
        ((exact = 0 /\
          (if product = 0 /\ float_to_real z = 0 /\
              sign_product = sz
           then sign_product = 1w else mode = RTN)) \/ exact < 0)
        exact))
Proof
  strip_tac >>
  `smtfp_rep (smtfp_bits sx ex fx) =
     <|Sign := sx; Exponent := ex; Significand := fx|> /\
   smtfp_rep (smtfp_bits sy ey fy) =
     <|Sign := sy; Exponent := ey; Significand := fy|> /\
   smtfp_rep (smtfp_bits sz ez fz) =
     <|Sign := sz; Exponent := ez; Significand := fz|>` by
    fs [smtfloatTheory.smtfp_rep_bits,
      smtfloatTheory.canon_def] >>
  rewrite_tac [smtfloatTheory.smtfp_fma_def] >>
  asm_rewrite_tac [] >>
  mp_tac (Q.INST
    [`x` |-> `<|Sign := sx; Exponent := ex; Significand := fx|>
               : ('t,'w) float`,
     `y` |-> `<|Sign := sy; Exponent := ey; Significand := fy|>
               : ('t,'w) float`,
     `z` |-> `<|Sign := sz; Exponent := ez; Significand := fz|>
               : ('t,'w) float`] smt_float_fma_finite_round) >>
  impl_tac >- fs [] >>
  disch_then (fn th => rewrite_tac [th]) >>
  simp [LET_THM]
QED

Theorem smtfp_fma_zero_flags:
  (float_to_real
     (<|Sign := sx; Exponent := ex; Significand := fx|> :
       ('t,'w) float) *
   float_to_real
     (<|Sign := sy; Exponent := ey; Significand := fy|> :
       ('t,'w) float) = 0 <=>
   (ex = 0w /\ fx = 0w) \/ (ey = 0w /\ fy = 0w)) /\
  (float_to_real
     (<|Sign := sz; Exponent := ez; Significand := fz|> :
       ('t,'w) float) = 0 <=> ez = 0w /\ fz = 0w)
Proof
  simp [realTheory.REAL_ENTIRE,
    smtfloatTheory.float_to_real_bits_zero]
QED

Theorem smtfp_fma_nonzero_finite_fields:
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  ~(ex = 0w /\ (fx : 't word) = 0w) /\
  ~(ey = 0w /\ (fy : 't word) = 0w) /\
  ~(ez = 0w /\ (fz : 't word) = 0w) ==>
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz) =
  let x = <|Sign := sx; Exponent := ex; Significand := fx|> in
  let y = <|Sign := sy; Exponent := ey; Significand := fy|> in
  let z = <|Sign := sz; Exponent := ez; Significand := fz|> in
  let exact = float_to_real x * float_to_real y +
    float_to_real z in
    SmtFp (canon (smt_float_round mode
      ((exact = 0 /\ mode = RTN) \/ exact < 0) exact))
Proof
  strip_tac >>
  `~smtfp_nan_pattern ex fx /\
   ~smtfp_nan_pattern ey fy /\
   ~smtfp_nan_pattern ez fz` by
    fs [smtfloatTheory.smtfp_nan_pattern_def] >>
  mp_tac (Q.INST [`ex` |-> `ex : 'w word`,
    `fx` |-> `fx : 't word`,
    `ey` |-> `ey : 'w word`,
    `fy` |-> `fy : 't word`,
    `ez` |-> `ez : 'w word`,
    `fz` |-> `fz : 't word`]
    smtfp_fma_finite_fields) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM] >>
  metis_tac [smtfp_fma_zero_flags]
QED

Theorem smtfp_fma_finite_nonzero_result:
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  (exact : real) =
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) *
    float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) +
    float_to_real
      (<|Sign := sz; Exponent := ez; Significand := fz|> :
        ('t,'w) float) /\
  exact <> 0 ==>
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz) =
  SmtFp (canon (smt_float_round mode (exact < 0) exact))
Proof
  strip_tac >>
  `~smtfp_nan_pattern ex fx /\
   ~smtfp_nan_pattern ey fy /\
   ~smtfp_nan_pattern ez fz` by
    fs [smtfloatTheory.smtfp_nan_pattern_def] >>
  mp_tac (Q.INST [`ex` |-> `ex : 'w word`,
    `fx` |-> `fx : 't word`,
    `ey` |-> `ey : 'w word`,
    `fy` |-> `fy : 't word`,
    `ez` |-> `ez : 'w word`,
    `fz` |-> `fz : 't word`]
    smtfp_fma_finite_fields) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM] >>
  disch_then (fn th => once_rewrite_tac [th]) >>
  `float_to_real
     (<|Sign := sx; Exponent := ex; Significand := fx|> :
       ('t,'w) float) *
   float_to_real
     (<|Sign := sy; Exponent := ey; Significand := fy|> :
       ('t,'w) float) +
   float_to_real
     (<|Sign := sz; Exponent := ez; Significand := fz|> :
       ('t,'w) float) <> 0` by metis_tac [] >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_non_nan_reps:
  ~smtfp_nan_pattern (ex : 'w word) (fx : 't word) /\
  ~smtfp_nan_pattern (ey : 'w word) (fy : 't word) /\
  ~smtfp_nan_pattern (ez : 'w word) (fz : 't word) ==>
  smtfp_rep (smtfp_bits sx ex fx) =
    (<|Sign := sx; Exponent := ex; Significand := fx|> :
      ('t,'w) float) /\
  smtfp_rep (smtfp_bits sy ey fy) =
    (<|Sign := sy; Exponent := ey; Significand := fy|> :
      ('t,'w) float) /\
  smtfp_rep (smtfp_bits sz ez fz) =
    (<|Sign := sz; Exponent := ez; Significand := fz|> :
      ('t,'w) float)
Proof
  strip_tac >>
  asm_simp_tac bool_ss [smtfloatTheory.smtfp_rep_bits,
    smtfloatTheory.canon_def,
    smtfloatTheory.float_bits_is_nan]
QED

Theorem smtfp_fma_three_unpacks:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  words$INT_MAX (:'w) + dimindex (:'t) <=
    words$INT_MAX (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  ~((ex : 'w word) = 0w /\ (fx : 't word) = 0w) /\
  ~((ey : 'w word) = 0w /\ (fy : 't word) = 0w) /\
  ~((ez : 'w word) = 0w /\ (fz : 't word) = 0w) /\
  smtfp_word_unpack (ex : 'w word) (fx : 't word) =
    (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack (ey : 'w word) (fy : 't word) =
    (sigy : 'm word, expy : 'c word) /\
  smtfp_word_unpack (ez : 'w word) (fz : 't word) =
    (sigz : 'm word, expz : 'c word) ==>
  2 ** dimindex (:'t) <= w2n sigx /\
  2 ** dimindex (:'t) <= w2n sigy /\
  2 ** dimindex (:'t) <= w2n sigz /\
  ?ax bx ay by az bz.
    w2i expx = &ax - &bx /\
    w2i expy = &ay - &by /\
    w2i expz = &az - &bz /\
    ax <= 2 * words$INT_MAX (:'w) /\
    ay <= 2 * words$INT_MAX (:'w) /\
    az <= 2 * words$INT_MAX (:'w) /\
    words$INT_MAX (:'w) <= bx /\
    words$INT_MAX (:'w) <= by /\
    words$INT_MAX (:'w) <= bz /\
    bx <= words$INT_MAX (:'w) + dimindex (:'t) /\
    by <= words$INT_MAX (:'w) + dimindex (:'t) /\
    bz <= words$INT_MAX (:'w) + dimindex (:'t) /\
    float_to_real (<|Sign := sx; Exponent := ex;
      Significand := fx|> : ('t,'w) float) =
      ((if sx = 0w then 1 else -1) : real) *
      (&(w2n sigx) * 2 pow ax / 2 pow (bx + dimindex (:'t))) /\
    float_to_real (<|Sign := sy; Exponent := ey;
      Significand := fy|> : ('t,'w) float) =
      ((if sy = 0w then 1 else -1) : real) *
      (&(w2n sigy) * 2 pow ay / 2 pow (by + dimindex (:'t))) /\
    float_to_real (<|Sign := sz; Exponent := ez;
      Significand := fz|> : ('t,'w) float) =
      ((if sz = 0w then 1 else -1) : real) *
      (&(w2n sigz) * 2 pow az / 2 pow (bz + dimindex (:'t)))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (Q.INST [`e` |-> `ex : 'w word`,
    `f` |-> `fx : 't word`, `sig` |-> `sigx : 'm word`,
    `exp` |-> `expx : 'c word`, `s` |-> `sx : word1`]
    smtfloatWordMulTheory.smtfp_word_unpack_exact) >>
  impl_tac >- (rpt conj_tac >> metis_tac []) >>
  mp_tac (Q.INST [`e` |-> `ey : 'w word`,
    `f` |-> `fy : 't word`, `sig` |-> `sigy : 'm word`,
    `exp` |-> `expy : 'c word`, `s` |-> `sy : word1`]
    smtfloatWordMulTheory.smtfp_word_unpack_exact) >>
  impl_tac >- (rpt conj_tac >> metis_tac []) >>
  mp_tac (Q.INST [`e` |-> `ez : 'w word`,
    `f` |-> `fz : 't word`, `sig` |-> `sigz : 'm word`,
    `exp` |-> `expz : 'c word`, `s` |-> `sz : word1`]
    smtfloatWordMulTheory.smtfp_word_unpack_exact) >>
  impl_tac >- (rpt conj_tac >> metis_tac []) >>
  metis_tac []
QED

(* The low operand has already been divided by the exponent gap.  If its
   discarded bits are nonzero, the exact result lies strictly between this
   integer sum or difference and its neighbour.  Select the odd endpoint. *)
Definition smtfp_word_odd_addsub_def:
  smtfp_word_odd_addsub subtract (high : 'a word) low sticky =
    let base = if subtract then high - low else high + low in
      if sticky /\ ~word_lsb base then
        if subtract then base - 1w else base + 1w
      else base
End

Theorem smtfp_word_odd_addsub_zero_low:
  smtfp_word_odd_addsub subtract (high : 'a word) 0w F = high
Proof
  simp [smtfp_word_odd_addsub_def, LET_THM]
QED

Theorem smtfp_word_odd_addsub_zero_high:
  smtfp_word_odd_addsub subtract (0w : 'a word) low F =
    if subtract then -low else low
Proof
  Cases_on `subtract` >>
  simp [smtfp_word_odd_addsub_def, LET_THM]
QED

Theorem smtfp_word_lsb_neg[local]:
  word_lsb (-(low : 'a word)) = word_lsb low
Proof
  `low = n2w (w2n low)` by simp [] >>
  pop_assum SUBST1_TAC >>
  `w2n low <= 2 ** dimindex (:'a)` by
    (mp_tac (Q.SPEC `low : 'a word` wordsTheory.w2n_lt) >>
     simp [wordsTheory.dimword_def]) >>
  simp [wordsTheory.word_2comp_n2w, wordsTheory.word_lsb_n2w,
        arithmeticTheory.LESS_MOD, wordsTheory.w2n_lt,
        arithmeticTheory.ODD_SUB, arithmeticTheory.ODD_EXP_IFF,
        wordsTheory.DIMINDEX_GT_0, wordsTheory.dimword_def]
QED

Theorem smtfp_word_lsb_w2n[local]:
  word_lsb (value : 'a word) = ODD (w2n value)
Proof
  `value = n2w (w2n value)` by simp [] >>
  pop_assum SUBST1_TAC >>
  simp [wordsTheory.word_lsb_n2w,
    wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD,
    wordsTheory.w2n_lt]
QED

Theorem smtfp_word_even_int:
  ((&(w2n (value : 'a word)) : int) % 2 = 0) =
  ~word_lsb value
Proof
  simp [smtfp_word_lsb_w2n, integerTheory.INT_MOD,
    arithmeticTheory.EVEN_MOD2,
    arithmeticTheory.ODD_EVEN]
QED

Theorem smtfp_word_lsl_even:
  0 < k ==> ~word_lsb ((value : 'a word) << k)
Proof
  strip_tac >>
  Cases_on `value` >>
  simp [wordsTheory.WORD_MUL_LSL,
    wordsTheory.word_mul_n2w,
    wordsTheory.word_lsb_n2w,
    arithmeticTheory.ODD_MULT,
    arithmeticTheory.ODD_EXP_IFF]
QED

Theorem smtfp_word_unpack_zero:
  FST (smtfp_word_unpack (0w : 'w word) (0w : 't word) :
    'm word # 'c word) = 0w
Proof
  simp [smtfloatWordMulTheory.smtfp_word_unpack_def,
    smtfloatWordMulTheory.smtfp_word_unpack_significand_def,
    smtfloatWordMulTheory.smtfp_word_normalise_def,
    smtfloatReplayWordTheory.smtfp_word_lsl_bv_exact]
QED

Theorem smtfp_word_fma_product_exact:
  dimindex (:'p) = 2 * dimindex (:'m) ==>
  w2n (smtfp_word_multiply
    (w2w (sigx : 'm word) : 'p word) (w2w (sigy : 'm word))) =
  w2n sigx * w2n sigy
Proof
  strip_tac >>
  qabbrev_tac `nx = w2n sigx` >>
  qabbrev_tac `ny = w2n sigy` >>
  `nx < 2 ** dimindex (:'m) /\ ny < 2 ** dimindex (:'m)` by
    simp [Abbr `nx`, Abbr `ny`, GSYM wordsTheory.dimword_def,
      wordsTheory.w2n_lt] >>
  `nx * ny < 2 ** (2 * dimindex (:'m))` by
    (`2 ** (2 * dimindex (:'m)) =
      2 ** dimindex (:'m) * 2 ** dimindex (:'m)` by
       (rewrite_tac [GSYM arithmeticTheory.EXP_ADD] >>
        AP_TERM_TAC >> decide_tac) >>
     asm_rewrite_tac [] >>
     irule arithmeticTheory.LESS_EQ_LESS_TRANS >>
     qexists_tac `nx * 2 ** dimindex (:'m)` >>
     asm_simp_tac (srw_ss())
       [arithmeticTheory.LE_MULT_LCANCEL,
        arithmeticTheory.LT_MULT_RCANCEL] >>
     decide_tac) >>
  `dimword (:'p) = 2 ** (2 * dimindex (:'m))` by
    asm_simp_tac std_ss [wordsTheory.dimword_def] >>
  `w2n sigx = nx /\ w2n sigy = ny` by
    simp [Abbr `nx`, Abbr `ny`] >>
  asm_simp_tac bool_ss
    [smtfloatWordMulTheory.smtfp_word_multiply_def,
     wordsTheory.w2w_def, wordsTheory.word_mul_n2w,
     wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]
QED

Theorem smtfp_word_shift_extend_exact:
  w2n (value : 'b word) * 2 ** k < dimword (:'a) ==>
  w2n ((w2w value : 'a word) << k) = w2n value * 2 ** k
Proof
  strip_tac >>
  asm_simp_tac bool_ss [wordsTheory.w2w_def,
    wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w,
    wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD,
    Once arithmeticTheory.MULT_COMM]
QED

Theorem smtfp_word_shift_extend_width:
  dimindex (:'b) + k <= dimindex (:'a) ==>
  w2n ((w2w (value : 'b word) : 'a word) << k) =
  w2n value * 2 ** k
Proof
  strip_tac >> irule smtfp_word_shift_extend_exact >>
  `w2n value < 2 ** dimindex (:'b)` by
    simp [GSYM wordsTheory.dimword_def, wordsTheory.w2n_lt] >>
  `w2n value * 2 ** k < 2 ** (dimindex (:'b) + k)` by
    (asm_simp_tac bool_ss [arithmeticTheory.EXP_ADD,
      arithmeticTheory.LT_MULT_RCANCEL,
      arithmeticTheory.ZERO_LT_EXP] >>
     disj1_tac >> decide_tac) >>
  `2 ** (dimindex (:'b) + k) <= 2 ** dimindex (:'a)` by
    simp [arithmeticTheory.EXP_BASE_LE_MONO] >>
  rewrite_tac [wordsTheory.dimword_def] >> decide_tac
QED

(* A nonzero dropped bit cannot arise before four shifts: both working
   significands are multiples of eight.  At such a gap the quotient is
   already far below either normalised high operand. *)
Theorem smtfp_fma_sticky_quotient_bound:
  4 <= j /\ low < 2 ** (2 * t + 5) ==>
  low DIV 2 ** j < 2 ** (2 * t + 1)
Proof
  strip_tac >>
  `0 < 2 ** j` by simp [] >>
  asm_simp_tac bool_ss [arithmeticTheory.DIV_LT_X] >>
  irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
  qexists_tac `2 ** (2 * t + 5)` >>
  asm_rewrite_tac [] >>
  rewrite_tac [GSYM arithmeticTheory.EXP_ADD] >>
  simp [arithmeticTheory.EXP_BASE_LE_MONO]
QED

Theorem smtfp_fma_sticky_separation:
  0 < t /\ 2 ** (2 * t + 3) <= high /\
  quotient < 2 ** (2 * t + 1) ==>
  2 ** (t + 2) <= high - quotient - 1
Proof
  strip_tac >>
  `t + 2 <= 2 * t + 1` by decide_tac >>
  `2 ** (t + 2) <= 2 ** (2 * t + 1)` by
    simp [arithmeticTheory.EXP_BASE_LE_MONO] >>
  `2 ** (2 * t + 3) = 4 * 2 ** (2 * t + 1)` by
    (`2 * t + 3 = 2 + (2 * t + 1)` by decide_tac >>
     asm_rewrite_tac [arithmeticTheory.EXP_ADD] >> simp []) >>
  `0 < 2 ** (2 * t + 1)` by simp [] >>
  decide_tac
QED

Theorem smtfp_fma_sticky_signed_lower:
  0 < t /\ 2 ** (2 * t + 3) <= high /\
  low < 2 ** (2 * t + 5) /\ 4 <= j /\
  quotient = low DIV 2 ** j /\ delta <= 1 /\
  n = (if subtract then &high - &quotient - &delta
       else &high + &quotient + &delta : int) ==>
  &(2 ** (t + 2)) <= n
Proof
  strip_tac >>
  `quotient < 2 ** (2 * t + 1)` by
    metis_tac [smtfp_fma_sticky_quotient_bound] >>
  `2 ** (t + 2) <= high - quotient - 1` by
    metis_tac [smtfp_fma_sticky_separation] >>
  `0 < 2 ** (t + 2)` by simp [] >>
  `2 ** (t + 2) + quotient + delta <= high` by decide_tac >>
  Cases_on `subtract` >>
  fs [integerTheory.INT_ADD, integerTheory.INT_LE] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_fma_sticky_gap:
  low MOD 8 = 0 /\ low MOD 2 ** j <> 0 ==> 4 <= j
Proof
  strip_tac >>
  `low MOD 2 = (low MOD 8) MOD 2 /\
   low MOD 4 = (low MOD 8) MOD 4` by
    (conj_tac
     >- (mp_tac (Q.SPECL [`4`, `2`]
            arithmeticTheory.MOD_MULT_MOD) >> simp []) >>
     mp_tac (Q.SPECL [`2`, `4`]
       arithmeticTheory.MOD_MULT_MOD) >> simp []) >>
  `j = 0 ==> low MOD 2 ** j = 0` by
    (strip_tac >> fs [arithmeticTheory.MOD_ONE]) >>
  `j = 1 ==> low MOD 2 ** j = 0` by
    (strip_tac >> fs []) >>
  `j = 2 ==> low MOD 2 ** j = 0` by
    (strip_tac >> fs []) >>
  `j = 3 ==> low MOD 2 ** j = 0` by
    (strip_tac >> fs []) >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ 4 <= j` by decide_tac >>
  metis_tac []
QED

Theorem smtfp_fma_working_bounds_num:
  2 ** t <= nx /\ nx < 2 ** (t + 1) /\
  2 ** t <= ny /\ ny < 2 ** (t + 1) /\
  2 ** t <= nz /\ nz < 2 ** (t + 1) ==>
  2 ** (2 * t + 3) <= nx * ny * 2 ** 3 /\
  nx * ny * 2 ** 3 < 2 ** (2 * t + 5) /\
  2 ** (2 * t + 3) <= nz * 2 ** (t + 3) /\
  nz * 2 ** (t + 3) < 2 ** (2 * t + 4)
Proof
  strip_tac >>
  `2 ** (2 * t + 3) = 2 ** t * 2 ** t * 2 ** 3 /\
   2 ** (2 * t + 5) =
      2 ** (t + 1) * 2 ** (t + 1) * 2 ** 3 /\
   2 ** (2 * t + 3) = 2 ** t * 2 ** (t + 3) /\
   2 ** (2 * t + 4) = 2 ** (t + 1) * 2 ** (t + 3)` by
    (rewrite_tac [GSYM arithmeticTheory.EXP_ADD] >>
     rpt conj_tac >> AP_TERM_TAC >> decide_tac) >>
  rpt conj_tac
  >- (qpat_x_assum
        `2 ** (2 * t + 3) = 2 ** t * 2 ** t * 2 ** 3`
        (fn th => rewrite_tac [th]) >>
      `2 ** t * 2 ** t <= nx * ny` by
        (irule arithmeticTheory.LESS_MONO_MULT2 >>
         asm_rewrite_tac []) >>
      simp [arithmeticTheory.LE_MULT_RCANCEL])
  >- (qpat_x_assum
        `2 ** (2 * t + 5) = _`
        (fn th => rewrite_tac [th]) >>
      irule arithmeticTheory.LESS_EQ_LESS_TRANS >>
      qexists_tac `nx * 2 ** (t + 1) * 2 ** 3` >>
      asm_simp_tac (srw_ss())
        [arithmeticTheory.LE_MULT_LCANCEL,
         arithmeticTheory.LT_MULT_RCANCEL] >>
      decide_tac)
  >- (qpat_x_assum
        `2 ** (2 * t + 3) = 2 ** t * 2 ** (t + 3)`
        (fn th => rewrite_tac [th]) >>
      asm_simp_tac bool_ss
        [arithmeticTheory.LE_MULT_RCANCEL,
         arithmeticTheory.ZERO_LT_EXP]) >>
  qpat_x_assum `2 ** (2 * t + 4) = _`
    (fn th => rewrite_tac [th]) >>
  simp [arithmeticTheory.LT_MULT_RCANCEL]
QED

Theorem smtfp_fma_working_magnitudes:
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  2 ** dimindex (:'t) <= w2n (sigx : 'm word) /\
  2 ** dimindex (:'t) <= w2n (sigy : 'm word) /\
  2 ** dimindex (:'t) <= w2n (sigz : 'm word) ==>
  let product = smtfp_word_multiply
    (w2w (sigx : 'm word) : 'p word)
    (w2w (sigy : 'm word)) in
  let product_mag = (w2w product : 'a word) << 3 in
  let addend_mag = (w2w sigz : 'a word) <<
    (dimindex (:'t) + 3) in
  2 ** (2 * dimindex (:'t) + 3) <= w2n product_mag /\
  w2n product_mag < 2 ** (2 * dimindex (:'t) + 5) /\
  2 ** (2 * dimindex (:'t) + 3) <= w2n addend_mag /\
  w2n addend_mag < 2 ** (2 * dimindex (:'t) + 4)
Proof
  strip_tac >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `product = smtfp_word_multiply
    (w2w sigx : 'p word) (w2w sigy)` >>
  qabbrev_tac `product_mag = (w2w product : 'a word) << 3` >>
  qabbrev_tac `addend_mag = (w2w sigz : 'a word) << (t + 3)` >>
  `w2n product = w2n sigx * w2n sigy` by
    asm_simp_tac bool_ss [Abbr `product`,
      smtfp_word_fma_product_exact] >>
  `w2n product_mag = w2n product * 2 ** 3` by
    (qunabbrev_tac `product_mag` >>
     irule smtfp_word_shift_extend_width >>
     fs [Abbr `t`]) >>
  `w2n addend_mag = w2n sigz * 2 ** (t + 3)` by
    (qunabbrev_tac `addend_mag` >>
     irule smtfp_word_shift_extend_width >>
     fs [Abbr `t`]) >>
  `w2n sigx < 2 ** (t + 1) /\
   w2n sigy < 2 ** (t + 1) /\
   w2n sigz < 2 ** (t + 1)` by
    (`dimword (:'m) = 2 ** (t + 1)` by
       fs [Abbr `t`, wordsTheory.dimword_def] >>
     metis_tac [wordsTheory.w2n_lt]) >>
  mp_tac (Q.INST
    [`nx` |-> `w2n (sigx : 'm word)`,
     `ny` |-> `w2n (sigy : 'm word)`,
     `nz` |-> `w2n (sigz : 'm word)`, `t` |-> `t`]
    smtfp_fma_working_bounds_num) >>
  impl_tac >- fs [Abbr `t`] >>
  asm_simp_tac bool_ss [LET_THM, Abbr `product`,
    Abbr `product_mag`, Abbr `addend_mag`]
QED

Theorem smtfp_fma_working_values:
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 ==>
  let product = smtfp_word_multiply
    (w2w (sigx : 'm word) : 'p word) (w2w (sigy : 'm word)) in
  let product_mag = (w2w product : 'a word) << 3 in
  let addend_mag = (w2w (sigz : 'm word) : 'a word) <<
    (dimindex (:'t) + 3) in
  w2n product_mag = w2n sigx * w2n sigy * 2 ** 3 /\
  w2n addend_mag = w2n sigz *
    2 ** (dimindex (:'t) + 3)
Proof
  strip_tac >>
  qabbrev_tac `product = smtfp_word_multiply
    (w2w (sigx : 'm word) : 'p word) (w2w sigy)` >>
  `w2n product = w2n sigx * w2n sigy` by
    asm_simp_tac bool_ss [Abbr `product`,
      smtfp_word_fma_product_exact] >>
  `w2n ((w2w (product : 'p word) : 'a word) << 3) =
    w2n product * 2 ** 3` by
    (irule smtfp_word_shift_extend_width >> decide_tac) >>
  `w2n ((w2w (sigz : 'm word) : 'a word) <<
     (dimindex (:'t) + 3)) =
    w2n sigz * 2 ** (dimindex (:'t) + 3)` by
    (irule smtfp_word_shift_extend_width >> decide_tac) >>
  asm_simp_tac bool_ss [LET_THM, Abbr `product`]
QED

Theorem smtfp_fma_dummy_significand[local]:
  dimindex (:'m) = t + 1 ==>
  w2n (n2w (2 ** t) : 'm word) = 2 ** t
Proof
  strip_tac >>
  `2 ** t < dimword (:'m)` by
    (asm_simp_tac std_ss [wordsTheory.dimword_def] >>
     simp [arithmeticTheory.EXP_BASE_LT_MONO]) >>
  asm_simp_tac std_ss [wordsTheory.w2n_n2w,
    arithmeticTheory.LESS_MOD]
QED

Theorem smtfp_fma_working_product_bounds:
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  2 ** dimindex (:'t) <= w2n (sigx : 'm word) /\
  2 ** dimindex (:'t) <= w2n (sigy : 'm word) ==>
  let product = smtfp_word_multiply
    (w2w sigx : 'p word) (w2w sigy) in
  let product_mag = (w2w product : 'a word) << 3 in
    2 ** (2 * dimindex (:'t) + 3) <= w2n product_mag /\
    w2n product_mag < 2 ** (2 * dimindex (:'t) + 5)
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`sigz` |-> `n2w (2 ** dimindex (:'t)) : 'm word`]
    smtfp_fma_working_magnitudes) >>
  impl_tac
  >- asm_simp_tac std_ss [smtfp_fma_dummy_significand] >>
  simp_tac bool_ss [LET_THM] >> metis_tac []
QED

Theorem smtfp_fma_working_addend_bounds:
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  2 ** dimindex (:'t) <= w2n (sigz : 'm word) ==>
  let addend_mag = (w2w sigz : 'a word) <<
    (dimindex (:'t) + 3) in
    2 ** (2 * dimindex (:'t) + 3) <= w2n addend_mag /\
    w2n addend_mag < 2 ** (2 * dimindex (:'t) + 4)
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`sigx` |-> `n2w (2 ** dimindex (:'t)) : 'm word`,
     `sigy` |-> `n2w (2 ** dimindex (:'t)) : 'm word`]
    smtfp_fma_working_magnitudes) >>
  impl_tac
  >- asm_simp_tac std_ss [smtfp_fma_dummy_significand] >>
  simp_tac bool_ss [LET_THM] >> metis_tac []
QED

Theorem smtfp_fma_working_product_zero:
  dimindex (:'p) = 2 * dimindex (:'m) /\
  ((sigx : 'm word) = 0w \/ (sigy : 'm word) = 0w) ==>
  ((w2w (smtfp_word_multiply
      (w2w sigx : 'p word) (w2w sigy)) : 'a word) << 3) = 0w
Proof
  strip_tac >>
  `w2n (smtfp_word_multiply
    (w2w sigx : 'p word) (w2w sigy)) =
    w2n sigx * w2n sigy` by
    (irule smtfp_word_fma_product_exact >>
     asm_rewrite_tac []) >>
  `smtfp_word_multiply
    (w2w sigx : 'p word) (w2w sigy) = 0w` by
    (metis_tac [wordsTheory.w2n_eq_0,
      arithmeticTheory.MULT_CLAUSES]) >>
  simp []
QED

Theorem smtfp_fma_working_addend_zero:
  (sigz : 'm word) = 0w ==>
  ((w2w sigz : 'a word) << k) = 0w
Proof
  simp []
QED

Theorem smtfp_fma_working_optional_bounds:
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  ((sigx : 'm word) = 0w \/ (sigy : 'm word) = 0w \/
    (2 ** dimindex (:'t) <= w2n sigx /\
     2 ** dimindex (:'t) <= w2n (sigy : 'm word))) /\
  ((sigz : 'm word) = 0w \/
    2 ** dimindex (:'t) <= w2n sigz) ==>
  let product = smtfp_word_multiply
    (w2w sigx : 'p word) (w2w (sigy : 'm word)) in
  let product_mag = (w2w product : 'a word) << 3 in
  let addend_mag = (w2w sigz : 'a word) <<
    (dimindex (:'t) + 3) in
    (product_mag = 0w \/
      (2 ** (2 * dimindex (:'t) + 3) <= w2n product_mag /\
       w2n product_mag < 2 ** (2 * dimindex (:'t) + 5))) /\
    (addend_mag = 0w \/
      (2 ** (2 * dimindex (:'t) + 3) <= w2n addend_mag /\
       w2n addend_mag < 2 ** (2 * dimindex (:'t) + 4)))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  simp_tac bool_ss [LET_THM] >>
  conj_tac
  >- (Cases_on `(sigx : 'm word) = 0w \/ (sigy : 'm word) = 0w`
      >- (disj1_tac >>
          metis_tac [smtfp_fma_working_product_zero]) >>
      disj2_tac >>
      mp_tac (Q.INST [`sigx` |-> `sigx : 'm word`,
        `sigy` |-> `sigy : 'm word`]
        smtfp_fma_working_product_bounds) >>
      impl_tac >- fs [] >>
      simp_tac bool_ss [LET_THM]) >>
  Cases_on `(sigz : 'm word) = 0w`
  >- (disj1_tac >>
      irule smtfp_fma_working_addend_zero >>
      asm_rewrite_tac []) >>
  disj2_tac >>
  mp_tac (Q.INST [`sigz` |-> `sigz : 'm word`]
    smtfp_fma_working_addend_bounds) >>
  impl_tac >- fs [] >>
  simp_tac bool_ss [LET_THM]
QED

Theorem smtfp_fma_shift_mod_eight:
  w2n (shifted : 'a word) = n * 2 ** (k + 3) ==>
  w2n shifted MOD 8 = 0
Proof
  strip_tac >>
  qpat_x_assum `w2n shifted = _`
    (fn th => once_rewrite_tac [th]) >>
  `2 ** (k + 3) = 2 ** k * 8` by
    simp [arithmeticTheory.EXP_ADD] >>
  `n * 2 ** (k + 3) = (n * 2 ** k) * 8` by
    (qpat_x_assum `2 ** (k + 3) = _`
       (fn th => rewrite_tac [th]) >>
     MATCH_ACCEPT_TAC arithmeticTheory.MULT_ASSOC) >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  MATCH_MP_TAC arithmeticTheory.MOD_EQ_0 >>
  EVAL_TAC
QED

Theorem smtfp_fma_working_mod_eight:
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 ==>
  w2n (((w2w (product : 'p word) : 'a word) << 3)) MOD 8 = 0 /\
  w2n (((w2w (sigz : 'm word) : 'a word) <<
    (dimindex (:'t) + 3))) MOD 8 = 0
Proof
  strip_tac >>
  `dimindex (:'p) + 3 <= dimindex (:'a) /\
   dimindex (:'m) + (dimindex (:'t) + 3) <=
     dimindex (:'a)` by decide_tac >>
  `w2n ((w2w (product : 'p word) : 'a word) << 3) =
     w2n product * 2 ** 3 /\
   w2n ((w2w (sigz : 'm word) : 'a word) <<
     (dimindex (:'t) + 3)) =
     w2n sigz * 2 ** (dimindex (:'t) + 3)` by
    (conj_tac >> irule smtfp_word_shift_extend_width >>
     decide_tac) >>
  conj_tac
  >- (mp_tac (Q.INST
        [`shifted` |-> `(w2w (product : 'p word) : 'a word) << 3`,
         `n` |-> `w2n (product : 'p word)`, `k` |-> `0`]
        smtfp_fma_shift_mod_eight) >>
      asm_rewrite_tac [arithmeticTheory.ADD_CLAUSES]) >>
  mp_tac (Q.INST
    [`shifted` |-> `(w2w (sigz : 'm word) : 'a word) <<
       (dimindex (:'t) + 3)`,
     `n` |-> `w2n (sigz : 'm word)`,
     `k` |-> `dimindex (:'t)`]
    smtfp_fma_shift_mod_eight) >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_mod_eight_even:
  w2n (value : 'a word) MOD 8 = 0 ==>
  ~word_lsb value
Proof
  strip_tac >>
  `w2n value = 8 * (w2n value DIV 8)` by
    (mp_tac (Q.SPEC `8` arithmeticTheory.DIVISION) >>
     simp [arithmeticTheory.MULT_COMM] >>
     disch_then (mp_tac o Q.SPEC `w2n (value : 'a word)`) >>
     asm_rewrite_tac [arithmeticTheory.ADD_CLAUSES]) >>
  rewrite_tac [smtfp_word_lsb_w2n] >>
  qpat_x_assum `w2n value = _` (fn th =>
    once_rewrite_tac [th]) >>
  simp [arithmeticTheory.ODD_MULT]
QED

Theorem smtfp_fma_ordered_magnitude_bounds:
  lower <= w2n (product_mag : 'a word) /\
  lower <= w2n (addend_mag : 'a word) /\
  w2n product_mag < upper /\
  w2n addend_mag < upper /\
  w2n product_mag MOD 8 = 0 /\
  w2n addend_mag MOD 8 = 0 /\
  (high_word : 'a word) =
    (if choose_product then product_mag else addend_mag) /\
  (low_word : 'a word) =
    (if choose_product then addend_mag else product_mag) ==>
  w2n high_word < upper /\ w2n low_word < upper /\
  w2n low_word MOD 8 = 0 /\ ~word_lsb high_word /\
  (sticky ==> lower <= w2n high_word)
Proof
  strip_tac >>
  Cases_on `choose_product` >>
  fs [smtfp_fma_mod_eight_even]
QED

Theorem smtfp_fma_signed_sum_capacity:
  dimindex (:'a) = 2 * t + 7 /\
  high < 2 ** (2 * t + 5) /\
  low < 2 ** (2 * t + 5) ==>
  high + low + 1 < words$INT_MIN (:'a)
Proof
  strip_tac >>
  `words$INT_MIN (:'a) = 2 ** (2 * t + 6)` by
    (`dimindex (:'a) - 1 = 2 * t + 6` by decide_tac >>
     asm_simp_tac std_ss [wordsTheory.INT_MIN_def]) >>
  `2 ** (2 * t + 6) = 2 * 2 ** (2 * t + 5)` by
    (`2 * t + 6 = 1 + (2 * t + 5)` by decide_tac >>
     asm_rewrite_tac [arithmeticTheory.EXP_ADD] >> simp []) >>
  decide_tac
QED

Theorem smtfp_word_lsb_even_addsub[local]:
  ~word_lsb (high : 'a word) ==>
  (word_lsb (high + low) = word_lsb low) /\
  (word_lsb (high - low) = word_lsb low)
Proof
  strip_tac >>
  `!left right : 'a word.
     word_lsb (left + right) =
     (word_lsb left <> word_lsb right)` by
    (rpt gen_tac >> Cases_on `left` >> Cases_on `right` >>
     simp [wordsTheory.word_add_n2w, wordsTheory.word_lsb_n2w,
       arithmeticTheory.ODD_ADD]) >>
  asm_simp_tac bool_ss [wordsTheory.word_sub_def,
    smtfp_word_lsb_neg]
QED

Theorem smtfp_word_odd_addsub_even:
  ~word_lsb (high : 'a word) ==>
  smtfp_word_odd_addsub subtract high low sticky =
    let base = if subtract then high - low else high + low in
      if sticky /\ ~word_lsb low then
        if subtract then base - 1w else base + 1w
      else base
Proof
  strip_tac >>
  `word_lsb (if subtract then high - low else high + low) =
   word_lsb low` by
    (Cases_on `subtract` >>
     asm_simp_tac bool_ss [smtfp_word_lsb_even_addsub]) >>
  asm_simp_tac bool_ss [smtfp_word_odd_addsub_def, LET_THM]
QED

(* The working word has a spare sign bit.  These bounds let the integer
   interpretation commute with every sum, difference and odd correction. *)
Theorem smtfp_word_addsub_signed[local]:
  w2n (high : 'a word) + w2n low + 1 < INT_MIN (:'a) ==>
  w2i (high + low) = &(w2n high + w2n low) /\
  w2i (high + low + 1w) = &(w2n high + w2n low + 1) /\
  w2i (high - low) = &(w2n high) - &(w2n low) /\
  w2i (high - low - 1w) = &(w2n high) - &(w2n low) - 1
Proof
  strip_tac >>
  qabbrev_tac `h = w2n high` >>
  qabbrev_tac `l = w2n low` >>
  `high + low = i2w (&h + &l) /\
   high - low = i2w (&h - &l)` by
    (simp [Abbr `h`, Abbr `l`,
      GSYM integer_wordTheory.word_add_i2w_w2n,
      GSYM integer_wordTheory.word_sub_i2w_w2n]) >>
  `high + low + 1w = i2w (&h + &l + 1) /\
   high - low - 1w = i2w (&h - &l - 1)` by
    (conj_tac
     >- (qpat_x_assum `high + low = _` SUBST1_TAC >>
         simp [GSYM integer_wordTheory.i2w_pos,
           integer_wordTheory.word_i2w_add,
           integerTheory.INT_ADD]) >>
     qpat_x_assum `high - low = _` SUBST1_TAC >>
     simp [wordsTheory.word_sub_def,
       GSYM integer_wordTheory.i2w_minus_1,
       integer_wordTheory.word_i2w_add,
       integerTheory.int_sub]) >>
  `integer_word$INT_MIN (:'a) <= &h - &l - 1 /\
   &h + &l + 1 <= integer_word$INT_MAX (:'a)` by
    (fs [Abbr `h`, Abbr `l`, integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def,
       wordsTheory.INT_MAX_def, integerTheory.INT_ADD,
       integerTheory.INT_LT, integerTheory.INT_LE] >>
     intLib.ARITH_TAC) >>
  `integer_word$INT_MIN (:'a) <= &h - &l /\
   &h - &l <= integer_word$INT_MAX (:'a) /\
   integer_word$INT_MIN (:'a) <= &h + &l /\
   &h + &l <= integer_word$INT_MAX (:'a)` by
    intLib.ARITH_TAC >>
  asm_simp_tac std_ss [integer_wordTheory.w2i_i2w,
    integerTheory.INT_ADD] >>
  rpt conj_tac >>
  MATCH_MP_TAC integer_wordTheory.w2i_i2w >>
  asm_simp_tac std_ss [integerTheory.INT_ADD] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_word_odd_addsub_signed:
  ~word_lsb (high : 'a word) /\
  w2n high + w2n low + 1 < INT_MIN (:'a) ==>
  w2i (smtfp_word_odd_addsub subtract high low sticky) =
    let delta = if sticky /\ ~word_lsb low then 1 else 0 in
      if subtract then &(w2n high) - &(w2n low) - &delta
      else &(w2n high) + &(w2n low) + &delta
Proof
  strip_tac >>
  mp_tac smtfp_word_addsub_signed >>
  impl_tac >- asm_rewrite_tac [] >>
  strip_tac >>
  asm_simp_tac bool_ss [smtfp_word_odd_addsub_even, LET_THM] >>
  Cases_on `subtract` >> Cases_on `sticky` >>
  Cases_on `word_lsb low` >>
  asm_simp_tac std_ss [integerTheory.INT_ADD,
    integerTheory.INT_SUB] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_word_fma_addsub_exact:
  dimindex (:'a) = 2 * t + 7 /\
  w2n (high : 'a word) < 2 ** (2 * t + 5) /\
  w2n low < 2 ** (2 * t + 5) /\
  ~word_lsb high ==>
  w2i (smtfp_word_odd_addsub subtract high low sticky) =
    let delta = if sticky /\ ~word_lsb low then 1 else 0 in
      if subtract then &(w2n high) - &(w2n low) - &delta
      else &(w2n high) + &(w2n low) + &delta
Proof
  strip_tac >>
  irule smtfp_word_odd_addsub_signed >>
  asm_rewrite_tac [] >>
  irule smtfp_fma_signed_sum_capacity >>
  qexists_tac `t` >> asm_rewrite_tac []
QED

Theorem smtfp_fma_aligned_sum_capacity:
  dimindex (:'a) = 2 * t + 7 /\
  w2n (high : 'a word) < 2 ** (2 * t + 5) /\
  w2n (data : 'a word) < 2 ** (2 * t + 5) /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, sticky) ==>
  w2n high + w2n quotient + 1 < INT_MIN (:'a)
Proof
  strip_tac >>
  `w2n quotient = w2n data DIV 2 ** w2n amount` by
    metis_tac [smtfp_word_align_sticky_exact] >>
  `w2n quotient <= w2n data` by
    asm_simp_tac std_ss [arithmeticTheory.DIV_LESS_EQ] >>
  irule smtfp_fma_signed_sum_capacity >>
  qexists_tac `t` >>
  asm_rewrite_tac [] >> decide_tac
QED

Theorem smtfp_word_quotient_parity:
  w2n (quotient : 'a word) = n ==>
  (((&n : int) % 2 = 0) = ~word_lsb quotient)
Proof
  strip_tac >>
  asm_rewrite_tac [GSYM smtfp_word_even_int]
QED

Theorem smtfp_word_odd_addsub_sticky_exact:
  smtfp_word_align_sticky (data : 'a word) (amount : 'c word) =
    (quotient, sticky) /\
  sticky /\ ~word_lsb (high : 'a word) /\
  w2n high + w2n quotient + 1 < INT_MIN (:'a) ==>
  let n = w2i
    (smtfp_word_odd_addsub subtract high quotient sticky) in
  let exact = if subtract then
      &(w2n high) - &(w2n data) / &(2 ** w2n amount)
    else &(w2n high) + &(w2n data) / &(2 ** w2n amount) in
    n % 2 = 1 /\ real_of_int n - 1 < exact /\
    exact < real_of_int n + 1
Proof
  strip_tac >>
  `w2n quotient = w2n data DIV 2 ** w2n amount /\
   w2n data MOD 2 ** w2n amount <> 0` by
    metis_tac [smtfp_word_align_sticky_exact] >>
  `w2i (smtfp_word_odd_addsub subtract high quotient sticky) =
    let delta = if sticky /\ ~word_lsb quotient then 1 else 0 in
      if subtract then &(w2n high) - &(w2n quotient) - &delta
      else &(w2n high) + &(w2n quotient) + &delta` by
    (irule smtfp_word_odd_addsub_signed >>
     asm_rewrite_tac []) >>
  mp_tac (Q.INST
    [`a` |-> `&(w2n (high : 'a word)) : int`,
     `b` |-> `w2n (data : 'a word)`,
     `j` |-> `w2n (amount : 'c word)`]
    (SPEC_ALL smtfp_round_to_odd_addsub_cut)) >>
  impl_tac >- asm_simp_tac bool_ss [smtfp_word_even_int] >>
  simp_tac bool_ss [LET_THM] >>
  strip_tac >>
  mp_tac (Q.INST
    [`n` |-> `w2n (data : 'a word) DIV
      2 ** w2n (amount : 'c word)`,
     `quotient` |-> `quotient : 'a word`]
    smtfp_word_quotient_parity) >>
  impl_tac >- asm_rewrite_tac [] >>
  strip_tac >>
  Cases_on `subtract` >>
  Cases_on `word_lsb quotient` >>
  fs [LET_THM] >>
  metis_tac []
QED

Theorem smtfp_word_odd_addsub_no_sticky_exact:
  smtfp_word_align_sticky (data : 'a word) (amount : 'c word) =
    (quotient, F) /\
  ~word_lsb (high : 'a word) /\
  w2n high + w2n quotient + 1 < INT_MIN (:'a) ==>
  real_of_int
    (w2i (smtfp_word_odd_addsub subtract high quotient F)) =
    if subtract then
      &(w2n high) - &(w2n data) / &(2 ** w2n amount)
    else &(w2n high) + &(w2n data) / &(2 ** w2n amount)
Proof
  strip_tac >>
  `w2n (quotient : 'a word) =
     w2n (data : 'a word) DIV 2 ** w2n (amount : 'c word) /\
   w2n (data : 'a word) MOD 2 ** w2n (amount : 'c word) = 0` by
    (drule smtfp_word_align_sticky_exact >> simp []) >>
  `w2i (smtfp_word_odd_addsub subtract high quotient F) =
    if subtract then &(w2n high) - &(w2n quotient)
    else &(w2n high) + &(w2n quotient)` by
    (mp_tac (Q.INST
       [`subtract` |-> `subtract`,
        `high` |-> `high : 'a word`,
        `low` |-> `quotient : 'a word`,
        `sticky` |-> `F`]
       smtfp_word_odd_addsub_signed) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp [LET_THM]) >>
  `(&(w2n data) : real) / &(2 ** w2n amount) =
   &(w2n quotient)` by
    asm_simp_tac std_ss [smtfp_real_cut_no_sticky] >>
  Cases_on `subtract` >>
  simp [real_of_int_add, real_of_int_sub,
    real_of_int_num]
QED

Theorem smtfp_fma_round_alike_chain:
  2 <= dimindex (:'w) /\ 0 <= x /\
  smtfp_round_to_odd (dimindex (:'t)) n
    (x * 2 pow b / 2 pow a) /\
  smtfp_round_to_odd (dimindex (:'t)) m
    ((&n * 2 pow a / 2 pow b) * 2 pow d / 2 pow c) ==>
  (smt_float_round mode (sign = (1w : word1))
    (if sign = 0w then x else -x) : ('t,'w) float) =
  smt_float_round mode (sign = 1w)
    (if sign = 0w then &m * 2 pow c / 2 pow d
     else -(&m * 2 pow c / 2 pow d))
Proof
  strip_tac >>
  mp_tac (Q.INST [`n` |-> `n`, `x` |-> `x`,
      `a` |-> `a`, `b` |-> `b`,
      `mode` |-> `mode`, `sign` |-> `sign`]
    (SPEC_ALL smtfloatRoundTheory.smtfp_round_alike)) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [th]) >>
  mp_tac (Q.INST [`n` |-> `m`,
      `x` |-> `&n * 2 pow a / 2 pow b`,
      `a` |-> `c`, `b` |-> `d`,
      `mode` |-> `mode`, `sign` |-> `sign`]
    (SPEC_ALL smtfloatRoundTheory.smtfp_round_alike)) >>
  impl_tac
  >- (asm_rewrite_tac [] >>
      simp [realTheory.REAL_LE_DIV,
        realTheory.REAL_LE_MUL]) >>
  disch_then (fn th => rewrite_tac [th])
QED

Theorem smtfp_fma_scale_nonnegative:
  0 <= (r : real) ==> 0 <= r * 2 pow a / 2 pow b
Proof
  strip_tac >>
  irule realTheory.REAL_LE_DIV >>
  conj_tac >- (irule realTheory.REAL_LE_MUL >>
    asm_rewrite_tac [] >> simp []) >>
  simp []
QED

Theorem smtfp_fma_sign_abs:
  ((if base_sign = 0w then 1 else -1) : real) * exact =
  if (base_sign : word1) ?? (if negative then 1w else 0w) = 0w then
    (if negative then -exact else exact)
  else -(if negative then -exact else exact)
Proof
  wordsLib.Cases_on_word_value `base_sign` >>
  Cases_on `negative` >>
  simp [realTheory.REAL_MUL_LID,
    realTheory.REAL_MUL_LNEG] >>
  EVAL_TAC >> realLib.REAL_ARITH_TAC
QED

Theorem smtfp_fma_signed_addsub:
  ((if high_sign = 0w then 1 else -1) : real) *
    (if (high_sign : word1) = low_sign then high + low
     else high - low) =
  (if high_sign = 0w then high else -high) +
  (if low_sign = 0w then low else -low)
Proof
  wordsLib.Cases_on_word_value `high_sign` >>
  wordsLib.Cases_on_word_value `low_sign` >>
  simp [realTheory.REAL_MUL_LID,
    realTheory.REAL_MUL_LNEG] >>
  realLib.REAL_ARITH_TAC
QED

Theorem smtfp_fma_product_sign:
  ((if sx = 0w then 1 else -1) : real) * x *
  ((if sy = 0w then 1 else -1) * y) =
  if ((sx : word1) ?? sy) = 0w then x * y else -(x * y)
Proof
  wordsLib.Cases_on_word_value `sx` >>
  wordsLib.Cases_on_word_value `sy` >>
  simp [realTheory.REAL_MUL_LID,
    realTheory.REAL_MUL_LNEG] >>
  EVAL_TAC >> RealField.REAL_FIELD_TAC
QED

Theorem smtfp_fma_signed_negative:
  exact <> 0 /\ (exact < 0 <=> negative) ==>
  (((if base_sign = 0w then 1 else -1) : real) * exact < 0 <=>
   ((base_sign : word1) ?? (if negative then 1w else 0w)) = 1w)
Proof
  strip_tac >>
  wordsLib.Cases_on_word_value `base_sign` >>
  Cases_on `negative` >>
  simp [realTheory.REAL_MUL_LID,
    realTheory.REAL_MUL_LNEG] >>
  EVAL_TAC >> realLib.REAL_ASM_ARITH_TAC
QED

Theorem smtfp_fma_nonzero_scaled_sign:
  0 < (r : real) ==>
  0 < r * 2 pow a / 2 pow b /\
  ((if (sign : word1) = 0w then
      r * 2 pow a / 2 pow b
    else -(r * 2 pow a / 2 pow b)) < 0 <=> sign = 1w)
Proof
  strip_tac >>
  `0 < r * 2 pow a / 2 pow b` by
    (irule realTheory.REAL_LT_DIV >>
     simp [realTheory.REAL_LT_MUL]) >>
  `~(r * 2 pow a / 2 pow b < 0) /\
   -(r * 2 pow a / 2 pow b) < 0` by
    (conj_tac
     >- realLib.REAL_ASM_ARITH_TAC >>
     metis_tac [realTheory.REAL_NEG_LT0]) >>
  asm_rewrite_tac [] >>
  wordsLib.Cases_on_word_value `sign` >>
  EVAL_TAC >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_nonzero_round_sign:
  0 < (r : real) /\
  exact = (if (sign : word1) = 0w then
    r * 2 pow a / 2 pow b
    else -(r * 2 pow a / 2 pow b)) ==>
  ((exact = 0 /\ zero_negative) \/ exact < 0 <=> sign = 1w)
Proof
  strip_tac >>
  mp_tac (Q.INST [`r` |-> `r : real`,
    `a` |-> `a`, `b` |-> `b`,
    `sign` |-> `sign : word1`]
    smtfp_fma_nonzero_scaled_sign) >>
  impl_tac >- asm_rewrite_tac [] >>
  strip_tac >>
  `exact <> 0` by
    (Cases_on `sign = 0w` >>
     asm_simp_tac bool_ss [] >>
     realLib.REAL_ASM_ARITH_TAC) >>
  asm_simp_tac bool_ss []
QED

Theorem smtfp_fma_working_real_exact:
  px = ((if sx = 0w then 1 else -1) : real) *
    (&nx * 2 pow ax / 2 pow (bx + t)) /\
  py = ((if sy = 0w then 1 else -1) : real) *
    (&ny * 2 pow ay / 2 pow (by + t)) /\
  pz = ((if sz = 0w then 1 else -1) : real) *
    (&nz * 2 pow az / 2 pow (bz + t)) /\
  product_mag = nx * ny * 2 ** 3 /\
  addend_mag = nz * 2 ** (t + 3) ==>
  (px : real) * py + pz =
  (if ((sx : word1) ?? (sy : word1)) = 0w then
     &product_mag * 2 pow (ax + ay) /
       2 pow (bx + by + 2 * t + 3)
   else -(&product_mag * 2 pow (ax + ay) /
       2 pow (bx + by + 2 * t + 3))) +
  (if (sz : word1) = 0w then
     &addend_mag * 2 pow az / 2 pow (bz + 2 * t + 3)
   else -(&addend_mag * 2 pow az / 2 pow (bz + 2 * t + 3)))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `(&nx * 2 pow ax / 2 pow (bx + t)) *
   (&ny * 2 pow ay / 2 pow (by + t)) =
   &product_mag * 2 pow (ax + ay) /
     2 pow (bx + by + 2 * t + 3)` by
    (qpat_x_assum `product_mag = _`
      (fn th => once_rewrite_tac [th]) >>
     MATCH_ACCEPT_TAC smtfp_fma_product_working_scale) >>
  `(&nz : real) * 2 pow az / 2 pow (bz + t) =
   &addend_mag * 2 pow az / 2 pow (bz + 2 * t + 3)` by
    (qpat_x_assum `addend_mag = _`
      (fn th => once_rewrite_tac [th]) >>
     MATCH_ACCEPT_TAC smtfp_fma_addend_working_scale) >>
  `px * py =
   if ((sx : word1) ?? (sy : word1)) = 0w then
     &product_mag * 2 pow (ax + ay) /
       2 pow (bx + by + 2 * t + 3)
   else -(&product_mag * 2 pow (ax + ay) /
       2 pow (bx + by + 2 * t + 3))` by
    (qpat_x_assum `px = _`
       (fn th => once_rewrite_tac [th]) >>
     qpat_x_assum `py = _`
       (fn th => once_rewrite_tac [th]) >>
     once_rewrite_tac [smtfp_fma_product_sign] >>
     qpat_x_assum
       `(&nx * 2 pow ax / 2 pow (bx + t)) * _ = _`
       (fn th => once_rewrite_tac [th]) >>
     REFL_TAC) >>
  `pz =
   if (sz : word1) = 0w then
     &addend_mag * 2 pow az / 2 pow (bz + 2 * t + 3)
   else -(&addend_mag * 2 pow az / 2 pow (bz + 2 * t + 3))` by
    (qpat_x_assum `pz = _`
       (fn th => once_rewrite_tac [th]) >>
     Cases_on `sz = (0w : word1)` >>
     asm_simp_tac bool_ss [realTheory.REAL_MUL_LID,
       realTheory.REAL_MUL_LNEG] >>
     qpat_x_assum `(&nz : real) * 2 pow az / _ = _`
       (fn th => once_rewrite_tac [th]) >>
     REFL_TAC) >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_three_working_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  words$INT_MAX (:'w) + dimindex (:'t) <=
    words$INT_MAX (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  ~((ex : 'w word) = 0w /\ (fx : 't word) = 0w) /\
  ~((ey : 'w word) = 0w /\ (fy : 't word) = 0w) /\
  ~((ez : 'w word) = 0w /\ (fz : 't word) = 0w) /\
  smtfp_word_unpack ex fx =
    (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack ey fy =
    (sigy : 'm word, expy : 'c word) /\
  smtfp_word_unpack ez fz =
    (sigz : 'm word, expz : 'c word) ==>
  let product = smtfp_word_multiply
    (w2w (sigx : 'm word) : 'p word)
    (w2w (sigy : 'm word)) in
  let product_mag = (w2w product : 'a word) << 3 in
  let addend_mag = (w2w sigz : 'a word) <<
    (dimindex (:'t) + 3) in
  2 ** (2 * dimindex (:'t) + 3) <= w2n product_mag /\
  w2n product_mag < 2 ** (2 * dimindex (:'t) + 5) /\
  2 ** (2 * dimindex (:'t) + 3) <= w2n addend_mag /\
  w2n addend_mag < 2 ** (2 * dimindex (:'t) + 4) /\
  w2n product_mag MOD 8 = 0 /\
  w2n addend_mag MOD 8 = 0 /\
  ?ax bx ay by az bz.
    w2i expx = &ax - &bx /\
    w2i expy = &ay - &by /\
    w2i expz = &az - &bz /\
    ax <= 2 * words$INT_MAX (:'w) /\
    ay <= 2 * words$INT_MAX (:'w) /\
    az <= 2 * words$INT_MAX (:'w) /\
    words$INT_MAX (:'w) <= bx /\
    words$INT_MAX (:'w) <= by /\
    words$INT_MAX (:'w) <= bz /\
    bx <= words$INT_MAX (:'w) + dimindex (:'t) /\
    by <= words$INT_MAX (:'w) + dimindex (:'t) /\
    bz <= words$INT_MAX (:'w) + dimindex (:'t) /\
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) *
    float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) +
    float_to_real
      (<|Sign := sz; Exponent := ez; Significand := fz|> :
        ('t,'w) float) =
      (if ((sx : word1) ?? (sy : word1)) = 0w then
         &(w2n product_mag) * 2 pow (ax + ay) /
           2 pow (bx + by + 2 * dimindex (:'t) + 3)
       else -(&(w2n product_mag) * 2 pow (ax + ay) /
           2 pow (bx + by + 2 * dimindex (:'t) + 3))) +
      (if (sz : word1) = 0w then
         &(w2n addend_mag) * 2 pow az /
           2 pow (bz + 2 * dimindex (:'t) + 3)
       else -(&(w2n addend_mag) * 2 pow az /
           2 pow (bz + 2 * dimindex (:'t) + 3)))
Proof
  strip_tac >>
  `2 ** dimindex (:'t) <= w2n (sigx : 'm word) /\
   2 ** dimindex (:'t) <= w2n (sigy : 'm word) /\
   2 ** dimindex (:'t) <= w2n (sigz : 'm word) /\
   ?ax bx ay by az bz.
     w2i (expx : 'c word) = &ax - &bx /\
     w2i (expy : 'c word) = &ay - &by /\
     w2i (expz : 'c word) = &az - &bz /\
     ax <= 2 * words$INT_MAX (:'w) /\
     ay <= 2 * words$INT_MAX (:'w) /\
     az <= 2 * words$INT_MAX (:'w) /\
     words$INT_MAX (:'w) <= bx /\
     words$INT_MAX (:'w) <= by /\
     words$INT_MAX (:'w) <= bz /\
     bx <= words$INT_MAX (:'w) + dimindex (:'t) /\
     by <= words$INT_MAX (:'w) + dimindex (:'t) /\
     bz <= words$INT_MAX (:'w) + dimindex (:'t) /\
     float_to_real
       (<|Sign := sx; Exponent := ex; Significand := fx|> :
         ('t,'w) float) =
       ((if sx = 0w then 1 else -1) : real) *
       (&(w2n (sigx : 'm word)) * 2 pow ax /
         2 pow (bx + dimindex (:'t))) /\
     float_to_real
       (<|Sign := sy; Exponent := ey; Significand := fy|> :
         ('t,'w) float) =
       ((if sy = 0w then 1 else -1) : real) *
       (&(w2n (sigy : 'm word)) * 2 pow ay /
         2 pow (by + dimindex (:'t))) /\
     float_to_real
       (<|Sign := sz; Exponent := ez; Significand := fz|> :
         ('t,'w) float) =
       ((if sz = 0w then 1 else -1) : real) *
       (&(w2n (sigz : 'm word)) * 2 pow az /
         2 pow (bz + dimindex (:'t)))` by
    (MATCH_MP_TAC smtfp_fma_three_unpacks >>
     asm_rewrite_tac []) >>
  `w2n ((w2w (smtfp_word_multiply
     (w2w (sigx : 'm word) : 'p word)
     (w2w (sigy : 'm word)) :
       'p word) : 'a word) << 3) =
     w2n (sigx : 'm word) * w2n (sigy : 'm word) * 2 ** 3 /\
   w2n ((w2w (sigz : 'm word) : 'a word) <<
     (dimindex (:'t) + 3)) =
     w2n (sigz : 'm word) * 2 ** (dimindex (:'t) + 3)` by
    (mp_tac smtfp_fma_working_values >>
     asm_simp_tac bool_ss [LET_THM]) >>
  `2 ** (2 * dimindex (:'t) + 3) <=
     w2n ((w2w (smtfp_word_multiply
       (w2w (sigx : 'm word) : 'p word)
       (w2w (sigy : 'm word)) :
         'p word) : 'a word) << 3) /\
   w2n ((w2w (smtfp_word_multiply
       (w2w (sigx : 'm word) : 'p word)
       (w2w (sigy : 'm word)) :
         'p word) : 'a word) << 3) <
     2 ** (2 * dimindex (:'t) + 5) /\
   2 ** (2 * dimindex (:'t) + 3) <=
     w2n ((w2w (sigz : 'm word) : 'a word) <<
       (dimindex (:'t) + 3)) /\
   w2n ((w2w (sigz : 'm word) : 'a word) <<
     (dimindex (:'t) + 3)) <
     2 ** (2 * dimindex (:'t) + 4)` by
    (mp_tac smtfp_fma_working_magnitudes >>
     asm_simp_tac bool_ss [LET_THM]) >>
  `w2n ((w2w (smtfp_word_multiply
       (w2w (sigx : 'm word) : 'p word)
       (w2w (sigy : 'm word)) :
         'p word) : 'a word) << 3) MOD 8 = 0 /\
   w2n ((w2w (sigz : 'm word) : 'a word) <<
     (dimindex (:'t) + 3)) MOD 8 = 0` by
    (conj_tac
     >- (MATCH_MP_TAC (Q.INST
           [`n` |-> `w2n (sigx : 'm word) *
              w2n (sigy : 'm word)`,
            `k` |-> `0`] smtfp_fma_shift_mod_eight) >>
         asm_rewrite_tac [arithmeticTheory.ADD_CLAUSES] >>
         REFL_TAC) >>
     MATCH_MP_TAC (Q.INST
       [`n` |-> `w2n (sigz : 'm word)`,
        `k` |-> `dimindex (:'t)`]
       smtfp_fma_shift_mod_eight) >>
     asm_rewrite_tac [] >> REFL_TAC) >>
  simp_tac bool_ss [LET_THM] >>
  rpt (conj_tac >- asm_rewrite_tac []) >>
  qexistsl_tac [`ax`, `bx`, `ay`, `by`, `az`, `bz`] >>
  rpt (conj_tac >- asm_rewrite_tac []) >>
  mp_tac (Q.INST
    [`px` |-> `float_to_real
       (<|Sign := sx; Exponent := ex; Significand := fx|> :
         ('t,'w) float)`,
     `py` |-> `float_to_real
       (<|Sign := sy; Exponent := ey; Significand := fy|> :
         ('t,'w) float)`,
     `pz` |-> `float_to_real
       (<|Sign := sz; Exponent := ez; Significand := fz|> :
         ('t,'w) float)`,
     `nx` |-> `w2n (sigx : 'm word)`,
     `ny` |-> `w2n (sigy : 'm word)`,
     `nz` |-> `w2n (sigz : 'm word)`,
     `product_mag` |-> `w2n ((w2w (smtfp_word_multiply
       (w2w (sigx : 'm word) : 'p word)
       (w2w (sigy : 'm word))) : 'a word) << 3)`,
     `addend_mag` |-> `w2n ((w2w (sigz : 'm word) :
       'a word) << (dimindex (:'t) + 3))`,
     `t` |-> `dimindex (:'t)`,
     `ax` |-> `ax`, `bx` |-> `bx`,
     `ay` |-> `ay`, `by` |-> `by`,
     `az` |-> `az`, `bz` |-> `bz`,
     `sx` |-> `sx : word1`, `sy` |-> `sy : word1`,
     `sz` |-> `sz : word1`]
    (REWRITE_RULE [arithmeticTheory.ADD_ASSOC]
       smtfp_fma_working_real_exact)) >>
  impl_tac >- (asm_rewrite_tac [] >>
    metis_tac []) >>
  disch_then (fn th => rewrite_tac [th])
QED

Theorem smtfp_fma_bias_positive:
  2 <= dimindex (:'w) ==> 0 < words$INT_MAX (:'w)
Proof
  strip_tac >>
  `words$INT_MAX (:'w) = words$INT_MIN (:'w) - 1` by
    simp [wordsTheory.INT_MAX_def] >>
  `2 <= words$INT_MIN (:'w)` by
    (`2 ** 1 <= 2 ** (dimindex (:'w) - 1)` by
       simp [arithmeticTheory.EXP_BASE_LE_MONO] >>
     fs [wordsTheory.INT_MIN_def]) >>
  decide_tac
QED

Theorem smtfp_fma_width_consequences:
  2 <= dimindex (:'w) /\
  B = words$INT_MAX (:'w) /\
  t = dimindex (:'t) /\
  dimindex (:'a) = 2 * t + 7 /\
  2 * B + 2 * t + 1 <= words$INT_MIN (:'c) /\
  B + 3 * t + 4 <= words$INT_MIN (:'c) ==>
  0 < B /\ 0 < t /\
  B + t <= words$INT_MAX (:'c) /\
  2 * (B + t) <= words$INT_MIN (:'c) /\
  4 * B + 2 * t < dimword (:'c) /\
  dimindex (:'a) <= dimword (:'c) /\
  B < words$INT_MIN (:'c) /\
  2 * B <= words$INT_MAX (:'c) /\
  t + 3 < dimword (:'c) /\
  integer_word$INT_MIN (:'c) <= -(&(B + 3 * t + 4)) /\
  &(2 * B + 2) <= integer_word$INT_MAX (:'c) /\
  integer_word$INT_MIN (:'c) <= -(&(2 * B + 2 * t + 1))
Proof
  strip_tac >>
  `0 < B` by
    (asm_rewrite_tac [] >>
     MATCH_MP_TAC smtfp_fma_bias_positive >>
     asm_rewrite_tac []) >>
  `0 < t` by
    asm_simp_tac bool_ss [wordsTheory.DIMINDEX_GT_0] >>
  `words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1 /\
   dimword (:'c) = 2 * words$INT_MIN (:'c)` by
    simp [wordsTheory.INT_MAX_def,
      wordsTheory.dimword_IS_TWICE_INT_MIN] >>
  `B + t <= words$INT_MAX (:'c) /\
   2 * (B + t) <= words$INT_MIN (:'c) /\
   4 * B + 2 * t < dimword (:'c) /\
   dimindex (:'a) <= dimword (:'c) /\
   B < words$INT_MIN (:'c) /\
   2 * B <= words$INT_MAX (:'c) /\
   t + 3 < dimword (:'c)` by
    decide_tac >>
  `integer_word$INT_MIN (:'c) =
     -(&(words$INT_MIN (:'c))) /\
   integer_word$INT_MAX (:'c) =
     &(words$INT_MIN (:'c)) - 1` by
    (rewrite_tac [integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def] >>
     intLib.ARITH_TAC) >>
  `(&(B + 3 * t + 4) : int) <=
     &(words$INT_MIN (:'c)) /\
   (&(2 * B + 2) : int) <
     &(words$INT_MIN (:'c)) /\
   (&(2 * B + 2 * t + 1) : int) <=
     &(words$INT_MIN (:'c))` by
    (rewrite_tac [integerTheory.INT_LE,
       integerTheory.INT_LT] >>
     decide_tac) >>
  asm_rewrite_tac [] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_fma_scale_associate[local]:
  (x : real) * p / q = x * (p / q)
Proof
  simp [realTheory.real_div, realTheory.REAL_MUL_ASSOC]
QED

Theorem smtfp_fma_signed_aligned_scale:
  a_low + b_high + j = a_high + b_low ==>
  let aligned =
    if (high_sign : word1) = low_sign then
      (&high : real) + &low / 2 pow j
    else &high - &low / 2 pow j in
  let magnitude = if negative then -aligned else aligned in
  let sign = high_sign ?? (if negative then 1w else 0w) in
    (if high_sign = 0w then
       &high * 2 pow a_high / 2 pow (b_high + k)
     else -(&high * 2 pow a_high / 2 pow (b_high + k))) +
    (if low_sign = 0w then
       &low * 2 pow a_low / 2 pow (b_low + k)
     else -(&low * 2 pow a_low / 2 pow (b_low + k))) =
    if sign = 0w then
      magnitude * 2 pow a_high / 2 pow (b_high + k)
    else -(magnitude * 2 pow a_high / 2 pow (b_high + k))
Proof
  strip_tac >>
  simp_tac bool_ss [LET_THM] >>
  qabbrev_tac `h : real =
    &high * 2 pow a_high / 2 pow (b_high + k)` >>
  qabbrev_tac `l : real =
    &low * 2 pow a_low / 2 pow (b_low + k)` >>
  qabbrev_tac `factor : real =
    2 pow a_high / 2 pow (b_high + k)` >>
  qabbrev_tac `aligned : real =
    if high_sign = low_sign then &high + &low / 2 pow j
    else &high - &low / 2 pow j` >>
  `((if high_sign = low_sign then h + l else h - l) : real) =
    aligned * factor` by
    (Cases_on `high_sign = low_sign`
     >- (asm_simp_tac bool_ss [Abbr `h`, Abbr `l`,
           Abbr `aligned`, Abbr `factor`] >>
         mp_tac (Q.INST [`subtract` |-> `F`]
           smtfp_fma_aligned_real_scale) >>
         asm_simp_tac bool_ss [smtfp_fma_scale_associate]) >>
     asm_simp_tac bool_ss [Abbr `h`, Abbr `l`,
       Abbr `aligned`, Abbr `factor`] >>
     mp_tac (Q.INST [`subtract` |-> `T`]
       smtfp_fma_aligned_real_scale) >>
     asm_simp_tac bool_ss [smtfp_fma_scale_associate]) >>
  `((if high_sign = 0w then 1 else -1) : real) *
     (if high_sign = low_sign then h + l else h - l) =
   (if high_sign = 0w then h else -h) +
   (if low_sign = 0w then l else -l)` by
    (irule smtfp_fma_signed_addsub) >>
  `((if high_sign = 0w then 1 else -1) : real) * aligned =
   if high_sign ?? (if negative then 1w else 0w) = 0w then
     (if negative then -aligned else aligned)
   else -(if negative then -aligned else aligned)` by
    (irule smtfp_fma_sign_abs) >>
  qpat_x_assum
    `((if high_sign = 0w then 1 else -1) : real) *
       (if high_sign = low_sign then h + l else h - l) = _`
    (fn th => once_rewrite_tac [GSYM th]) >>
  asm_rewrite_tac [realTheory.REAL_MUL_ASSOC] >>
  Cases_on `high_sign ?? (if negative then 1w else 0w) = 0w` >>
  asm_simp_tac bool_ss [realTheory.REAL_NEG_LMUL,
    Abbr `factor`, smtfp_fma_scale_associate]
QED

Theorem smtfp_fma_scale_cancel:
  ((m : real) * 2 pow a / 2 pow b) *
    2 pow (b + k) / 2 pow (a + t + 2) =
  m * 2 pow k / 2 pow (t + 2)
Proof
  `a + t + 2 = a + (t + 2)` by decide_tac >>
  asm_rewrite_tac [realTheory.REAL_POW_ADD] >>
  qabbrev_tac `p = (2 : real) pow a` >>
  qabbrev_tac `q = (2 : real) pow b` >>
  qabbrev_tac `u = (2 : real) pow k` >>
  qabbrev_tac `c = (2 : real) pow t * 2 pow 2` >>
  `p <> 0 /\ q <> 0` by simp [Abbr `p`, Abbr `q`] >>
  `((m * p / q) * (q * u)) = m * p * u` by
    (`(m * p / q) * q = m * p` by
       (irule realTheory.REAL_DIV_RMUL >> asm_rewrite_tac []) >>
     metis_tac [realTheory.REAL_MUL_ASSOC]) >>
  asm_rewrite_tac [] >>
  `m * p * u = p * (m * u)` by
    metis_tac [realTheory.REAL_MUL_ASSOC,
      realTheory.REAL_MUL_COMM] >>
  asm_rewrite_tac [] >>
  qunabbrev_tac `c` >>
  once_rewrite_tac [GSYM realTheory.REAL_MUL_ASSOC] >>
  irule realTheory.REAL_DIV_LMUL_CANCEL >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_two_stage_round:
  2 <= dimindex (:'w) /\ 0 <= r /\
  smtfp_round_to_odd (dimindex (:'t)) magnitude r /\
  smtfp_round_to_odd (dimindex (:'t)) significand
    (&magnitude * 2 pow k / 2 pow (dimindex (:'t) + 2)) ==>
  (smt_float_round mode (sign = (1w : word1))
     (if sign = 0w then r * 2 pow a / 2 pow b
      else -(r * 2 pow a / 2 pow b)) : ('t,'w) float) =
  smt_float_round mode (sign = 1w)
    (if sign = 0w then
       &significand * 2 pow (a + dimindex (:'t) + 2) /
         2 pow (b + k)
     else -(&significand * 2 pow (a + dimindex (:'t) + 2) /
         2 pow (b + k)))
Proof
  strip_tac >>
  mp_tac (Q.INST [`r` |-> `r : real`,
    `a` |-> `a`, `b` |-> `b`]
    smtfp_fma_scale_nonnegative) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then assume_tac >>
  `(r * 2 pow a / 2 pow b) * 2 pow b / 2 pow a = r` by
    (`(2 : real) pow a <> 0 /\ 2 pow b <> 0` by simp [] >>
     RealField.REAL_FIELD_TAC) >>
  (fn g => mp_tac (Q.INST
    [`m` |-> `&magnitude : real`, `a` |-> `a`,
     `b` |-> `b`, `k` |-> `k`,
     `t` |-> `dimindex (:'t)`]
    smtfp_fma_scale_cancel) g) >>
  disch_then assume_tac >>
  irule smtfp_fma_round_alike_chain >>
  asm_rewrite_tac [] >>
  qexistsl_tac [`a`, `b`, `magnitude`] >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_fitted_scale:
  (&n : real) * 2 pow (a + t + 2) /
    2 pow (b + 2 * t + 3 + k) =
  &n * 2 pow (a + 2) / 2 pow (b + k + t + 3)
Proof
  `a + t + 2 = (a + 2) + t /\
   b + 2 * t + 3 + k = (b + k + t + 3) + t` by
    decide_tac >>
  asm_rewrite_tac [realTheory.REAL_POW_ADD] >>
  `(2:real) pow (2 * t) = 2 pow t * 2 pow t` by
    (`2 * t = t + t` by decide_tac >>
     asm_rewrite_tac [realTheory.REAL_POW_ADD]) >>
  asm_rewrite_tac [] >>
  `(2:real) pow t <> 0 /\ 2 pow b <> 0 /\
   2 pow k <> 0 /\ 2 pow 3 <> 0` by simp [] >>
  RealField.REAL_FIELD_TAC
QED

Theorem smtfp_fma_two_stage_fitted:
  2 <= dimindex (:'w) /\ 0 <= r /\
  smtfp_round_to_odd (dimindex (:'t)) magnitude r /\
  smtfp_round_to_odd (dimindex (:'t)) significand
    (&magnitude * 2 pow k / 2 pow (dimindex (:'t) + 2)) ==>
  (smt_float_round mode (sign = (1w : word1))
     (if sign = 0w then
        r * 2 pow a / 2 pow (b + 2 * dimindex (:'t) + 3)
      else -(r * 2 pow a /
        2 pow (b + 2 * dimindex (:'t) + 3))) : ('t,'w) float) =
  smt_float_round mode (sign = 1w)
    (if sign = 0w then
       &significand * 2 pow (a + 2) /
         2 pow (b + k + dimindex (:'t) + 3)
     else -(&significand * 2 pow (a + 2) /
         2 pow (b + k + dimindex (:'t) + 3)))
Proof
  strip_tac >>
  mp_tac (Q.INST [`a` |-> `a`,
    `b` |-> `b + 2 * dimindex (:'t) + 3`,
    `r` |-> `r`, `k` |-> `k`,
    `magnitude` |-> `magnitude`,
    `significand` |-> `significand`,
    `mode` |-> `mode`, `sign` |-> `sign`]
    (SPEC_ALL smtfp_fma_two_stage_round)) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [th]) >>
  simp_tac bool_ss [smtfp_fma_fitted_scale]
QED

Theorem smtfp_fma_fitted_overflow_bound:
  2 ** (t + 4) <= n /\ b + B + 1 <= a ==>
  (2 : real) pow (B + 1) <=
    &n * 2 pow a / 2 pow (b + t + 3)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `B + 1 + b + t + 3 <= t + 4 + a` by decide_tac >>
  `2 ** (B + 1 + b + t + 3) <= 2 ** (t + 4 + a)` by
    asm_simp_tac std_ss [arithmeticTheory.EXP_BASE_LE_MONO] >>
  `2 ** (t + 4 + a) = 2 ** (t + 4) * 2 ** a` by
    rewrite_tac [arithmeticTheory.EXP_ADD] >>
  `2 ** (t + 4) * 2 ** a <= n * 2 ** a` by
    asm_simp_tac std_ss [arithmeticTheory.LE_MULT_RCANCEL] >>
  `2 ** (B + 1 + b + t + 3) <= n * 2 ** a` by
    decide_tac >>
  `(0 : real) < 2 pow (b + t + 3)` by simp [] >>
  asm_simp_tac bool_ss [realTheory.REAL_LE_RDIV_EQ] >>
  `2 pow (B + 1) * 2 pow (b + t + 3) =
   &(2 ** (B + 1 + b + t + 3)) : real` by
    (rewrite_tac [GSYM realTheory.REAL_POW_ADD,
      realTheory.REAL_OF_NUM_POW] >>
     AP_TERM_TAC >> AP_TERM_TAC >> decide_tac) >>
  `&n * (2 : real) pow a = &(n * 2 ** a)` by
    simp [realTheory.REAL_OF_NUM_MUL,
      realTheory.REAL_OF_NUM_POW] >>
  asm_rewrite_tac [realTheory.REAL_OF_NUM_LE]
QED

Theorem smtfp_fma_exponent_sum_exact:
  w2i (ex : 'c word) = &ax - &bx /\
  w2i (ey : 'c word) = &ay - &by /\
  ax <= 2 * B /\ ay <= 2 * B /\
  B <= bx /\ bx <= B + t /\
  B <= by /\ by <= B + t /\
  2 * (B + t) <= words$INT_MIN (:'c) /\
  0 < B /\ 0 < t ==>
  w2i (ex + ey) = &(ax + ay) - &(bx + by)
Proof
  strip_tac >>
  `ex = i2w (&ax - &bx) /\ ey = i2w (&ay - &by)` by
    metis_tac [integer_wordTheory.i2w_w2i] >>
  asm_rewrite_tac [integer_wordTheory.word_i2w_add] >>
  `(&ax - &bx) + (&ay - &by) : int =
   &(ax + ay) - &(bx + by)` by
    (rewrite_tac [GSYM integerTheory.INT_ADD] >>
     intLib.ARITH_TAC) >>
  asm_rewrite_tac [] >>
  irule integer_wordTheory.w2i_i2w >>
  rewrite_tac [integer_wordTheory.INT_MIN_def,
    integer_wordTheory.INT_MAX_def] >>
  `ax + ay < bx + by + words$INT_MIN (:'c) /\
   bx + by <= ax + ay + words$INT_MIN (:'c) /\
   0 < words$INT_MIN (:'c)` by decide_tac >>
  `&(ax + ay) < &(bx + by) + &(words$INT_MIN (:'c)) : int /\
   &(bx + by) <= &(ax + ay) + &(words$INT_MIN (:'c)) : int /\
   0 < &(words$INT_MIN (:'c)) : int` by
    (rewrite_tac [integerTheory.INT_ADD, integerTheory.INT_LT,
      integerTheory.INT_LE] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ntac 3 (pop_assum mp_tac) >>
  qabbrev_tac `l = &(ax + ay) : int` >>
  qabbrev_tac `r = &(bx + by) : int` >>
  qabbrev_tac `m = &(words$INT_MIN (:'c)) : int` >>
  rpt (pop_assum kall_tac) >> intLib.ARITH_TAC
QED

Theorem smtfp_fma_i2w_sub[local]:
  (i2w i : 'a word) - i2w j = i2w (i - j)
Proof
  rewrite_tac [wordsTheory.word_sub_def,
    wordsTheory.WORD_NEG_MUL,
    integer_wordTheory.MULT_MINUS_ONE,
    integer_wordTheory.word_i2w_add,
    integerTheory.int_sub]
QED

Theorem smtfp_fma_exponent_adjust_exact:
  w2i (high_exp : 'c word) = &a - &b /\
  w2n (lz : 'c word) = k /\
  integer_word$INT_MIN (:'c) <= &(a + 2) - &(b + k) /\
  &(a + 2) - &(b + k) <= integer_word$INT_MAX (:'c) ==>
  w2i (high_exp + 2w - lz) = &(a + 2) - &(b + k)
Proof
  strip_tac >>
  `high_exp = i2w (&a - &b) : 'c word` by
    metis_tac [integer_wordTheory.i2w_w2i] >>
  `lz = i2w (&k) : 'c word` by
    metis_tac [integer_wordTheory.i2w_pos,
      wordsTheory.n2w_w2n] >>
  `2w = i2w (2 : int) : 'c word` by
    simp [integer_wordTheory.i2w_pos] >>
  asm_rewrite_tac [integer_wordTheory.word_i2w_add,
    smtfp_fma_i2w_sub] >>
  `(&a - &b) + 2 - &k : int =
   &(a + 2) - &(b + k)` by
    (rewrite_tac [GSYM integerTheory.INT_ADD] >>
     intLib.ARITH_TAC) >>
  asm_rewrite_tac [] >>
  irule integer_wordTheory.w2i_i2w >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_exponent_adjust_int:
  w2i (high_exp : 'c word) = E /\
  w2n (lz : 'c word) = k /\
  integer_word$INT_MIN (:'c) <= E + 2 - &k /\
  E + 2 - &k <= integer_word$INT_MAX (:'c) ==>
  w2i (high_exp + 2w - lz) = E + 2 - &k
Proof
  strip_tac >>
  `high_exp = i2w E : 'c word` by
    metis_tac [integer_wordTheory.i2w_w2i] >>
  `lz = i2w (&k) : 'c word` by
    metis_tac [integer_wordTheory.i2w_pos,
      wordsTheory.n2w_w2n] >>
  `2w = i2w (2 : int) : 'c word` by
    simp [integer_wordTheory.i2w_pos] >>
  asm_rewrite_tac [integer_wordTheory.word_i2w_add,
    smtfp_fma_i2w_sub] >>
  irule integer_wordTheory.w2i_i2w >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_adjusted_nat_int:
  w2i (high_exp : 'c word) = &a - &b /\
  k = w2n (lz : 'c word) ==>
  w2i high_exp + 2 - &k = &(a + 2) - &(b + k)
Proof
  strip_tac >>
  asm_rewrite_tac [integerTheory.INT_ADD] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_fma_exponent_gap_exact:
  w2i (low_exp : 'c word) <= w2i (high_exp : 'c word) /\
  w2i high_exp - w2i low_exp < &dimword (:'c) ==>
  &(w2n (high_exp - low_exp)) =
    w2i high_exp - w2i low_exp
Proof
  strip_tac >>
  qabbrev_tac `j = Num (w2i high_exp - w2i low_exp)` >>
  `0 <= w2i high_exp - w2i low_exp` by
    intLib.ARITH_TAC >>
  `w2i high_exp - w2i low_exp = &j` by
    simp [Abbr `j`, integerTheory.INT_OF_NUM] >>
  `j < dimword (:'c)` by
    (fs [integerTheory.INT_LT] >>
     intLib.ARITH_TAC) >>
  `high_exp - low_exp = i2w (&j) : 'c word` by
    (`high_exp = i2w (w2i high_exp) /\
      low_exp = i2w (w2i low_exp)` by
       simp [integer_wordTheory.i2w_w2i] >>
     qpat_x_assum `high_exp = _`
       (fn th => once_rewrite_tac [th]) >>
     qpat_x_assum `low_exp = _`
       (fn th => once_rewrite_tac [th]) >>
     rewrite_tac [smtfp_fma_i2w_sub] >>
     AP_TERM_TAC >>
     qpat_x_assum `w2i high_exp - w2i low_exp = &j`
       ACCEPT_TAC) >>
  asm_rewrite_tac [integer_wordTheory.i2w_pos,
    wordsTheory.w2n_n2w] >>
  AP_TERM_TAC >>
  MATCH_MP_TAC arithmeticTheory.LESS_MOD >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_gap_natural:
  (e_high : int) = &a_high - &b_high /\
  (e_low : int) = &a_low - &b_low /\
  &j = e_high - e_low ==>
  a_low + b_high + j = a_high + b_low
Proof
  strip_tac >>
  `&(a_low + b_high + j) : int = &(a_high + b_low)` by
    (fs [integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  fs []
QED

Theorem smtfp_fma_exponent_gap_bound:
  0 < B /\
  -(&(2 * B + 2 * t)) <= (ep : int) /\ ep <= &(2 * B) /\
  -(&(B + t)) <= (ez : int) /\ ez <= &B ==>
  ep - ez < &(4 * B + 2 * t) /\
  ez - ep < &(4 * B + 2 * t)
Proof
  strip_tac >>
  fs [integerTheory.INT_ADD,
    integerTheory.INT_MUL] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_fma_ordered_exponent_bounds:
  0 < B /\
  -(&(2 * B + 2 * t)) <= w2i (ep : 'c word) /\
  w2i (ep : 'c word) <= &(2 * B) /\
  -(&(B + t)) <= w2i (ez : 'c word) /\
  w2i (ez : 'c word) <= &B /\
  4 * B + 2 * t < dimword (:'c) /\
  (high : 'c word) =
    (if (ez : 'c word) <= (ep : 'c word) then ep else ez) /\
  (low : 'c word) =
    (if (ez : 'c word) <= (ep : 'c word) then ez else ep) ==>
  -(&(B + t)) <= w2i (high : 'c word) /\
  w2i (high : 'c word) <= &(2 * B) /\
  w2i (low : 'c word) <= w2i (high : 'c word) /\
  w2i (high : 'c word) - w2i (low : 'c word) < &dimword (:'c)
Proof
  strip_tac >>
  `w2i (ep : 'c word) - w2i (ez : 'c word) <
     &(4 * B + 2 * t) /\
   w2i (ez : 'c word) - w2i (ep : 'c word) <
     &(4 * B + 2 * t)` by
    (irule smtfp_fma_exponent_gap_bound >>
     asm_rewrite_tac []) >>
  `&B <= &(2 * B) : int` by
    (rewrite_tac [integerTheory.INT_LE] >> decide_tac) >>
  `&(4 * B + 2 * t) < &(dimword (:'c)) : int` by
    (rewrite_tac [integerTheory.INT_LT] >> decide_tac) >>
  Cases_on `(ez : 'c word) <= (ep : 'c word)` >>
  fs [integer_wordTheory.WORD_LEi]
  >- (`-(&(B + t)) <= w2i (ep : 'c word)` by
        (MATCH_MP_TAC (Q.SPECL [`-(&(B + t))`,
          `w2i (ez : 'c word)`,
          `w2i (ep : 'c word)`] integerTheory.INT_LE_TRANS) >>
         asm_rewrite_tac []) >>
      asm_rewrite_tac [] >>
      MATCH_MP_TAC (Q.SPECL
        [`w2i (ep : 'c word) - w2i (ez : 'c word)`,
        `&(4 * B + 2 * t)`, `&(dimword (:'c))`]
        integerTheory.INT_LT_TRANS) >>
      asm_rewrite_tac [integerTheory.INT_LT]) >>
  `w2i (ep : 'c word) < w2i (ez : 'c word)` by
    fs [integerTheory.INT_NOT_LE] >>
  `w2i (ep : 'c word) <= w2i (ez : 'c word)` by
    metis_tac [integerTheory.INT_LT_IMP_LE] >>
  `w2i (ez : 'c word) <= &(2 * B)` by
    (MATCH_MP_TAC (Q.SPECL
      [`w2i (ez : 'c word)`, `&B`, `&(2 * B)`]
      integerTheory.INT_LE_TRANS) >>
     asm_rewrite_tac [integerTheory.INT_LE] >>
     decide_tac) >>
  asm_rewrite_tac [] >>
  MATCH_MP_TAC (Q.SPECL
    [`w2i (ez : 'c word) - w2i (ep : 'c word)`,
    `&(4 * B + 2 * t)`, `&(dimword (:'c))`]
    integerTheory.INT_LT_TRANS) >>
  asm_rewrite_tac [integerTheory.INT_LT]
QED

Theorem smtfp_fma_ordered_gap_scale:
  w2i (ep : 'c word) = &ap - &bp /\
  w2i (ez : 'c word) = &az - &bz /\
  (high_exp : 'c word) =
    (if (ez : 'c word) <= (ep : 'c word) then ep else ez) /\
  (low_exp : 'c word) =
    (if (ez : 'c word) <= (ep : 'c word) then ez else ep) /\
  w2i (low_exp : 'c word) <= w2i (high_exp : 'c word) /\
  w2i (high_exp : 'c word) - w2i (low_exp : 'c word) <
    &dimword (:'c) ==>
  let j = w2n (high_exp - low_exp) in
    if (ez : 'c word) <= (ep : 'c word) then
      az + bp + j = ap + bz
    else ap + bz + j = az + bp
Proof
  strip_tac >>
  `&(w2n ((high_exp : 'c word) - (low_exp : 'c word))) =
     w2i high_exp - w2i low_exp` by
    (irule smtfp_fma_exponent_gap_exact >>
     asm_rewrite_tac []) >>
  Cases_on `(ez : 'c word) <= (ep : 'c word)`
  >- (fs [LET_THM] >>
      qpat_x_assum `high_exp = ep` SUBST_ALL_TAC >>
      qpat_x_assum `low_exp = ez` SUBST_ALL_TAC >>
      `&w2n ((ep : 'c word) - ez) = w2i ep - w2i ez` by
        fs [wordsTheory.word_sub_def] >>
      `&(az + bp + w2n ((ep : 'c word) - ez)) : int =
         &(ap + bz)` by
        (rewrite_tac [integerTheory.INT_ADD] >>
         intLib.ARITH_TAC) >>
      fs []) >>
  fs [LET_THM] >>
  qpat_x_assum `high_exp = ez` SUBST_ALL_TAC >>
  qpat_x_assum `low_exp = ep` SUBST_ALL_TAC >>
  `&w2n ((ez : 'c word) - ep) = w2i ez - w2i ep` by
    fs [wordsTheory.word_sub_def] >>
  `&(ap + bz + w2n ((ez : 'c word) - ep)) : int =
     &(az + bp)` by
    (rewrite_tac [integerTheory.INT_ADD] >>
     intLib.ARITH_TAC) >>
  fs []
QED

Theorem smtfp_fma_ordered_real:
  (exact : real) =
    (if (product_sign : word1) = 0w then
       &(w2n (product_mag : 'a word)) * 2 pow ap /
         2 pow (bp + k)
     else -(&(w2n product_mag) * 2 pow ap /
       2 pow (bp + k))) +
    (if (addend_sign : word1) = 0w then
       &(w2n (addend_mag : 'a word)) * 2 pow az /
         2 pow (bz + k)
     else -(&(w2n addend_mag) * 2 pow az /
       2 pow (bz + k))) /\
  (high_word : 'a word) =
    (if choose_product then product_mag else addend_mag) /\
  (low_word : 'a word) =
    (if choose_product then addend_mag else product_mag) /\
  (high_sign : word1) =
    (if choose_product then product_sign else addend_sign) /\
  (low_sign : word1) =
    (if choose_product then addend_sign else product_sign) /\
  a_high = (if choose_product then ap else az) /\
  b_high = (if choose_product then bp else bz) /\
  a_low = (if choose_product then az else ap) /\
  b_low = (if choose_product then bz else bp) ==>
  exact =
    (if high_sign = 0w then
       &(w2n high_word) * 2 pow a_high /
         2 pow (b_high + k)
     else -(&(w2n high_word) * 2 pow a_high /
       2 pow (b_high + k))) +
    (if low_sign = 0w then
       &(w2n low_word) * 2 pow a_low /
         2 pow (b_low + k)
     else -(&(w2n low_word) * 2 pow a_low /
       2 pow (b_low + k)))
Proof
  strip_tac >>
  Cases_on `choose_product` >>
  fs [realTheory.REAL_ADD_COMM]
QED

Theorem smtfp_fma_unpacked_exponent_bounds:
  ax <= 2 * B /\ ay <= 2 * B /\ az <= 2 * B /\
  B <= bx /\ bx <= B + t /\
  B <= by /\ by <= B + t /\
  B <= bz /\ bz <= B + t ==>
  -(&(2 * B + 2 * t)) <=
    (&(ax + ay) - &(bx + by) : int) /\
  (&(ax + ay) - &(bx + by) : int) <= &(2 * B) /\
  -(&(B + t)) <= (&az - &bz : int) /\
  (&az - &bz : int) <= &B
Proof
  strip_tac >>
  `ax + ay <= 4 * B /\ 2 * B <= bx + by /\
   bx + by <= 2 * B + 2 * t /\
   B <= bz /\ bz <= B + t /\ az <= 2 * B` by
    decide_tac >>
  `(&(ax + ay) : int) <= &(4 * B) /\
   (&(2 * B) : int) <= &(bx + by) /\
   (&(bx + by) : int) <= &(2 * B + 2 * t) /\
   (&B : int) <= &bz /\ (&bz : int) <= &(B + t) /\
   (&az : int) <= &(2 * B)` by
    (rewrite_tac [integerTheory.INT_LE] >>
     decide_tac) >>
  fs [integerTheory.INT_ADD,
    integerTheory.INT_MUL] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_fma_three_exponent_order:
  0 < B /\ 0 < t /\
  w2i (expx : 'c word) = &ax - &bx /\
  w2i (expy : 'c word) = &ay - &by /\
  w2i (expz : 'c word) = &az - &bz /\
  ax <= 2 * B /\ ay <= 2 * B /\ az <= 2 * B /\
  B <= bx /\ bx <= B + t /\
  B <= by /\ by <= B + t /\
  B <= bz /\ bz <= B + t /\
  2 * (B + t) <= words$INT_MIN (:'c) /\
  4 * B + 2 * t < dimword (:'c) /\
  (ep : 'c word) = expx + expy /\
  (high_exp : 'c word) =
    (if (expz : 'c word) <= ep then ep else expz) /\
  (low_exp : 'c word) =
    (if (expz : 'c word) <= ep then expz else ep) ==>
  w2i ep = &(ax + ay) - &(bx + by) /\
  -(&(B + t)) <= w2i high_exp /\
  w2i high_exp <= &(2 * B) /\
  w2i low_exp <= w2i high_exp /\
  w2i high_exp - w2i low_exp < &dimword (:'c) /\
  (if (expz : 'c word) <= ep then
     az + (bx + by) + w2n (high_exp - low_exp) =
       (ax + ay) + bz
   else (ax + ay) + bz + w2n (high_exp - low_exp) =
       az + (bx + by))
Proof
  strip_tac >>
  `w2i (ep : 'c word) = &(ax + ay) - &(bx + by)` by
    (qpat_x_assum `ep = expx + expy` (fn th =>
       once_rewrite_tac [th]) >>
     MATCH_MP_TAC (Q.INST
      [`B` |-> `B`, `t` |-> `t`,
       `ex` |-> `expx : 'c word`,
       `ey` |-> `expy : 'c word`]
      smtfp_fma_exponent_sum_exact) >>
     asm_rewrite_tac []) >>
  `-(&(2 * B + 2 * t)) <= w2i (ep : 'c word) /\
   w2i (ep : 'c word) <= &(2 * B) /\
   -(&(B + t)) <= w2i (expz : 'c word) /\
   w2i (expz : 'c word) <= &B` by
    (mp_tac (Q.INST [`B` |-> `B`, `t` |-> `t`]
      smtfp_fma_unpacked_exponent_bounds) >>
     asm_rewrite_tac []) >>
  `-(&(B + t)) <= w2i (high_exp : 'c word) /\
   w2i high_exp <= &(2 * B) /\
   w2i (low_exp : 'c word) <= w2i high_exp /\
   w2i high_exp - w2i low_exp < &dimword (:'c)` by
    (mp_tac (Q.INST [`B` |-> `B`, `t` |-> `t`,
      `ep` |-> `ep : 'c word`,
      `ez` |-> `expz : 'c word`,
      `high` |-> `high_exp : 'c word`,
      `low` |-> `low_exp : 'c word`]
      smtfp_fma_ordered_exponent_bounds) >>
     asm_rewrite_tac []) >>
  `if (expz : 'c word) <= ep then
     az + (bx + by) + w2n (high_exp - low_exp) =
       (ax + ay) + bz
   else (ax + ay) + bz + w2n (high_exp - low_exp) =
       az + (bx + by)` by
    (MATCH_MP_TAC (BETA_RULE (REWRITE_RULE [LET_THM]
       smtfp_fma_ordered_gap_scale)) >>
     asm_rewrite_tac []) >>
  asm_rewrite_tac []
QED


Theorem smtfp_fma_general_exponent_capacity:
  -(&(B + t)) <= (E : int) /\ E <= &(2 * B) /\
  k <= 2 * t + 6 /\
  integer_word$INT_MIN (:'c) <= -(&(B + 3 * t + 4)) /\
  &(2 * B + 2) <= integer_word$INT_MAX (:'c) ==>
  integer_word$INT_MIN (:'c) <= E + 2 - &k /\
  E + 2 - &k <= integer_word$INT_MAX (:'c) /\
  integer_word$INT_MIN (:'c) <= E + 2 - &k + &B
Proof
  strip_tac >>
  `(&k : int) <= &(2 * t + 6)` by
    asm_rewrite_tac [integerTheory.INT_LE] >>
  fs [integerTheory.INT_ADD,
    integerTheory.INT_MUL] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_fma_ordered_round_capacity:
  B = words$INT_MAX (:'w) /\
  t = dimindex (:'t) /\
  -(&(B + t)) <= w2i (high_exp : 'c word) /\
  w2i (high_exp : 'c word) <= &(2 * B) /\
  k = w2n (lz : 'c word) /\
  k <= 2 * t + 6 /\
  integer_word$INT_MIN (:'c) <= -(&(B + 3 * t + 4)) /\
  &(2 * B + 2) <= integer_word$INT_MAX (:'c) /\
  2 * B <= words$INT_MAX (:'c) /\
  t + 3 < dimword (:'c) /\
  (exp_in : 'c word) =
    (high_exp : 'c word) + 2w - (lz : 'c word) ==>
  w2i (exp_in : 'c word) =
    w2i (high_exp : 'c word) + 2 - &k /\
  smtfp_word_round_capacity (:'t # 'w) (exp_in : 'c word) 0
Proof
  strip_tac >>
  `integer_word$INT_MIN (:'c) <=
     w2i (high_exp : 'c word) + 2 - &k /\
   w2i (high_exp : 'c word) + 2 - &k <=
     integer_word$INT_MAX (:'c) /\
   integer_word$INT_MIN (:'c) <=
     w2i (high_exp : 'c word) + 2 - &k + &B` by
    (MATCH_MP_TAC (Q.INST [`E` |-> `w2i (high_exp : 'c word)`,
       `t` |-> `t`] smtfp_fma_general_exponent_capacity) >>
     asm_rewrite_tac []) >>
  `w2i ((high_exp : 'c word) + 2w - (lz : 'c word)) =
     w2i (high_exp : 'c word) + 2 - &k` by
    (MATCH_MP_TAC (Q.INST
       [`E` |-> `w2i (high_exp : 'c word)`]
       smtfp_fma_exponent_adjust_int) >>
     asm_rewrite_tac []) >>
  asm_rewrite_tac
    [smtfloatWordRoundTheory.smtfp_word_round_capacity_def] >>
  metis_tac [integerTheory.INT_SUB_RZERO]
QED

Theorem smtfp_fma_ordered_round_nat_capacity:
  B = words$INT_MAX (:'w) /\ t = dimindex (:'t) /\
  w2i (high_exp : 'c word) = &a - &b /\
  -(&(B + t)) <= w2i (high_exp : 'c word) /\
  w2i (high_exp : 'c word) <= &(2 * B) /\
  k = w2n (lz : 'c word) /\ k <= 2 * t + 6 /\
  integer_word$INT_MIN (:'c) <= -(&(B + 3 * t + 4)) /\
  &(2 * B + 2) <= integer_word$INT_MAX (:'c) /\
  2 * B <= words$INT_MAX (:'c) /\
  t + 3 < dimword (:'c) /\
  (exp_in : 'c word) = high_exp + 2w - lz ==>
  integer_word$INT_MIN (:'c) <=
    &(a + 2) - &(b + k) /\
  &(a + 2) - &(b + k) <=
    integer_word$INT_MAX (:'c) /\
  smtfp_word_round_capacity (:'t # 'w) exp_in 0
Proof
  strip_tac >>
  `integer_word$INT_MIN (:'c) <=
     w2i (high_exp : 'c word) + 2 - &k /\
   w2i (high_exp : 'c word) + 2 - &k <=
     integer_word$INT_MAX (:'c) /\
   integer_word$INT_MIN (:'c) <=
     w2i (high_exp : 'c word) + 2 - &k + &B` by
    (MATCH_MP_TAC (Q.INST
       [`E` |-> `w2i (high_exp : 'c word)`,
        `t` |-> `t`] smtfp_fma_general_exponent_capacity) >>
     asm_rewrite_tac []) >>
  `w2i (high_exp : 'c word) + 2 - &k =
     &(a + 2) - &(b + k)` by
    (MATCH_MP_TAC (Q.INST [`a` |-> `a`, `b` |-> `b`,
      `k` |-> `k`, `high_exp` |-> `high_exp : 'c word`,
      `lz` |-> `lz : 'c word`]
      smtfp_fma_adjusted_nat_int) >>
     asm_rewrite_tac []) >>
  `w2i (exp_in : 'c word) =
     w2i (high_exp : 'c word) + 2 - &k /\
   smtfp_word_round_capacity (:'t # 'w) exp_in 0` by
    (MATCH_MP_TAC (Q.INST [`B` |-> `B`, `t` |-> `t`]
      smtfp_fma_ordered_round_capacity) >>
     asm_rewrite_tac []) >>
  metis_tac []
QED

Theorem smtfp_fma_single_exponent_capacity:
  -(&(2 * B + 2 * t)) <= (E : int) /\ E <= &(2 * B) /\
  k <= 3 /\
  integer_word$INT_MIN (:'c) <= -(&(2 * B + 2 * t + 1)) /\
  &(2 * B + 2) <= integer_word$INT_MAX (:'c) ==>
  integer_word$INT_MIN (:'c) <= E + 2 - &k /\
  E + 2 - &k <= integer_word$INT_MAX (:'c) /\
  integer_word$INT_MIN (:'c) <= E + 2 - &k + &B
Proof
  strip_tac >>
  `(&k : int) <= 3` by
    asm_rewrite_tac [integerTheory.INT_LE] >>
  fs [integerTheory.INT_ADD,
    integerTheory.INT_MUL] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_fma_single_round_capacity:
  B = words$INT_MAX (:'w) /\
  t = dimindex (:'t) /\
  -(&(2 * B + 2 * t)) <= w2i (high_exp : 'c word) /\
  w2i (high_exp : 'c word) <= &(2 * B) /\
  k = w2n (lz : 'c word) /\
  k <= 3 /\
  integer_word$INT_MIN (:'c) <=
    -(&(2 * B + 2 * t + 1)) /\
  &(2 * B + 2) <= integer_word$INT_MAX (:'c) /\
  2 * B <= words$INT_MAX (:'c) /\
  t + 3 < dimword (:'c) /\
  (exp_in : 'c word) =
    (high_exp : 'c word) + 2w - (lz : 'c word) ==>
  w2i (exp_in : 'c word) =
    w2i (high_exp : 'c word) + 2 - &k /\
  smtfp_word_round_capacity (:'t # 'w) (exp_in : 'c word) 0
Proof
  strip_tac >>
  `integer_word$INT_MIN (:'c) <=
     w2i (high_exp : 'c word) + 2 - &k /\
   w2i (high_exp : 'c word) + 2 - &k <=
     integer_word$INT_MAX (:'c) /\
   integer_word$INT_MIN (:'c) <=
     w2i (high_exp : 'c word) + 2 - &k + &B` by
    (MATCH_MP_TAC (Q.INST
       [`E` |-> `w2i (high_exp : 'c word)`,
        `t` |-> `t`] smtfp_fma_single_exponent_capacity) >>
     asm_rewrite_tac []) >>
  `w2i ((high_exp : 'c word) + 2w - (lz : 'c word)) =
     w2i (high_exp : 'c word) + 2 - &k` by
    (MATCH_MP_TAC (Q.INST
       [`E` |-> `w2i (high_exp : 'c word)`]
       smtfp_fma_exponent_adjust_int) >>
     asm_rewrite_tac []) >>
  asm_rewrite_tac
    [smtfloatWordRoundTheory.smtfp_word_round_capacity_def] >>
  metis_tac [integerTheory.INT_SUB_RZERO]
QED

Theorem smtfp_fma_round_to_odd_high:
  smtfp_round_to_odd t n r /\
  (2 : real) pow (t + 4) <= r ==>
  2 ** (t + 4) <= n
Proof
  strip_tac >>
  Cases_on `r = &n`
  >- (`(2 : real) pow (t + 4) = &(2 ** (t + 4))` by
        simp [realTheory.REAL_OF_NUM_POW] >>
      `(&(2 ** (t + 4)) : real) <= &n` by
        metis_tac [] >>
      fs [realTheory.REAL_OF_NUM_LE]) >>
  `r < &n + 1` by
    fs [smtfloatRoundTheory.smtfp_round_to_odd_def] >>
  `(2 : real) pow (t + 4) = &(2 ** (t + 4))` by
    simp [realTheory.REAL_OF_NUM_POW] >>
  `(&(2 ** (t + 4)) : real) <= r` by
    metis_tac [] >>
  `(&(2 ** (t + 4)) : real) < &(n + 1)` by
    metis_tac [realTheory.REAL_LET_TRANS,
      realTheory.REAL_OF_NUM_ADD] >>
  fs [realTheory.REAL_OF_NUM_LT] >>
  decide_tac
QED

Theorem smtfp_fma_fit_scale:
  a = 2 * t + 7 /\ s = t + 5 ==>
  (&n : real) * 2 pow s / 2 pow a = &n / 2 pow (t + 2)
Proof
  strip_tac >>
  `a = s + (t + 2)` by decide_tac >>
  asm_rewrite_tac [realTheory.REAL_POW_ADD] >>
  `(2:real) pow s <> 0 /\ 2 pow (t + 2) <> 0` by simp [] >>
  RealField.REAL_FIELD_TAC
QED

Theorem smtfp_word_abs_exact:
  Num (ABS (w2i (value : 'a word))) < dimword (:'a) ==>
  w2n (if value < 0w then -value else value) =
    Num (ABS (w2i value))
Proof
  simp [GSYM wordsTheory.word_abs_def,
    integer_wordTheory.word_abs_w2i,
    wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]
QED

Theorem smtfp_word_abs_value:
  w2n (if (value : 'a word) < 0w then -value else value) =
    Num (ABS (w2i value))
Proof
  irule smtfp_word_abs_exact >>
  `integer_word$INT_MIN (:'a) <= w2i value /\
   w2i value <= integer_word$INT_MAX (:'a)` by
    metis_tac [integer_wordTheory.w2i_ge,
      integer_wordTheory.w2i_le] >>
  `0 < words$INT_MIN (:'a) /\
   words$INT_MIN (:'a) < dimword (:'a)` by
    simp [wordsTheory.INT_MIN_def, wordsTheory.dimword_def,
      arithmeticTheory.EXP_BASE_LT_MONO] >>
  fs [integer_wordTheory.INT_MIN_def,
    integer_wordTheory.INT_MAX_def] >>
  Cases_on `w2i value < 0` >>
  fs [integerTheory.INT_ABS, integerTheory.NUM_OF_INT] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_word_signed_real_abs:
  real_of_int (w2i (value : 'a word)) =
    if value < 0w then
      -&(w2n (if value < 0w then -value else value))
    else &(w2n (if value < 0w then -value else value))
Proof
  `w2n (if value < 0w then -value else value) =
   Num (ABS (w2i value))` by
    MATCH_ACCEPT_TAC smtfp_word_abs_value >>
  Cases_on `value < 0w` >>
  fs [integer_wordTheory.WORD_LTi,
    integer_wordTheory.word_0_w2i,
    integerTheory.INT_ABS,
    integerTheory.NUM_OF_INT,
    real_of_int_neg, real_of_int_num] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_word_fma_no_sticky_magnitude:
  smtfp_word_align_sticky (data : 'a word) (amount : 'c word) =
    (quotient, F) /\
  ~word_lsb (high : 'a word) /\
  w2n high + w2n quotient + 1 < INT_MIN (:'a) ==>
  let sum = smtfp_word_odd_addsub subtract high quotient F in
  let magnitude = if sum < 0w then -sum else sum in
  let exact = if subtract then
      &(w2n high) - &(w2n data) / &(2 ** w2n amount)
    else &(w2n high) + &(w2n data) / &(2 ** w2n amount) in
    exact = if sum < 0w then -&(w2n magnitude)
            else &(w2n magnitude)
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`data` |-> `data : 'a word`,
     `amount` |-> `amount : 'c word`,
     `high` |-> `high : 'a word`,
     `quotient` |-> `quotient : 'a word`,
     `subtract` |-> `subtract`]
    smtfp_word_odd_addsub_no_sticky_exact) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then assume_tac >>
  mp_tac (Q.INST
    [`value` |-> `smtfp_word_odd_addsub subtract high quotient F`]
    smtfp_word_signed_real_abs) >>
  simp_tac bool_ss [LET_THM] >>
  metis_tac []
QED

Theorem smtfp_word_nonnegative_w2n:
  0 <= w2i (value : 'a word) ==>
  w2n value = Num (w2i value)
Proof
  strip_tac >>
  `~word_msb value` by
    (fs [wordsTheory.word_msb_neg,
      GSYM integer_wordTheory.w2i_lt_0] >>
     intLib.ARITH_TAC) >>
  asm_simp_tac std_ss [integer_wordTheory.w2i_def] >>
  simp []
QED

Theorem smtfp_word_nonnegative_w2i:
  0 <= w2i (value : 'a word) ==>
  w2i value = &(w2n value)
Proof
  strip_tac >>
  `~word_msb value` by
    (fs [wordsTheory.word_msb_neg,
      GSYM integer_wordTheory.w2i_lt_0] >>
     intLib.ARITH_TAC) >>
  asm_simp_tac std_ss [integer_wordTheory.w2i_def]
QED

Theorem smtfp_word_fma_sticky_lower:
  0 < t /\ dimindex (:'a) = 2 * t + 7 /\
  2 ** (2 * t + 3) <= w2n (high : 'a word) /\
  w2n high < 2 ** (2 * t + 5) /\
  w2n (data : 'a word) < 2 ** (2 * t + 5) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, T) ==>
  let odd_sum =
    smtfp_word_odd_addsub subtract high quotient T in
    2 ** (t + 2) <= w2n odd_sum /\
    ~(odd_sum < 0w)
Proof
  strip_tac >>
  qabbrev_tac `odd_sum =
    smtfp_word_odd_addsub subtract high quotient T` >>
  `w2n quotient = w2n data DIV 2 ** w2n amount /\
   w2n data MOD 2 ** w2n amount <> 0` by
    metis_tac [smtfp_word_align_sticky_exact] >>
  `4 <= w2n amount` by
    metis_tac [smtfp_fma_sticky_gap] >>
  `w2n high + w2n quotient + 1 < INT_MIN (:'a)` by
    metis_tac [smtfp_fma_aligned_sum_capacity] >>
  qabbrev_tac `delta = if ~word_lsb quotient then 1 else 0` >>
  `delta <= 1` by
    (Cases_on `word_lsb quotient` >> simp [Abbr `delta`]) >>
  (fn g => mp_tac (Q.INST
      [`high` |-> `high : 'a word`,
       `low` |-> `quotient : 'a word`,
       `sticky` |-> `T`, `subtract` |-> `subtract`]
      smtfp_word_odd_addsub_signed) g) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then assume_tac >>
  `&(2 ** (t + 2)) <= w2i odd_sum` by
    (fs [LET_THM, Abbr `odd_sum`, Abbr `delta`] >>
     irule smtfp_fma_sticky_signed_lower >>
     conj_tac >- asm_rewrite_tac [] >>
     qexistsl_tac
       [`if ~word_lsb quotient then 1 else 0`,
        `w2n high`, `w2n amount`, `w2n data`,
        `w2n quotient`, `subtract`] >>
     asm_rewrite_tac [] >>
     Cases_on `word_lsb quotient` >> simp []) >>
  `0 <= w2i odd_sum` by
    (`0 < 2 ** (t + 2)` by simp [] >>
     fs [integerTheory.INT_LE] >> intLib.ARITH_TAC) >>
  `w2i odd_sum = &(w2n odd_sum)` by
    metis_tac [smtfp_word_nonnegative_w2i] >>
  simp_tac bool_ss [LET_THM] >>
  conj_tac
  >- (fs [integerTheory.INT_LE] >> decide_tac) >>
  asm_simp_tac std_ss [integer_wordTheory.WORD_LTi,
    integer_wordTheory.word_0_w2i] >>
  simp [integerTheory.INT_LT]
QED

Theorem smtfp_word_fma_sticky_round_to_odd:
  0 < t /\ dimindex (:'a) = 2 * t + 7 /\
  2 ** (2 * t + 3) <= w2n (high : 'a word) /\
  w2n high < 2 ** (2 * t + 5) /\
  w2n (data : 'a word) < 2 ** (2 * t + 5) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, T) ==>
  smtfp_round_to_odd t
    (w2n (smtfp_word_odd_addsub subtract high quotient T))
    (if subtract then
       &(w2n high) - &(w2n data) / &(2 ** w2n amount)
     else &(w2n high) + &(w2n data) / &(2 ** w2n amount))
Proof
  strip_tac >>
  `w2n high + w2n quotient + 1 < INT_MIN (:'a)` by
    metis_tac [smtfp_fma_aligned_sum_capacity] >>
  `2 ** (t + 2) <=
     w2n (smtfp_word_odd_addsub subtract high quotient T) /\
   ~(smtfp_word_odd_addsub subtract high quotient T < 0w)` by
    (mp_tac (Q.INST [`sticky` |-> `T`]
       smtfp_word_fma_sticky_lower) >>
     asm_simp_tac bool_ss [LET_THM]) >>
  `0 <= w2i
     (smtfp_word_odd_addsub subtract high quotient T)` by
    (fs [integer_wordTheory.WORD_LTi,
      integer_wordTheory.word_0_w2i] >> intLib.ARITH_TAC) >>
  `w2i (smtfp_word_odd_addsub subtract high quotient T) =
   &(w2n (smtfp_word_odd_addsub subtract high quotient T))` by
    metis_tac [smtfp_word_nonnegative_w2i] >>
  mp_tac (Q.INST [`sticky` |-> `T`]
    smtfp_word_odd_addsub_sticky_exact) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM] >>
  strip_tac >>
  `(&(w2n (smtfp_word_odd_addsub
    subtract high quotient T)) : int) % 2 = 1` by
    metis_tac [] >>
  `ODD (w2n (smtfp_word_odd_addsub
    subtract high quotient T))` by
    (fs [integerTheory.INT_MOD,
      arithmeticTheory.ODD_EVEN,
      arithmeticTheory.EVEN_MOD2]) >>
  asm_simp_tac bool_ss [smtfloatRoundTheory.smtfp_round_to_odd_def,
    real_of_int_num] >>
  metis_tac [real_of_int_num]
QED

Theorem smtfp_word_fma_sticky_positive:
  0 < t /\ dimindex (:'a) = 2 * t + 7 /\
  2 ** (2 * t + 3) <= w2n (high : 'a word) /\
  w2n high < 2 ** (2 * t + 5) /\
  w2n (data : 'a word) < 2 ** (2 * t + 5) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, T) ==>
  0 < (if subtract then
       &(w2n high) - &(w2n data) / &(2 ** w2n amount)
     else &(w2n high) + &(w2n data) / &(2 ** w2n amount) : real)
Proof
  strip_tac >>
  qabbrev_tac `n = w2n
    (smtfp_word_odd_addsub subtract high quotient T)` >>
  `2 ** (t + 2) <= n` by
    (mp_tac (Q.INST [`sticky` |-> `T`]
       smtfp_word_fma_sticky_lower) >>
     asm_simp_tac bool_ss [LET_THM, Abbr `n`]) >>
  `2 <= n` by
    (`2 <= 2 ** (t + 2)` by
       simp [arithmeticTheory.EXP_BASE_LE_MONO] >>
     decide_tac) >>
  `smtfp_round_to_odd t n
    (if subtract then
       &(w2n high) - &(w2n data) / &(2 ** w2n amount)
     else &(w2n high) + &(w2n data) / &(2 ** w2n amount))` by
    (fs [Abbr `n`] >>
     irule smtfp_word_fma_sticky_round_to_odd >>
     asm_rewrite_tac []) >>
  fs [smtfloatRoundTheory.smtfp_round_to_odd_def] >>
  `2 <= (&n : real)` by simp [] >>
  REAL_ASM_ARITH_TAC
QED

(* Exact alignment also covers a zero high operand.  This happens when the
   product is zero and the addend is not, because the two exponents are then
   deliberately made equal before alignment. *)
Theorem smtfp_word_fma_aligned_no_sticky:
  smtfp_word_align_sticky (data : 'a word) (amount : 'c word) =
    (quotient, F) /\
  ~word_lsb (high : 'a word) /\
  w2n high + w2n quotient + 1 < INT_MIN (:'a) ==>
  let odd_sum = smtfp_word_odd_addsub subtract high quotient F in
  let negative = (odd_sum < 0w) in
  let magnitude = if negative then -odd_sum else odd_sum in
  let exact = if subtract then
      &(w2n high) - &(w2n data) / &(2 ** w2n amount)
    else &(w2n high) + &(w2n data) / &(2 ** w2n amount) in
    (exact = 0 <=> magnitude = 0w) /\
    (magnitude <> 0w ==>
      (exact < 0 <=> negative) /\
      0 <= (if negative then -exact else exact) /\
      smtfp_round_to_odd t (w2n magnitude)
        (if negative then -exact else exact))
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`data` |-> `data : 'a word`, `amount` |-> `amount : 'c word`,
     `high` |-> `high : 'a word`, `quotient` |-> `quotient : 'a word`,
     `subtract` |-> `subtract`]
    smtfp_word_fma_no_sticky_magnitude) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM] >>
  strip_tac >>
  Cases_on `smtfp_word_odd_addsub subtract high quotient F < 0w` >>
  asm_simp_tac bool_ss [smtfloatRoundTheory.smtfp_round_to_odd_def,
    wordsTheory.w2n_eq_0, realTheory.REAL_OF_NUM_EQ] >>
  simp [realTheory.REAL_OF_NUM_LT,
    realTheory.REAL_OF_NUM_LE] >>
  realLib.REAL_ARITH_TAC
QED

Theorem smtfp_word_fma_aligned_round:
  0 < t /\ dimindex (:'a) = 2 * t + 7 /\
  2 ** (2 * t + 3) <= w2n (high : 'a word) /\
  w2n high < 2 ** (2 * t + 5) /\
  w2n (data : 'a word) < 2 ** (2 * t + 5) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, sticky) ==>
  let odd_sum =
    smtfp_word_odd_addsub subtract high quotient sticky in
  let negative = (odd_sum < 0w) in
  let magnitude = if negative then -odd_sum else odd_sum in
  let exact = if subtract then
      &(w2n high) - &(w2n data) / &(2 ** w2n amount)
    else &(w2n high) + &(w2n data) / &(2 ** w2n amount) in
    (exact = 0 <=> magnitude = 0w) /\
    (magnitude <> 0w ==>
      (exact < 0 <=> negative) /\
      0 <= (if negative then -exact else exact) /\
      smtfp_round_to_odd t (w2n magnitude)
        (if negative then -exact else exact))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `odd_sum =
    smtfp_word_odd_addsub subtract high quotient sticky` >>
  qabbrev_tac `negative = (odd_sum < 0w)` >>
  qabbrev_tac `magnitude = if negative then -odd_sum else odd_sum` >>
  qabbrev_tac `exact = if subtract then
      &(w2n high) - &(w2n data) / &(2 ** w2n amount)
    else &(w2n high) + &(w2n data) / &(2 ** w2n amount)` >>
  `w2n high + w2n quotient + 1 < INT_MIN (:'a)` by
    (irule smtfp_fma_aligned_sum_capacity >>
     qexistsl_tac [`amount : 'c word`, `data : 'a word`,
       `sticky`, `t`] >>
     asm_rewrite_tac []) >>
  simp_tac bool_ss [LET_THM] >>
  Cases_on `sticky`
  >- (`2 ** (t + 2) <= w2n odd_sum /\ ~negative` by
        (mp_tac (Q.INST [`sticky` |-> `T`]
          smtfp_word_fma_sticky_lower) >>
         asm_simp_tac bool_ss [LET_THM,
           Abbr `odd_sum`, Abbr `negative`]) >>
      `0 < exact` by
        (mp_tac (Q.INST [`sticky` |-> `T`]
          smtfp_word_fma_sticky_positive) >>
         asm_simp_tac bool_ss [Abbr `exact`]) >>
      `smtfp_round_to_odd t (w2n odd_sum) exact` by
        (mp_tac (Q.INST [`sticky` |-> `T`]
          smtfp_word_fma_sticky_round_to_odd) >>
         asm_simp_tac bool_ss [Abbr `odd_sum`, Abbr `exact`]) >>
      `magnitude = odd_sum` by simp [Abbr `magnitude`] >>
      `magnitude <> 0w` by
        (`0 < 2 ** (t + 2)` by simp [] >>
         strip_tac >> fs [wordsTheory.w2n_eq_0]) >>
      `odd_sum <> 0w` by metis_tac [] >>
      asm_simp_tac bool_ss [] >>
      simp [realTheory.REAL_LT_IMP_LE] >>
      realLib.REAL_ASM_ARITH_TAC) >>
  `exact = if negative then -&(w2n magnitude)
           else &(w2n magnitude)` by
    (mp_tac (Q.INST [`subtract` |-> `subtract`,
       `high` |-> `high : 'a word`,
       `data` |-> `data : 'a word`,
       `amount` |-> `amount : 'c word`,
       `quotient` |-> `quotient : 'a word`]
       smtfp_word_fma_no_sticky_magnitude) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_simp_tac bool_ss [LET_THM,
       Abbr `exact`, Abbr `negative`,
       Abbr `odd_sum`, Abbr `magnitude`]) >>
  Cases_on `negative` >>
  asm_simp_tac bool_ss [smtfloatRoundTheory.smtfp_round_to_odd_def,
    wordsTheory.w2n_eq_0, realTheory.REAL_OF_NUM_EQ] >>
  simp [realTheory.REAL_OF_NUM_LT,
    realTheory.REAL_OF_NUM_LE] >>
  realLib.REAL_ARITH_TAC
QED

Theorem smtfp_word_fma_aligned_any:
  0 < t /\ dimindex (:'a) = 2 * t + 7 /\
  w2n (high : 'a word) < 2 ** (2 * t + 5) /\
  w2n (data : 'a word) < 2 ** (2 * t + 5) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  (sticky ==> 2 ** (2 * t + 3) <= w2n high) /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, sticky) ==>
  let odd_sum =
    smtfp_word_odd_addsub subtract high quotient sticky in
  let negative = (odd_sum < 0w) in
  let magnitude = if negative then -odd_sum else odd_sum in
  let exact = if subtract then
      &(w2n high) - &(w2n data) / &(2 ** w2n amount)
    else &(w2n high) + &(w2n data) / &(2 ** w2n amount) in
    (exact = 0 <=> magnitude = 0w) /\
    (magnitude <> 0w ==>
      (exact < 0 <=> negative) /\
      0 <= (if negative then -exact else exact) /\
      smtfp_round_to_odd t (w2n magnitude)
        (if negative then -exact else exact))
Proof
  strip_tac >>
  Cases_on `sticky`
  >- (irule smtfp_word_fma_aligned_round >>
      fs [] >> asm_rewrite_tac []) >>
  `w2n high + w2n quotient + 1 < INT_MIN (:'a)` by
    (irule smtfp_fma_aligned_sum_capacity >>
     qexistsl_tac [`amount : 'c word`, `data : 'a word`,
       `F`, `t`] >>
     asm_rewrite_tac []) >>
  simp_tac bool_ss [LET_THM] >>
  mp_tac (Q.INST [`high` |-> `high : 'a word`,
    `data` |-> `data : 'a word`,
    `amount` |-> `amount : 'c word`,
    `quotient` |-> `quotient : 'a word`,
    `subtract` |-> `subtract`, `t` |-> `t`]
    smtfp_word_fma_aligned_no_sticky) >>
  asm_simp_tac bool_ss [LET_THM]
QED

Theorem smtfp_word_fma_aligned_real_nonzero:
  0 < t /\ dimindex (:'a) = 2 * t + 7 /\
  w2n (high_word : 'a word) < 2 ** (2 * t + 5) /\
  w2n (data : 'a word) < 2 ** (2 * t + 5) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high_word /\
  (sticky ==> 2 ** (2 * t + 3) <= w2n high_word) /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient : 'a word, sticky) /\
  a_low + b_high + w2n (amount : 'c word) =
    a_high + b_low /\
  (exact : real) =
    (if (high_sign : word1) = 0w then
       &(w2n high_word) * 2 pow a_high / 2 pow (b_high + k)
     else -(&(w2n high_word) * 2 pow a_high /
       2 pow (b_high + k))) +
    (if (low_sign : word1) = 0w then
       &(w2n data) * 2 pow a_low / 2 pow (b_low + k)
     else -(&(w2n data) * 2 pow a_low /
       2 pow (b_low + k))) /\
  (odd_sum : 'a word) = smtfp_word_odd_addsub
    (high_sign <> low_sign) high_word quotient sticky /\
  negative = (odd_sum < 0w) /\
  (mag_word : 'a word) =
    (if negative then -odd_sum else odd_sum) /\
  (aligned : real) =
    (if high_sign = low_sign then
       &(w2n high_word) + &(w2n data) / 2 pow w2n amount
     else &(w2n high_word) - &(w2n data) / 2 pow w2n amount) /\
  (r : real) = (if negative then -aligned else aligned) /\
  (sign : word1) =
    high_sign ?? (if negative then 1w else 0w) ==>
  (exact = 0 <=> mag_word = 0w) /\
  (mag_word <> 0w ==>
    0 < r /\
    smtfp_round_to_odd t (w2n mag_word) r /\
    exact = (if sign = 0w then
      r * 2 pow a_high / 2 pow (b_high + k)
    else -(r * 2 pow a_high / 2 pow (b_high + k))))
Proof
  strip_tac >>
  (fn g => mp_tac (Q.INST [`high` |-> `high_word : 'a word`,
    `data` |-> `data : 'a word`,
    `amount` |-> `amount : 'c word`,
    `quotient` |-> `quotient : 'a word`,
    `subtract` |-> `(high_sign : word1) <> low_sign`,
    `t` |-> `t`] smtfp_word_fma_aligned_any) g) >>
  impl_tac >- (rpt conj_tac >>
    (first_assum ACCEPT_TAC ORELSE metis_tac [])) >>
  simp_tac bool_ss [LET_THM] >>
  strip_tac >>
  `exact = if (sign : word1) = 0w then
      r * 2 pow a_high / 2 pow (b_high + k)
    else -(r * 2 pow a_high / 2 pow (b_high + k))` by
    ((fn g => mp_tac (Q.INST
       [`high` |-> `w2n (high_word : 'a word)`,
        `low` |-> `w2n (data : 'a word)`,
        `j` |-> `w2n (amount : 'c word)`,
        `a_high` |-> `a_high`, `a_low` |-> `a_low`,
        `b_high` |-> `b_high`, `b_low` |-> `b_low`,
        `k` |-> `k`,
        `high_sign` |-> `high_sign : word1`,
        `low_sign` |-> `low_sign : word1`,
        `negative` |-> `negative`]
       smtfp_fma_signed_aligned_scale) g) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM] >>
     qpat_x_assum `exact = _` (fn th =>
       once_rewrite_tac [GSYM th]) >>
     qpat_x_assum `aligned = _` (fn th =>
       once_rewrite_tac [GSYM th]) >>
     qpat_x_assum `r = _` (fn th =>
       once_rewrite_tac [GSYM th]) >>
     qpat_x_assum `sign = _` (fn th =>
       once_rewrite_tac [GSYM th]) >>
     disch_then ACCEPT_TAC) >>
  `0 < (2 : real) pow a_high / 2 pow (b_high + k)` by
    simp [realTheory.REAL_LT_DIV] >>
  `exact = 0 <=> r = 0` by
    (Cases_on `(sign : word1) = 0w` >>
     asm_simp_tac bool_ss [realTheory.REAL_NEG_EQ0,
       realTheory.real_div, realTheory.REAL_ENTIRE,
       realTheory.REAL_INV_EQ_0] >>
     simp []) >>
  `r = 0 <=> aligned = 0` by
    (Cases_on `negative` >>
     asm_simp_tac bool_ss [realTheory.REAL_NEG_EQ0]) >>
  `(if high_sign <> low_sign then
      &(w2n high_word) - &(w2n data) /
        &(2 ** w2n amount)
    else &(w2n high_word) + &(w2n data) /
        &(2 ** w2n amount)) = aligned` by
    (Cases_on `(high_sign : word1) = low_sign` >>
     asm_simp_tac bool_ss [realTheory.REAL_OF_NUM_POW]) >>
  conj_tac >- metis_tac [] >>
  strip_tac >>
  `0 <= r` by metis_tac [] >>
  `r <> 0` by metis_tac [] >>
  `0 < r` by
    metis_tac [realTheory.REAL_LE_LT] >>
  metis_tac []
QED

Theorem smtfp_word_lsl_bv_value:
  w2n (data : 'a word) * 2 ** w2n (amount : 'b word) <
    dimword (:'a) ==>
  w2n (smtfp_word_lsl_bv data amount) =
    w2n data * 2 ** w2n amount
Proof
  strip_tac >>
  rewrite_tac [smtfloatReplayWordTheory.smtfp_word_lsl_bv_exact] >>
  `(n2w (2 ** w2n amount) : 'a word) * n2w (w2n data) =
   n2w (2 ** w2n amount * w2n data)` by
    MATCH_ACCEPT_TAC wordsTheory.word_mul_n2w >>
  `(n2w (2 ** w2n amount) : 'a word) * data =
   n2w (2 ** w2n amount * w2n data)` by
    metis_tac [wordsTheory.n2w_w2n] >>
  `data << w2n amount =
   n2w (2 ** w2n amount * w2n data) : 'a word` by
    metis_tac [wordsTheory.WORD_MUL_LSL] >>
  `2 ** w2n amount * w2n data =
   w2n data * 2 ** w2n amount` by
    MATCH_ACCEPT_TAC arithmeticTheory.MULT_COMM >>
  asm_rewrite_tac [wordsTheory.w2n_n2w] >>
  MATCH_MP_TAC arithmeticTheory.LESS_MOD >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_normalise_bounds:
  0 < n /\ n < 2 ** a ==>
  let k = a - 1 - LOG2 n in
    2 ** (a - 1) <= n * 2 ** k /\ n * 2 ** k < 2 ** a
Proof
  strip_tac >>
  `0 < a` by (Cases_on `a` >> fs []) >>
  `LOG2 n < a` by fs [bitTheory.LT_TWOEXP] >>
  `2 ** LOG2 n <= n /\ n < 2 ** (LOG2 n + 1)` by
    (mp_tac (Q.SPECL [`2`, `n`] logrootTheory.LOG) >>
     asm_simp_tac std_ss [bitTheory.LOG2_def,
       arithmeticTheory.ADD1]) >>
  qabbrev_tac `k = a - 1 - LOG2 n` >>
  `LOG2 n + k = a - 1 /\ LOG2 n + 1 + k = a` by
    (simp [Abbr `k`] >> decide_tac) >>
  `2 ** LOG2 n * 2 ** k = 2 ** (a - 1)` by
    asm_simp_tac std_ss [GSYM arithmeticTheory.EXP_ADD] >>
  `2 ** (LOG2 n + 1) * 2 ** k = 2 ** a` by
    asm_simp_tac std_ss [GSYM arithmeticTheory.EXP_ADD] >>
  simp_tac bool_ss [LET_THM] >>
  `0 < 2 ** k` by simp [] >>
  conj_tac
  >- (qpat_x_assum `2 ** LOG2 n * 2 ** k = 2 ** (a - 1)`
        (fn th => rewrite_tac [GSYM th]) >>
      asm_simp_tac std_ss [arithmeticTheory.LE_MULT_RCANCEL]) >>
  qpat_x_assum `2 ** (LOG2 n + 1) * 2 ** k = 2 ** a`
    (fn th => rewrite_tac [GSYM th]) >>
  asm_simp_tac std_ss [arithmeticTheory.LT_MULT_RCANCEL]
QED

Theorem smtfp_fma_high_magnitude_lz:
  2 ** (2 * t + 3) <= n /\
  k = 2 * t + 6 - LOG2 n ==>
  k <= 3
Proof
  strip_tac >>
  `~(LOG2 n < 2 * t + 3)` by
    (strip_tac >>
     `n <> 0` by
       (Cases_on `n` >> fs []) >>
     `n < 2 ** (2 * t + 3)` by
       asm_simp_tac std_ss [bitTheory.LT_TWOEXP] >>
     decide_tac) >>
  decide_tac
QED

Theorem smtfp_word_fma_normalise_exact:
  (magnitude : 'a word) <> 0w /\
  dimindex (:'a) <= dimword (:'c) ==>
  let lz = smtfp_word_leading_zeros magnitude : 'c word in
  let normalised = smtfp_word_lsl_bv magnitude lz in
    w2n lz = dimindex (:'a) - 1 - LOG2 (w2n magnitude) /\
    w2n normalised = w2n magnitude * 2 ** w2n lz /\
    2 ** (dimindex (:'a) - 1) <= w2n normalised /\
    w2n normalised < dimword (:'a)
Proof
  strip_tac >>
  qabbrev_tac `k = dimindex (:'a) - 1 - LOG2 (w2n magnitude)` >>
  `0 < w2n magnitude /\
   w2n magnitude < 2 ** dimindex (:'a)` by
    (simp [GSYM wordsTheory.dimword_def,
      wordsTheory.w2n_lt] >>
     Cases_on `magnitude` >> fs []) >>
  `k < dimindex (:'a)` by
    (`0 < dimindex (:'a)` by simp [] >>
     simp [Abbr `k`] >> decide_tac) >>
  `k < dimword (:'c)` by decide_tac >>
  `w2n (smtfp_word_leading_zeros magnitude : 'c word) = k` by
    (asm_simp_tac std_ss
       [smtfloatWordRoundTheory.smtfp_word_leading_zeros_value,
        wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD,
        Abbr `k`]) >>
  `2 ** (dimindex (:'a) - 1) <= w2n magnitude * 2 ** k /\
   w2n magnitude * 2 ** k < 2 ** dimindex (:'a)` by
    (mp_tac (Q.INST [`n` |-> `w2n magnitude`,
       `a` |-> `dimindex (:'a)`] smtfp_fma_normalise_bounds) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM, Abbr `k`]) >>
  `w2n magnitude * 2 ** k < dimword (:'a)` by
    asm_simp_tac std_ss [wordsTheory.dimword_def] >>
  asm_simp_tac bool_ss [LET_THM, smtfp_word_lsl_bv_value,
    Abbr `k`]
QED

Theorem smtfp_fma_any_magnitude_lz:
  dimindex (:'a) = 2 * t + 7 /\
  dimindex (:'a) <= dimword (:'c) /\
  (magnitude : 'a word) <> 0w ==>
  w2n (smtfp_word_leading_zeros magnitude : 'c word) <=
    2 * t + 6
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`magnitude` |-> `magnitude : 'a word`]
    smtfp_word_fma_normalise_exact) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM] >>
  strip_tac >>
  decide_tac
QED

Theorem smtfp_fma_high_word_lz:
  dimindex (:'a) = 2 * t + 7 /\
  dimindex (:'a) <= dimword (:'c) /\
  (magnitude : 'a word) <> 0w /\
  2 ** (2 * t + 3) <= w2n magnitude ==>
  w2n (smtfp_word_leading_zeros magnitude : 'c word) <= 3
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`magnitude` |-> `magnitude : 'a word`]
    smtfp_word_fma_normalise_exact) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM] >>
  strip_tac >>
  mp_tac (Q.INST
    [`t` |-> `t`, `n` |-> `w2n (magnitude : 'a word)`,
     `k` |-> `w2n (smtfp_word_leading_zeros magnitude : 'c word)`]
    smtfp_fma_high_magnitude_lz) >>
  impl_tac >- (asm_rewrite_tac [] >> decide_tac) >>
  simp []
QED

Theorem smtfp_word_fma_fit_exact:
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  2 ** (dimindex (:'a) - 1) <= w2n (normalised : 'a word) ==>
  smtfp_round_to_odd (dimindex (:'t))
    (w2n (smtfp_word_fit normalised : 's word))
    (&(w2n normalised) * 2 pow dimindex (:'s) /
       2 pow dimindex (:'a))
Proof
  strip_tac >>
  irule smtfloatWordMulTheory.smtfp_word_fit_round_to_odd >>
  strip_tac >>
  `dimindex (:'t) + 2 +
     (dimindex (:'a) - dimindex (:'s)) <= dimindex (:'a) - 1` by
    decide_tac >>
  `2 ** (dimindex (:'t) + 2 +
      (dimindex (:'a) - dimindex (:'s))) <=
   2 ** (dimindex (:'a) - 1)` by
    simp [arithmeticTheory.EXP_BASE_LE_MONO] >>
  decide_tac
QED

Theorem smtfp_word_fma_normalise_fit_odd:
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'a) <= dimword (:'c) /\
  (magnitude : 'a word) <> 0w ==>
  let lz = smtfp_word_leading_zeros magnitude : 'c word in
  let normalised = smtfp_word_lsl_bv magnitude lz in
  let sig = smtfp_word_fit normalised : 's word in
    smtfp_round_to_odd (dimindex (:'t)) (w2n sig)
      (&(w2n magnitude) * 2 pow w2n lz /
        2 pow (dimindex (:'t) + 2))
Proof
  strip_tac >>
  qabbrev_tac `lz = smtfp_word_leading_zeros magnitude : 'c word` >>
  qabbrev_tac `normalised = smtfp_word_lsl_bv magnitude lz` >>
  `w2n normalised = w2n magnitude * 2 ** w2n lz /\
   2 ** (dimindex (:'a) - 1) <= w2n normalised` by
    (mp_tac (Q.INST [`magnitude` |-> `magnitude : 'a word`]
       smtfp_word_fma_normalise_exact) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM] >>
     strip_tac >>
     fs [Abbr `lz`, Abbr `normalised`]) >>
  mp_tac (Q.INST [`normalised` |-> `normalised : 'a word`]
    smtfp_word_fma_fit_exact) >>
  impl_tac >- asm_rewrite_tac [] >>
  `(&(w2n normalised) : real) * 2 pow dimindex (:'s) /
   2 pow dimindex (:'a) =
   &(w2n magnitude) * 2 pow w2n lz /
   2 pow (dimindex (:'t) + 2)` by
    (mp_tac (Q.INST [`a` |-> `dimindex (:'a)`,
       `s` |-> `dimindex (:'s)`,
       `t` |-> `dimindex (:'t)`,
       `n` |-> `w2n (normalised : 'a word)`]
       smtfp_fma_fit_scale) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_simp_tac std_ss [realTheory.REAL_OF_NUM_MUL,
       realTheory.REAL_OF_NUM_POW]) >>
  asm_simp_tac bool_ss [LET_THM, Abbr `lz`, Abbr `normalised`]
QED

Theorem smtfp_fma_fitted_high:
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  2 ** (dimindex (:'a) - 1) <=
    w2n (normalised : 'a word) ==>
  2 ** (dimindex (:'s) - 1) <=
    w2n (smtfp_word_fit normalised : 's word)
Proof
  strip_tac >>
  qabbrev_tac `t = dimindex (:'t)` >>
  `dimindex (:'a) = 2 * t + 7 /\
   dimindex (:'s) = t + 5` by
    simp [Abbr `t`] >>
  `dimindex (:'a) - 1 = 2 * t + 6 /\
   dimindex (:'s) - 1 = t + 4` by
    decide_tac >>
  `2 ** (2 * t + 6) <= w2n normalised` by
    metis_tac [] >>
  `smtfp_round_to_odd t
    (w2n (smtfp_word_fit normalised : 's word))
    (&(w2n normalised) * 2 pow dimindex (:'s) /
       2 pow dimindex (:'a))` by
    (qunabbrev_tac `t` >>
     irule smtfp_word_fma_fit_exact >>
     asm_rewrite_tac []) >>
  `&(w2n normalised) * 2 pow dimindex (:'s) /
      2 pow dimindex (:'a) =
   &(w2n normalised) / 2 pow (t + 2)` by
    (irule smtfp_fma_fit_scale >>
     asm_rewrite_tac []) >>
  `(2 : real) pow (t + 4) <=
    &(w2n normalised) / 2 pow (t + 2)` by
    (`(0 : real) < 2 pow (t + 2)` by simp [] >>
     asm_simp_tac bool_ss [realTheory.REAL_LE_RDIV_EQ] >>
     `2 pow (t + 4) * 2 pow (t + 2) =
      &(2 ** (2 * t + 6)) : real` by
       (rewrite_tac [GSYM realTheory.REAL_POW_ADD,
          GSYM realTheory.REAL_OF_NUM_POW] >>
        AP_TERM_TAC >> decide_tac) >>
     asm_rewrite_tac [realTheory.REAL_OF_NUM_LE]) >>
  `2 ** (t + 4) <=
    w2n (smtfp_word_fit normalised : 's word)` by
    (qunabbrev_tac `t` >>
     irule smtfp_fma_round_to_odd_high >>
     qexists_tac `&(w2n normalised) /
       2 pow (dimindex (:'t) + 2)` >>
     asm_rewrite_tac [] >> metis_tac []) >>
  asm_rewrite_tac [] >> decide_tac
QED

Theorem smtfp_fma_fitted_lz_zero:
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  2 ** (dimindex (:'a) - 1) <=
    w2n (normalised : 'a word) ==>
  (smtfp_word_fit normalised : 's word) <> 0w /\
  dimindex (:'s) - 1 -
    LOG2 (w2n (smtfp_word_fit normalised : 's word)) = 0
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `n = w2n
    (smtfp_word_fit normalised : 's word)` >>
  qabbrev_tac `t = dimindex (:'t)` >>
  `dimindex (:'s) = t + 5` by
    simp [Abbr `t`] >>
  `dimindex (:'s) - 1 = t + 4` by decide_tac >>
  `2 ** (dimindex (:'s) - 1) <=
    w2n (smtfp_word_fit normalised : 's word)` by
    (qunabbrev_tac `t` >>
     irule smtfp_fma_fitted_high >>
     asm_rewrite_tac []) >>
  `2 ** (t + 4) <= n` by
    (qpat_x_assum `dimindex (:'s) - 1 = t + 4`
       (fn th => once_rewrite_tac [GSYM th]) >>
     simp_tac bool_ss [Abbr `n`] >>
     qpat_x_assum `2 ** (dimindex (:'s) - 1) <= _`
       ACCEPT_TAC) >>
  `n < dimword (:'s)` by
    simp [Abbr `n`, wordsTheory.w2n_lt] >>
  `dimword (:'s) = 2 ** (t + 5)` by
    asm_simp_tac std_ss [wordsTheory.dimword_def] >>
  `n < 2 ** (t + 5)` by metis_tac [] >>
  `LOG2 n = t + 4` by
    (irule bitTheory.LOG2_UNIQUE >>
     `SUC (t + 4) = t + 5` by decide_tac >>
     qpat_x_assum `SUC (t + 4) = t + 5`
       (fn th => once_rewrite_tac [th]) >>
     asm_rewrite_tac []) >>
  `0 < 2 ** (t + 4)` by simp [] >>
  `0 < n` by decide_tac >>
  `smtfp_word_fit normalised <> 0w : 's word` by
    (strip_tac >> fs [Abbr `n`]) >>
  conj_tac
  >- (qpat_x_assum `smtfp_word_fit normalised <> 0w : 's word`
        ACCEPT_TAC) >>
  qunabbrev_tac `n` >>
  qpat_x_assum `dimindex (:'s) - 1 = t + 4`
    (fn th => once_rewrite_tac [th]) >>
  qpat_x_assum
    `LOG2 (w2n (smtfp_word_fit normalised : 's word)) = t + 4`
    (fn th => once_rewrite_tac [th]) >>
  simp []
QED

Theorem smtfp_fma_fitted_round:
  2 <= dimindex (:'w) /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  B = words$INT_MAX (:'w) /\ B < words$INT_MIN (:'c) /\
  (sig : 's word) <> 0w /\
  2 ** (dimindex (:'t) + 4) <= w2n sig /\
  dimindex (:'s) - 1 - LOG2 (w2n sig) = 0 /\
  smtfp_word_round_capacity (:'t # 'w)
    (exp_in : 'c word) 0 /\
  w2i exp_in = &(a + 2) - &(b + k) /\
  0 <= r /\
  smtfp_round_to_odd (dimindex (:'t)) magnitude r /\
  smtfp_round_to_odd (dimindex (:'t)) (w2n sig)
    (&magnitude * 2 pow k / 2 pow (dimindex (:'t) + 2)) ==>
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
  (SmtFp (canon (smt_float_round mode (sign = 1w)
    (if sign = 0w then
       r * 2 pow a / 2 pow (b + 2 * dimindex (:'t) + 3)
     else -(r * 2 pow a /
       2 pow (b + 2 * dimindex (:'t) + 3))))) : ('t,'w) smtfp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  (fn g => mp_tac (Q.INST
    [`r` |-> `r : real`, `a` |-> `a`, `b` |-> `b`,
     `k` |-> `k`, `magnitude` |-> `magnitude`,
     `significand` |-> `w2n (sig : 's word)`,
     `mode` |-> `mode`, `sign` |-> `sign : word1`]
    (SPEC_ALL smtfp_fma_two_stage_fitted)) g) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [th]) >>
  (* Reuse the exponent term in the assumption to preserve its word type. *)
  qpat_x_assum `w2i exp_in = _` (fn th =>
    assume_tac th >>
    ASM_CASES_TAC
      (mk_comb
        (mk_comb (``$<= : int -> int -> bool``, lhs (concl th)),
         ``&B : int``)))
  >- ((fn g => MATCH_MP_TAC (Q.INST
        [`a` |-> `a + 2`, `b` |-> `b + k`]
        smtfloatWordRoundTheory.smtfp_word_round_exact) g) >>
      asm_rewrite_tac [] >>
      fs [] >> intLib.ARITH_TAC) >>
  `&B < w2i exp_in` by intLib.ARITH_TAC >>
  `w2i (n2w B : 'c word) = &B` by
    (irule integer_wordTheory.w2i_n2w_pos >>
     decide_tac) >>
  `(n2w B : 'c word) < exp_in` by
    (asm_simp_tac bool_ss [integer_wordTheory.WORD_LTi,
       integer_wordTheory.w2i_n2w_pos] >>
     fs [] >> intLib.ARITH_TAC) >>
  `b + k + B + 1 <= a + 2` by
    (fs [integerTheory.INT_ADD,
      integerTheory.INT_MUL] >> intLib.ARITH_TAC) >>
  `2 pow (B + 1) <=
    &(w2n sig) * 2 pow (a + 2) /
      2 pow (b + k + dimindex (:'t) + 3)` by
    (irule smtfp_fma_fitted_overflow_bound >>
     asm_rewrite_tac []) >>
  `smtfp_word_round mode sign sig exp_in shape =
    smtfp_circuit_overflow mode
      (ARB : ('t,'w) smtfp) sign` by
    (irule smtfloatWordRoundTheory.smtfp_word_round_overflow >>
     qpat_x_assum `B = words$INT_MAX (:'w)`
       (fn th => once_rewrite_tac [GSYM th]) >>
     asm_rewrite_tac []) >>
  `smt_float_round mode (sign = 1w)
      (if sign = 0w then
         &(w2n sig) * 2 pow (a + 2) /
           2 pow (b + k + dimindex (:'t) + 3)
       else -(&(w2n sig) * 2 pow (a + 2) /
           2 pow (b + k + dimindex (:'t) + 3))) =
    smtfp_rep (smtfp_circuit_overflow mode
      (ARB : ('t,'w) smtfp) sign) : ('t,'w) float` by
    (irule smtfloatRoundTheory.smtfp_round_overflow >>
     qpat_x_assum `B = words$INT_MAX (:'w)`
       (fn th => once_rewrite_tac [GSYM th]) >>
     asm_rewrite_tac []) >>
  asm_rewrite_tac [] >>
  simp [smtfloatTheory.canon_def,
    smtfloatTheory.smtfp_rep_canonical]
QED

(* A nonzero aligned magnitude reaches the shared rounder after one
   normalisation and one fit.  The exponent and capacity hypotheses expose
   exactly what a caller must establish from the input format. *)
Theorem smtfp_word_fma_round_magnitude_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  dimindex (:'a) <= dimword (:'c) /\
  B = words$INT_MAX (:'w) /\ B < words$INT_MIN (:'c) /\
  (mag_word : 'a word) <> 0w /\
  (lz : 'c word) = smtfp_word_leading_zeros mag_word /\
  (normalised : 'a word) = smtfp_word_lsl_bv mag_word lz /\
  (sig : 's word) = smtfp_word_fit normalised /\
  (exp_in : 'c word) = high_exp + 2w - lz /\
  w2i high_exp = &a - &b /\ k = w2n lz /\
  integer_word$INT_MIN (:'c) <= &(a + 2) - &(b + k) /\
  &(a + 2) - &(b + k) <= integer_word$INT_MAX (:'c) /\
  smtfp_word_round_capacity (:'t # 'w) exp_in 0 /\
  0 <= r /\
  smtfp_round_to_odd (dimindex (:'t)) (w2n mag_word) r ==>
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
  (SmtFp (canon (smt_float_round mode (sign = 1w)
    (if sign = 0w then
       r * 2 pow a / 2 pow (b + 2 * dimindex (:'t) + 3)
     else -(r * 2 pow a /
       2 pow (b + 2 * dimindex (:'t) + 3))))) : ('t,'w) smtfp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `2 ** (dimindex (:'a) - 1) <= w2n normalised` by
    (mp_tac (Q.INST [`magnitude` |-> `mag_word : 'a word`]
      smtfp_word_fma_normalise_exact) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM] >> metis_tac []) >>
  `sig <> 0w /\
   dimindex (:'s) - 1 - LOG2 (w2n sig) = 0` by
    (mp_tac (Q.INST [`normalised` |-> `normalised : 'a word`]
      smtfp_fma_fitted_lz_zero) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_rewrite_tac []) >>
  `2 ** (dimindex (:'s) - 1) <= w2n sig` by
    (mp_tac (Q.INST [`normalised` |-> `normalised : 'a word`]
      smtfp_fma_fitted_high) >>
     impl_tac >- asm_rewrite_tac [] >>
     metis_tac []) >>
  `dimindex (:'s) - 1 = dimindex (:'t) + 4` by decide_tac >>
  `2 ** (dimindex (:'t) + 4) <= w2n sig` by
    metis_tac [] >>
  `w2i exp_in = &(a + 2) - &(b + k)` by
    (mp_tac (Q.INST [`high_exp` |-> `high_exp : 'c word`,
      `lz` |-> `lz : 'c word`, `a` |-> `a`, `b` |-> `b`,
      `k` |-> `k`] smtfp_fma_exponent_adjust_exact) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_rewrite_tac []) >>
  `smtfp_round_to_odd (dimindex (:'t)) (w2n sig)
     (&(w2n mag_word) * 2 pow k /
       2 pow (dimindex (:'t) + 2))` by
    (mp_tac (Q.INST [`magnitude` |-> `mag_word : 'a word`]
      smtfp_word_fma_normalise_fit_odd) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_simp_tac bool_ss [LET_THM]) >>
  (fn g => MATCH_MP_TAC (Q.INST
    [`magnitude : num` |-> `w2n (mag_word : 'a word)`]
    smtfp_fma_fitted_round) g) >>
  asm_rewrite_tac []
QED

Theorem smtfp_word_fma_round_nonzero_real:
  2 <= dimindex (:'w) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  dimindex (:'a) <= dimword (:'c) /\
  B = words$INT_MAX (:'w) /\ B < words$INT_MIN (:'c) /\
  (mag_word : 'a word) <> 0w /\
  (lz : 'c word) = smtfp_word_leading_zeros mag_word /\
  (normalised : 'a word) = smtfp_word_lsl_bv mag_word lz /\
  (sig : 's word) = smtfp_word_fit normalised /\
  (exp_in : 'c word) = high_exp + 2w - lz /\
  w2i high_exp = &a - &b /\ k = w2n lz /\
  integer_word$INT_MIN (:'c) <= &(a + 2) - &(b + k) /\
  &(a + 2) - &(b + k) <= integer_word$INT_MAX (:'c) /\
  smtfp_word_round_capacity (:'t # 'w) exp_in 0 /\
  0 < (r : real) /\
  smtfp_round_to_odd (dimindex (:'t)) (w2n mag_word) r /\
  (exact : real) =
    (if (sign : word1) = 0w then
       r * 2 pow a / 2 pow (b + 2 * dimindex (:'t) + 3)
     else -(r * 2 pow a /
       2 pow (b + 2 * dimindex (:'t) + 3))) ==>
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
  (SmtFp (canon (smt_float_round mode (exact < 0) exact)) :
    ('t,'w) smtfp)
Proof
  strip_tac >>
  `exact < 0 <=> (sign : word1) = 1w` by
    (mp_tac (Q.INST [`r` |-> `r : real`,
      `a` |-> `a`, `b` |-> `b + 2 * dimindex (:'t) + 3`,
      `sign` |-> `sign : word1`]
      smtfp_fma_nonzero_scaled_sign) >>
     asm_rewrite_tac [] >>
     metis_tac []) >>
  mp_tac (Q.INST [`mag_word` |-> `mag_word : 'a word`,
    `sig` |-> `sig : 's word`,
    `lz` |-> `lz : 'c word`,
    `exp_in` |-> `exp_in : 'c word`,
    `sign` |-> `sign : word1`, `r` |-> `r : real`]
    smtfp_word_fma_round_magnitude_exact) >>
  impl_tac >- (asm_rewrite_tac [] >>
    realLib.REAL_ASM_ARITH_TAC) >>
  asm_rewrite_tac []
QED

Theorem smtfp_word_fma_ordered_nonzero_exact:
  2 <= dimindex (:'w) /\ 0 < dimindex (:'t) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  dimindex (:'a) <= dimword (:'c) /\
  B = words$INT_MAX (:'w) /\ B < words$INT_MIN (:'c) /\
  w2n (high_word : 'a word) <
    2 ** (2 * dimindex (:'t) + 5) /\
  w2n (data : 'a word) <
    2 ** (2 * dimindex (:'t) + 5) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high_word /\
  (sticky ==>
    2 ** (2 * dimindex (:'t) + 3) <= w2n high_word) /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient : 'a word, sticky) /\
  a_low + b_high + w2n (amount : 'c word) =
    a_high + b_low /\
  (exact : real) =
    (if (high_sign : word1) = 0w then
       &(w2n high_word) * 2 pow a_high /
         2 pow (b_high + 2 * dimindex (:'t) + 3)
     else -(&(w2n high_word) * 2 pow a_high /
       2 pow (b_high + 2 * dimindex (:'t) + 3))) +
    (if (low_sign : word1) = 0w then
       &(w2n data) * 2 pow a_low /
         2 pow (b_low + 2 * dimindex (:'t) + 3)
     else -(&(w2n data) * 2 pow a_low /
       2 pow (b_low + 2 * dimindex (:'t) + 3))) /\
  (odd_sum : 'a word) = smtfp_word_odd_addsub
    (high_sign <> low_sign) high_word quotient sticky /\
  negative = (odd_sum < 0w) /\
  (mag_word : 'a word) =
    (if negative then -odd_sum else odd_sum) /\
  mag_word <> 0w /\
  (aligned : real) =
    (if high_sign = low_sign then
       &(w2n high_word) + &(w2n data) / 2 pow w2n amount
     else &(w2n high_word) - &(w2n data) / 2 pow w2n amount) /\
  (r : real) = (if negative then -aligned else aligned) /\
  (sign : word1) =
    high_sign ?? (if negative then 1w else 0w) /\
  (lz : 'c word) = smtfp_word_leading_zeros mag_word /\
  (normalised : 'a word) = smtfp_word_lsl_bv mag_word lz /\
  (sig : 's word) = smtfp_word_fit normalised /\
  (exp_in : 'c word) = high_exp + 2w - lz /\
  w2i high_exp = &a_high - &b_high /\
  lz_count = w2n lz /\
  integer_word$INT_MIN (:'c) <=
    &(a_high + 2) - &(b_high + lz_count) /\
  &(a_high + 2) - &(b_high + lz_count) <=
    integer_word$INT_MAX (:'c) /\
  smtfp_word_round_capacity (:'t # 'w) exp_in 0 ==>
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
  (SmtFp (canon (smt_float_round mode (exact < 0) exact)) :
    ('t,'w) smtfp)
Proof
  strip_tac >>
  `0 < r /\
   smtfp_round_to_odd (dimindex (:'t)) (w2n mag_word) r /\
   exact = (if (sign : word1) = 0w then
     r * 2 pow a_high /
       2 pow (b_high + 2 * dimindex (:'t) + 3)
   else -(r * 2 pow a_high /
     2 pow (b_high + 2 * dimindex (:'t) + 3)))` by
    ((fn g => mp_tac (Q.INST
      [`t` |-> `dimindex (:'t)`,
       `k` |-> `2 * dimindex (:'t) + 3`]
      smtfp_word_fma_aligned_real_nonzero) g) >>
     impl_tac >- asm_rewrite_tac
       [arithmeticTheory.ADD_ASSOC] >>
     metis_tac [arithmeticTheory.ADD_ASSOC]) >>
  (fn g => MATCH_MP_TAC (Q.INST
    [`a` |-> `a_high`, `b` |-> `b_high`,
     `k` |-> `lz_count`]
    smtfp_word_fma_round_nonzero_real) g) >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_round_word_to_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  (sig : 's word) <> 0w /\
  smtfp_word_round_capacity (:'t # 'w) (exp_in : 'c word)
    (dimindex (:'s) - 1 - LOG2 (w2n sig)) /\
  w2i exp_in <= &INT_MAX (:'w) /\
  w2i exp_in = &a - &b /\ 0 <= x /\
  smtfp_round_to_odd (dimindex (:'t)) (w2n sig)
    (x * 2 pow (b + dimindex (:'t) + 3) / 2 pow a) ==>
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
  (SmtFp (canon (smt_float_round mode (sign = 1w)
    (if sign = 0w then x else -x))) : ('t,'w) smtfp)
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`exp_in` |-> `exp_in : 'c word`,
     `sig` |-> `sig : 's word`,
     `shape` |-> `shape : 'd word`,
     `a` |-> `a`, `b` |-> `b`,
     `mode` |-> `mode`, `sign` |-> `sign`]
    (SPEC_ALL smtfloatWordRoundTheory.smtfp_word_round_exact)) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [th]) >>
  mp_tac (Q.INST
    [`n` |-> `w2n (sig : 's word)`,
     `x` |-> `x`, `a` |-> `a`,
     `b` |-> `b + dimindex (:'t) + 3`,
     `mode` |-> `mode`, `sign` |-> `sign`]
    (SPEC_ALL smtfloatRoundTheory.smtfp_round_alike)) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [th])
QED

(* The working significands have three guard bits.  Product and addend have
   the same scale: product << 3 and unpacked addend << (t + 3).  The working
   word has a sign bit and one carry bit above either summand.  The smaller
   exponent is aligned once; its discarded bits become one sticky bit. *)
Definition smtfp_word_fma_fields_def:
  smtfp_word_fma_fields mode
      (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (sz : word1) (ez : 'w word) (fz : 't word)
      (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) :
      word1 # 'w word # 't word =
    let sign_product = sx ?? sy in
    let xzero = (ex = 0w /\ fx = 0w) in
    let yzero = (ey = 0w /\ fy = 0w) in
    let zzero = (ez = 0w /\ fz = 0w) in
    let product_inf = (ex = UINT_MAXw \/ ey = UINT_MAXw) in
    let zinf = (ez = UINT_MAXw) in
    let zero_sign =
      if (xzero \/ yzero) /\ zzero /\ sign_product = sz then sz
      else if mode = RTN then 1w else 0w in
      if smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy \/
         smtfp_nan_pattern ez fz then (0w, UINT_MAXw, 1w)
      else if product_inf /\ (xzero \/ yzero) \/
              zinf /\ product_inf /\ sign_product <> sz then
        (0w, UINT_MAXw, 1w)
      else if zinf then (sz, UINT_MAXw, 0w)
      else if product_inf then (sign_product, UINT_MAXw, 0w)
      else if (xzero \/ yzero) /\ zzero then (zero_sign, 0w, 0w)
      else
        let (sigx, expx) =
          smtfp_word_unpack ex fx : 'm word # 'c word in
        let (sigy, expy) =
          smtfp_word_unpack ey fy : 'm word # 'c word in
        let (sigz, expz) =
          smtfp_word_unpack ez fz : 'm word # 'c word in
        let product =
          smtfp_word_multiply (w2w sigx : 'p word) (w2w sigy) in
        let product_mag = (w2w product : 'a word) << 3 in
        let addend_mag = (w2w sigz : 'a word) <<
          (dimindex (:'t) + 3) in
        let product_exp = if xzero \/ yzero then expz else expx + expy in
        let addend_exp = if zzero then product_exp else expz in
        let product_high = (addend_exp <= product_exp) in
        let high_exp = if product_high then product_exp else addend_exp in
        let low_exp = if product_high then addend_exp else product_exp in
        let high = if product_high then product_mag else addend_mag in
        let low = if product_high then addend_mag else product_mag in
        let high_sign = if product_high then sign_product else sz in
        let low_sign = if product_high then sz else sign_product in
        let (quotient, sticky) =
          smtfp_word_align_sticky low (high_exp - low_exp) in
        let same_sign = (high_sign = low_sign) in
        let odd_sum =
          smtfp_word_odd_addsub (~same_sign) high quotient sticky in
        let negative = (odd_sum < 0w) in
        let magnitude = if negative then -odd_sum else odd_sum in
          if magnitude = 0w then (zero_sign, 0w, 0w)
          else
            let sign = high_sign ?? (if negative then 1w else 0w) in
            let lz = smtfp_word_leading_zeros magnitude : 'c word in
            let normalised = smtfp_word_lsl_bv magnitude lz in
            let significand = smtfp_word_fit normalised : 's word in
            let exponent = high_exp + 2w - lz in
            let (encoded, fraction) =
              smtfp_word_round_fields mode sign significand exponent
                (ARB : 'd word) in
              (sign, encoded, fraction)
End

Definition smtfp_word_fma_def:
  smtfp_word_fma mode
      (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (sz : word1) (ez : 'w word) (fz : 't word)
      (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) : ('t,'w) smtfp =
    let (sign, exponent, fraction) =
      smtfp_word_fma_fields mode sx ex fx sy ey fy sz ez fz widths in
      smtfp_bits sign exponent fraction
End

Theorem smtfp_word_fma_round_fields_bridge:
  smtfp_bits sign
    (FST (smtfp_word_round_fields mode sign sig exp_in shape :
      'w word # 't word))
    (SND (smtfp_word_round_fields mode sign sig exp_in shape :
      'w word # 't word)) =
  (smtfp_word_round mode sign sig exp_in shape : ('t,'w) smtfp)
Proof
  Cases_on `smtfp_word_round_fields mode sign sig exp_in shape :
    'w word # 't word` >>
  simp [smtfloatWordRoundTheory.smtfp_word_round_def, LET_THM]
QED

Theorem smtfp_word_fma_pair_fields_bridge:
  (\(result_sign, exponent, fraction).
      smtfp_bits result_sign exponent fraction)
    ((\(encoded, fraction).
        (sign, encoded, fraction))
      (smtfp_word_round_fields mode sign sig exp_in shape :
        'w word # 't word)) =
  (smtfp_word_round mode sign sig exp_in shape :
    ('t,'w) smtfp)
Proof
  Cases_on `smtfp_word_round_fields mode sign sig exp_in shape :
    'w word # 't word` >>
  simp [smtfloatWordRoundTheory.smtfp_word_round_def,
    LET_THM]
QED

Theorem smtfp_word_fma_nan_addend:
  smtfp_word_fma mode sx (ex : 'w word) (fx : 't word)
    sy ey fy sz UINT_MAXw 1w
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  (smtfp_nan : ('t,'w) smtfp)
Proof
  simp [smtfp_word_fma_def, smtfp_word_fma_fields_def,
    smtfloatTheory.smtfp_nan_pattern_def,
    smtfloatTheory.smtfp_bits_nan, LET_THM]
QED

Theorem smtfp_word_fma_nan_addend_max:
  smtfp_word_fma mode sx (ex : 'w word) (fx : 't word)
    sy ey fy sz UINT_MAXw UINT_MAXw
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  (smtfp_nan : ('t,'w) smtfp)
Proof
  simp [smtfp_word_fma_def, smtfp_word_fma_fields_def,
    smtfloatTheory.smtfp_nan_pattern_def,
    smtfloatTheory.smtfp_bits_nan,
    wordsTheory.word_T_not_zero, LET_THM]
QED

Theorem smtfp_word_fma_inf_zero:
  smtfp_word_fma mode sx (UINT_MAXw : 'w word) (0w : 't word)
    sy 0w 0w sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  (smtfp_nan : ('t,'w) smtfp)
Proof
  simp [smtfp_word_fma_def, smtfp_word_fma_fields_def,
    smtfloatTheory.smtfp_nan_pattern_def,
    smtfloatTheory.smtfp_bits_nan, LET_THM] >>
  Cases_on `ez = UINT_MAXw` >> simp []
QED

Theorem smtfp_fma_infinite_bits:
  (SmtFp (if (sign : word1) = 0w then
     float_plus_infinity (:'t # 'w)
   else float_minus_infinity (:'t # 'w)) : ('t,'w) smtfp) =
  smtfp_bits sign UINT_MAXw 0w
Proof
  wordsLib.Cases_on_word_value `sign` >>
  simp [smtfloatTheory.smtfp_bits_pinf,
    smtfloatTheory.smtfp_bits_ninf,
    smtfloatTheory.smtfp_pinf_def,
    smtfloatTheory.smtfp_ninf_def,
    smtfloatTheory.canon_def]
QED

Theorem smtfp_word_fma_nan_exact:
  smtfp_nan_pattern (ex : 'w word) (fx : 't word) \/
  smtfp_nan_pattern (ey : 'w word) (fy : 't word) \/
  smtfp_nan_pattern (ez : 'w word) (fz : 't word) ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  strip_tac >>
  `float_is_nan (smtfp_rep (smtfp_bits sx ex fx)) \/
   float_is_nan (smtfp_rep (smtfp_bits sy ey fy)) \/
   float_is_nan (smtfp_rep (smtfp_bits sz ez fz))` by
    asm_simp_tac bool_ss
      [GSYM smtfloatTheory.smtfp_is_nan_def,
       smtfloatTheory.smtfp_is_nan_bits] >>
  `smtfp_fma mode (smtfp_bits sx ex fx)
     (smtfp_bits sy ey fy) (smtfp_bits sz ez fz) =
   (smtfp_nan : ('t,'w) smtfp)` by
    (asm_simp_tac bool_ss
      [smtfloatTheory.smtfp_fma_def,
       smtfloatTheory.smtfp_nan_def,
       smt_float_fma_nan_canon,
       smtfloatTheory.canon_def,
       smtfloatTheory.float_canon_qnan_is_nan]) >>
  asm_rewrite_tac [] >>
  asm_simp_tac (srw_ss()) [smtfp_word_fma_def,
    smtfp_word_fma_fields_def,
    smtfloatTheory.smtfp_bits_nan, LET_THM]
QED

Theorem smtfp_fma_max_exponent_nonzero[local]:
  (UINT_MAXw : 'w word) <> 0w
Proof
  `0 < dimindex (:'w)` by
    simp [wordsTheory.DIMINDEX_GT_0] >>
  `((UINT_MAXw : 'w word) ' 0)` by
    (MATCH_MP_TAC wordsTheory.word_T >>
     asm_rewrite_tac []) >>
  `~((0w : 'w word) ' 0)` by
    (MATCH_MP_TAC wordsTheory.word_0 >>
     asm_rewrite_tac []) >>
  metis_tac []
QED

Theorem smtfp_word_fma_invalid_exact:
  (((ex : 'w word) = UINT_MAXw \/
    (ey : 'w word) = UINT_MAXw) /\
   (((ex : 'w word) = 0w /\ (fx : 't word) = 0w) \/
    ((ey : 'w word) = 0w /\ (fy : 't word) = 0w))) \/
  ((ez : 'w word) = UINT_MAXw /\
   ((ex : 'w word) = UINT_MAXw \/
    (ey : 'w word) = UINT_MAXw) /\
   ((sx : word1) ?? (sy : word1)) <> (sz : word1)) ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  disch_tac >>
  Cases_on `smtfp_nan_pattern (ex : 'w word) (fx : 't word) \/
    smtfp_nan_pattern (ey : 'w word) (fy : 't word) \/
    smtfp_nan_pattern (ez : 'w word) (fz : 't word)`
  >- metis_tac [smtfp_word_fma_nan_exact] >>
  `~smtfp_nan_pattern ex fx /\
   ~smtfp_nan_pattern ey fy /\
   ~smtfp_nan_pattern ez fz` by fs [] >>
  `smtfp_rep (smtfp_bits sx ex fx) =
     (<|Sign := sx; Exponent := ex; Significand := fx|> :
       ('t,'w) float) /\
   smtfp_rep (smtfp_bits sy ey fy) =
     (<|Sign := sy; Exponent := ey; Significand := fy|> :
       ('t,'w) float) /\
   smtfp_rep (smtfp_bits sz ez fz) =
     (<|Sign := sz; Exponent := ez; Significand := fz|> :
       ('t,'w) float)` by
    (MATCH_MP_TAC smtfp_fma_non_nan_reps >>
     asm_rewrite_tac []) >>
  `((ex : 'w word) = UINT_MAXw ==> (fx : 't word) = 0w) /\
   ((ey : 'w word) = UINT_MAXw ==> (fy : 't word) = 0w) /\
   ((ez : 'w word) = UINT_MAXw ==> (fz : 't word) = 0w)` by
    fs [smtfloatTheory.smtfp_nan_pattern_def] >>
  `float_is_infinite
     (<|Sign := sx; Exponent := ex; Significand := fx|> :
       ('t,'w) float) /\
   float_is_zero
     (<|Sign := sy; Exponent := ey; Significand := fy|> :
       ('t,'w) float) \/
   float_is_zero
     (<|Sign := sx; Exponent := ex; Significand := fx|> :
       ('t,'w) float) /\
   float_is_infinite
     (<|Sign := sy; Exponent := ey; Significand := fy|> :
       ('t,'w) float) \/
   float_is_infinite
     (<|Sign := sz; Exponent := ez; Significand := fz|> :
       ('t,'w) float) /\
     (float_is_infinite
       (<|Sign := sx; Exponent := ex; Significand := fx|> :
         ('t,'w) float) \/
      float_is_infinite
       (<|Sign := sy; Exponent := ey; Significand := fy|> :
         ('t,'w) float)) /\
     ((sx : word1) ?? (sy : word1)) <> (sz : word1)` by
    (fs [smtfloatTheory.smtfp_nan_pattern_def,
      cj 3 binary_ieeeTheory.float_tests,
      cj 6 binary_ieeeTheory.float_tests,
      GSYM wordsTheory.WORD_NEG_1] >>
     metis_tac [smtfp_fma_max_exponent_nonzero,
       wordsTheory.WORD_NEG_1]) >>
  `canon (smt_float_fma mode
     (smtfp_rep (smtfp_bits sx ex fx))
     (smtfp_rep (smtfp_bits sy ey fy))
     (smtfp_rep (smtfp_bits sz ez fz))) =
   (float_canon_qnan : ('t,'w) float)` by
    (asm_rewrite_tac [] >>
     MATCH_MP_TAC smt_float_fma_invalid_canon >>
     asm_simp_tac (srw_ss()) []) >>
  `smtfp_fma mode (smtfp_bits sx ex fx)
     (smtfp_bits sy ey fy) (smtfp_bits sz ez fz) =
   (smtfp_nan : ('t,'w) smtfp)` by
    (asm_simp_tac bool_ss
      [smtfloatTheory.smtfp_fma_def,
       smtfloatTheory.smtfp_nan_def,
       smtfloatTheory.canon_def,
       smtfloatTheory.float_canon_qnan_is_nan]) >>
  asm_rewrite_tac [] >>
  asm_simp_tac (srw_ss()) [smtfp_word_fma_def,
    smtfp_word_fma_fields_def,
    smtfloatTheory.smtfp_bits_nan, LET_THM]
QED

Theorem smtfp_word_fma_zinfinite_exact:
  ~smtfp_nan_pattern (ex : 'w word) (fx : 't word) /\
  ~smtfp_nan_pattern (ey : 'w word) (fy : 't word) /\
  ~smtfp_nan_pattern (ez : 'w word) (fz : 't word) /\
  (ez : 'w word) = UINT_MAXw /\ (fz : 't word) = 0w /\
  ~(((ex : 'w word) = UINT_MAXw \/
     (ey : 'w word) = UINT_MAXw) /\
    (((ex : 'w word) = 0w /\ (fx : 't word) = 0w) \/
     ((ey : 'w word) = 0w /\ (fy : 't word) = 0w))) /\
  ~(((ex : 'w word) = UINT_MAXw \/
     (ey : 'w word) = UINT_MAXw) /\
    ((sx : word1) ?? (sy : word1)) <> (sz : word1)) ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  strip_tac >>
  `smtfp_rep (smtfp_bits sx ex fx) =
     (<|Sign := sx; Exponent := ex; Significand := fx|> :
       ('t,'w) float) /\
   smtfp_rep (smtfp_bits sy ey fy) =
     (<|Sign := sy; Exponent := ey; Significand := fy|> :
       ('t,'w) float) /\
   smtfp_rep (smtfp_bits sz ez fz) =
     (<|Sign := sz; Exponent := ez; Significand := fz|> :
       ('t,'w) float)` by
    (MATCH_MP_TAC smtfp_fma_non_nan_reps >>
     asm_rewrite_tac []) >>
  `canon (smt_float_fma mode
     (smtfp_rep (smtfp_bits sx ex fx))
     (smtfp_rep (smtfp_bits sy ey fy))
     (smtfp_rep (smtfp_bits sz ez fz))) =
   (if (sz : word1) = 0w then
      float_plus_infinity (:'t # 'w)
    else float_minus_infinity (:'t # 'w))` by
    (asm_rewrite_tac [GSYM wordsTheory.WORD_NEG_1] >>
     MATCH_MP_TAC
       (SIMP_RULE (srw_ss()) []
         (Q.INST
           [`x` |->
              `<|Sign := sx; Exponent := ex; Significand := fx|> :
                ('t,'w) float`,
            `y` |->
              `<|Sign := sy; Exponent := ey; Significand := fy|> :
                ('t,'w) float`,
            `z` |->
              `<|Sign := sz; Exponent := UINT_MAXw;
                 Significand := 0w|> : ('t,'w) float`]
           smt_float_fma_zinfinite_canon)) >>
     fs [smtfloatTheory.smtfp_nan_pattern_def,
       smtfloatTheory.float_bits_is_nan,
       binary_ieeeTheory.float_is_zero,
       cj 3 binary_ieeeTheory.float_tests]) >>
  `smtfp_fma mode (smtfp_bits sx ex fx)
     (smtfp_bits sy ey fy) (smtfp_bits sz ez fz) =
   smtfp_bits sz UINT_MAXw 0w` by
    (asm_simp_tac bool_ss [smtfloatTheory.smtfp_fma_def,
      smtfp_fma_infinite_bits]) >>
  asm_rewrite_tac [] >>
  asm_simp_tac (srw_ss()) [smtfp_word_fma_def,
    smtfp_word_fma_fields_def,
    smtfloatTheory.smtfp_nan_pattern_def, LET_THM]
QED

Theorem smtfp_word_fma_product_infinite_exact:
  ~smtfp_nan_pattern (ex : 'w word) (fx : 't word) /\
  ~smtfp_nan_pattern (ey : 'w word) (fy : 't word) /\
  ~smtfp_nan_pattern (ez : 'w word) (fz : 't word) /\
  (ez : 'w word) <> UINT_MAXw /\
  ((ex : 'w word) = UINT_MAXw \/
   (ey : 'w word) = UINT_MAXw) /\
  ~(((ex : 'w word) = UINT_MAXw \/
     (ey : 'w word) = UINT_MAXw) /\
    (((ex : 'w word) = 0w /\ (fx : 't word) = 0w) \/
     ((ey : 'w word) = 0w /\ (fy : 't word) = 0w))) ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  strip_tac >>
  `smtfp_rep (smtfp_bits sx ex fx) =
     (<|Sign := sx; Exponent := ex; Significand := fx|> :
       ('t,'w) float) /\
   smtfp_rep (smtfp_bits sy ey fy) =
     (<|Sign := sy; Exponent := ey; Significand := fy|> :
       ('t,'w) float) /\
   smtfp_rep (smtfp_bits sz ez fz) =
     (<|Sign := sz; Exponent := ez; Significand := fz|> :
       ('t,'w) float)` by
    (MATCH_MP_TAC smtfp_fma_non_nan_reps >>
     asm_rewrite_tac []) >>
  `canon (smt_float_fma mode
     (smtfp_rep (smtfp_bits sx ex fx))
     (smtfp_rep (smtfp_bits sy ey fy))
     (smtfp_rep (smtfp_bits sz ez fz))) =
   (if ((sx : word1) ?? (sy : word1)) = 0w then
      float_plus_infinity (:'t # 'w)
    else float_minus_infinity (:'t # 'w))` by
    (asm_rewrite_tac [] >>
     MATCH_MP_TAC
       (SIMP_RULE (srw_ss()) []
         (Q.INST
           [`x` |->
              `<|Sign := sx; Exponent := ex; Significand := fx|> :
                ('t,'w) float`,
            `y` |->
              `<|Sign := sy; Exponent := ey; Significand := fy|> :
                ('t,'w) float`,
            `z` |->
              `<|Sign := sz; Exponent := ez; Significand := fz|> :
                ('t,'w) float`]
           smt_float_fma_product_infinite_canon)) >>
     fs [smtfloatTheory.smtfp_nan_pattern_def,
       smtfloatTheory.float_bits_is_nan,
       binary_ieeeTheory.float_is_zero,
       cj 3 binary_ieeeTheory.float_tests] >>
     metis_tac [smtfp_fma_max_exponent_nonzero,
       wordsTheory.WORD_NEG_1]) >>
  `smtfp_fma mode (smtfp_bits sx ex fx)
     (smtfp_bits sy ey fy) (smtfp_bits sz ez fz) =
   smtfp_bits ((sx : word1) ?? (sy : word1)) UINT_MAXw 0w` by
    (asm_simp_tac bool_ss [smtfloatTheory.smtfp_fma_def,
      smtfp_fma_infinite_bits]) >>
  `((ex : 'w word) = UINT_MAXw ==>
      (fx : 't word) = 0w /\
      ~(ey = 0w /\ (fy : 't word) = 0w)) /\
   ((ey : 'w word) = UINT_MAXw ==>
      (fy : 't word) = 0w /\
      ~(ex = 0w /\ (fx : 't word) = 0w))` by
    (fs [smtfloatTheory.smtfp_nan_pattern_def] >>
     metis_tac [smtfp_fma_max_exponent_nonzero]) >>
  asm_rewrite_tac [] >>
  asm_simp_tac (srw_ss()) [smtfp_word_fma_def,
    smtfp_word_fma_fields_def,
    smtfloatTheory.smtfp_nan_pattern_def, LET_THM]
QED

Theorem smtfp_fma_cancel_zero_sign:
  (SmtFp (canon (smt_float_round mode (mode = RTN) 0)) :
    ('t,'w) smtfp) =
  smtfp_bits (if mode = RTN then 1w else 0w) 0w 0w
Proof
  rewrite_tac [smtfloatTheory.smtfp_SmtFp_round_zero]
QED

Theorem smtfp_fma_zero_sign_flag:
  (if both_zero /\ (product_sign : word1) = addend_sign then
     product_sign = 1w else mode = RTN) =
  ((if both_zero /\ product_sign = addend_sign then
      addend_sign else if mode = RTN then 1w else 0w) = 1w)
Proof
  Cases_on `both_zero` >>
  Cases_on `(product_sign : word1) = addend_sign` >>
  wordsLib.Cases_on_word_value `product_sign` >>
  wordsLib.Cases_on_word_value `addend_sign` >>
  Cases_on `mode = RTN` >>
  EVAL_TAC >> fs []
QED

Theorem smtfp_fma_sign_bit_identity:
  (if (sign : word1) = 1w then 1w else 0w) = sign
Proof
  wordsLib.Cases_on_word_value `sign` >> EVAL_TAC
QED

Theorem smtfp_fma_zero_sign_word:
  (if (if both_zero then (sign : word1) = 1w
       else mode = RTN) then 1w else 0w) =
  (if both_zero then sign else if mode = RTN then 1w else 0w)
Proof
  Cases_on `both_zero` >>
  asm_simp_tac bool_ss [smtfp_fma_sign_bit_identity] >>
  Cases_on `mode = RTN` >> simp []
QED

Theorem smtfp_fma_finite_exact_zero:
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  float_to_real
    (<|Sign := sx; Exponent := ex; Significand := fx|> :
      ('t,'w) float) *
  float_to_real
    (<|Sign := sy; Exponent := ey; Significand := fy|> :
      ('t,'w) float) +
  float_to_real
    (<|Sign := sz; Exponent := ez; Significand := fz|> :
      ('t,'w) float) = 0 ==>
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz) =
  smtfp_bits
    (if (((ex : 'w word) = 0w /\ (fx : 't word) = 0w) \/
         ((ey : 'w word) = 0w /\ (fy : 't word) = 0w)) /\
        (ez : 'w word) = 0w /\ (fz : 't word) = 0w /\
        ((sx : word1) ?? (sy : word1) = (sz : word1))
     then sz else if mode = RTN then 1w else 0w) 0w 0w
Proof
  strip_tac >>
  `~smtfp_nan_pattern ex fx /\
   ~smtfp_nan_pattern ey fy /\
   ~smtfp_nan_pattern ez fz` by
    fs [smtfloatTheory.smtfp_nan_pattern_def] >>
  mp_tac (Q.INST [`ex` |-> `ex : 'w word`,
    `fx` |-> `fx : 't word`,
    `ey` |-> `ey : 'w word`,
    `fy` |-> `fy : 't word`,
    `ez` |-> `ez : 'w word`,
    `fz` |-> `fz : 't word`]
    smtfp_fma_finite_fields) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM] >>
  disch_then (fn th => once_rewrite_tac [th]) >>
  asm_rewrite_tac [realTheory.REAL_ADD_RID,
    realTheory.REAL_LT_REFL] >>
  asm_simp_tac bool_ss [smtfp_fma_zero_flags,
    smtfp_fma_zero_sign_flag,
    smtfloatTheory.smtfp_SmtFp_round_zero,
    smtfp_fma_sign_bit_identity,
    smtfp_fma_zero_sign_word,
    smtfloatTheory.smtfp_nan_pattern_def,
    CONJ_ASSOC]
QED

Theorem smtfp_word_fma_both_zero_exact:
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  ((ex = 0w /\ (fx : 't word) = 0w) \/
   (ey = 0w /\ (fy : 't word) = 0w)) /\
  ez = 0w /\ (fz : 't word) = 0w ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  strip_tac >>
  `~smtfp_nan_pattern ex fx /\
   ~smtfp_nan_pattern ey fy /\
   ~smtfp_nan_pattern ez fz` by
    fs [smtfloatTheory.smtfp_nan_pattern_def] >>
  `float_to_real
    (<|Sign := sx; Exponent := ex; Significand := fx|> :
      ('t,'w) float) *
   float_to_real
    (<|Sign := sy; Exponent := ey; Significand := fy|> :
      ('t,'w) float) = 0 /\
   float_to_real
    (<|Sign := sz; Exponent := ez; Significand := fz|> :
      ('t,'w) float) = 0` by
    metis_tac [smtfp_fma_zero_flags] >>
  asm_simp_tac bool_ss
    [smtfp_word_fma_def, smtfp_word_fma_fields_def,
     smtfp_fma_finite_fields, LET_THM,
     smtfloatTheory.smtfp_SmtFp_round_zero] >>
  fs [LET_THM, realTheory.REAL_MUL_RZERO,
    realTheory.REAL_ADD_LID, realTheory.REAL_ADD_RID] >>
  rewrite_tac [smtfloatTheory.smtfp_SmtFp_round_zero] >>
  Cases_on `(sx : word1) ?? sy = sz` >>
  asm_simp_tac bool_ss [] >>
  wordsLib.Cases_on_word_value `sz` >> EVAL_TAC
QED

Theorem smtfp_fma_three_finite_core:
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  ~(ex = 0w /\ (fx : 't word) = 0w) /\
  ~(ey = 0w /\ (fy : 't word) = 0w) /\
  ~(ez = 0w /\ (fz : 't word) = 0w) ==>
  ~(smtfp_nan_pattern ex fx \/
    smtfp_nan_pattern ey fy \/
    smtfp_nan_pattern ez fz) /\
  ~(((ex = UINT_MAXw \/ ey = UINT_MAXw) /\
      ((ex = 0w /\ fx = 0w) \/
       (ey = 0w /\ fy = 0w))) \/
    (ez = UINT_MAXw /\
      (ex = UINT_MAXw \/ ey = UINT_MAXw) /\
      ((sx : word1) ?? sy <> sz))) /\
  ~(((ex = 0w /\ fx = 0w) \/
     (ey = 0w /\ fy = 0w)) /\
    (ez = 0w /\ fz = 0w)) /\
  (if (ex = 0w /\ fx = 0w) \/
      (ey = 0w /\ fy = 0w)
   then (expz : 'c word) else expx + expy) = expx + expy /\
  (if ez = 0w /\ fz = 0w then expx + expy
   else (expz : 'c word)) = expz
Proof
  strip_tac >>
  fs [smtfloatTheory.smtfp_nan_pattern_def] >>
  metis_tac []
QED

Theorem smtfp_fma_ordered_zero_magnitude:
  0 < t /\ dimindex (:'a) = 2 * t + 7 /\
  w2n (high : 'a word) < 2 ** (2 * t + 5) /\
  w2n (data : 'a word) < 2 ** (2 * t + 5) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  (sticky ==> 2 ** (2 * t + 3) <= w2n high) /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, sticky) /\
  (scale : real) <> 0 /\
  (exact : real) =
    (if (sign : word1) = 0w then
       (if subtract then
          &(w2n high) - &(w2n data) / &(2 ** w2n amount)
        else &(w2n high) + &(w2n data) / &(2 ** w2n amount)) *
       scale
     else -((if subtract then
          &(w2n high) - &(w2n data) / &(2 ** w2n amount)
        else &(w2n high) + &(w2n data) / &(2 ** w2n amount)) *
       scale)) ==>
  let odd_sum =
    smtfp_word_odd_addsub subtract high quotient sticky in
  let magnitude = if odd_sum < 0w then -odd_sum else odd_sum in
    (exact = 0 <=> magnitude = 0w)
Proof
  strip_tac >>
  mp_tac (Q.INST [`t` |-> `t`,
    `high` |-> `high : 'a word`,
    `data` |-> `data : 'a word`,
    `amount` |-> `amount : 'c word`,
    `quotient` |-> `quotient : 'a word`,
    `sticky` |-> `sticky`,
    `subtract` |-> `subtract`]
    smtfp_word_fma_aligned_any) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM] >>
  disch_tac >>
  Cases_on `(sign : word1) = 0w` >>
  fs [realTheory.REAL_ENTIRE]
QED

Theorem smtfp_fma_finite_round_to_native:
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  (exact : real) =
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) *
    float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) +
    float_to_real
      (<|Sign := sz; Exponent := ez; Significand := fz|> :
        ('t,'w) float) /\
  exact <> 0 /\
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
    (SmtFp (canon (smt_float_round mode (exact < 0) exact)) :
      ('t,'w) smtfp) ==>
  smtfp_word_round mode sign sig exp_in shape =
    smtfp_fma mode (smtfp_bits sx ex fx)
      (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  strip_tac >>
  mp_tac (Q.INST [`exact` |-> `exact : real`,
    `ex` |-> `ex : 'w word`,
    `fx` |-> `fx : 't word`,
    `ey` |-> `ey : 'w word`,
    `fy` |-> `fy : 't word`,
    `ez` |-> `ez : 'w word`,
    `fz` |-> `fz : 't word`]
    smtfp_fma_finite_nonzero_result) >>
  asm_rewrite_tac [] >>
  metis_tac []
QED

Theorem smtfp_fma_three_unpacked_bounds:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  2 * words$INT_MAX (:'w) +
    2 * dimindex (:'t) + 1 <= words$INT_MIN (:'c) /\
  words$INT_MAX (:'w) + 3 * dimindex (:'t) + 4 <=
    words$INT_MIN (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  ~(ex = 0w /\ (fx : 't word) = 0w) /\
  ~(ey = 0w /\ (fy : 't word) = 0w) /\
  ~(ez = 0w /\ (fz : 't word) = 0w) ==>
  let sigx = FST (smtfp_word_unpack ex fx :
    'm word # 'c word) in
  let sigy = FST (smtfp_word_unpack ey fy :
    'm word # 'c word) in
  let sigz = FST (smtfp_word_unpack ez fz :
    'm word # 'c word) in
  let expx = SND (smtfp_word_unpack ex fx :
    'm word # 'c word) in
  let expy = SND (smtfp_word_unpack ey fy :
    'm word # 'c word) in
  let expz = SND (smtfp_word_unpack ez fz :
    'm word # 'c word) in
  let product = smtfp_word_multiply
    (w2w sigx : 'p word) (w2w sigy) in
  let product_mag = (w2w product : 'a word) << 3 in
  let addend_mag = (w2w sigz : 'a word) <<
    (dimindex (:'t) + 3) in
    2 ** (2 * dimindex (:'t) + 3) <= w2n product_mag /\
    w2n product_mag < 2 ** (2 * dimindex (:'t) + 5) /\
    2 ** (2 * dimindex (:'t) + 3) <= w2n addend_mag /\
    w2n addend_mag < 2 ** (2 * dimindex (:'t) + 4) /\
    w2n product_mag MOD 8 = 0 /\
    w2n addend_mag MOD 8 = 0 /\
    ?ax bx ay by az bz.
      w2i expx = &ax - &bx /\
      w2i expy = &ay - &by /\
      w2i expz = &az - &bz /\
      ax <= 2 * words$INT_MAX (:'w) /\
      ay <= 2 * words$INT_MAX (:'w) /\
      az <= 2 * words$INT_MAX (:'w) /\
      words$INT_MAX (:'w) <= bx /\
      words$INT_MAX (:'w) <= by /\
      words$INT_MAX (:'w) <= bz /\
      bx <= words$INT_MAX (:'w) + dimindex (:'t) /\
      by <= words$INT_MAX (:'w) + dimindex (:'t) /\
      bz <= words$INT_MAX (:'w) + dimindex (:'t) /\
      float_to_real
        (<|Sign := sx; Exponent := ex; Significand := fx|> :
          ('t,'w) float) *
      float_to_real
        (<|Sign := sy; Exponent := ey; Significand := fy|> :
          ('t,'w) float) +
      float_to_real
        (<|Sign := sz; Exponent := ez; Significand := fz|> :
          ('t,'w) float) =
        (if ((sx : word1) ?? (sy : word1)) = 0w then
           &(w2n product_mag) * 2 pow (ax + ay) /
             2 pow (bx + by + 2 * dimindex (:'t) + 3)
         else -(&(w2n product_mag) * 2 pow (ax + ay) /
           2 pow (bx + by + 2 * dimindex (:'t) + 3))) +
        (if (sz : word1) = 0w then
           &(w2n addend_mag) * 2 pow az /
             2 pow (bz + 2 * dimindex (:'t) + 3)
         else -(&(w2n addend_mag) * 2 pow az /
           2 pow (bz + 2 * dimindex (:'t) + 3)))
Proof
  strip_tac >>
  `words$INT_MAX (:'w) + dimindex (:'t) <=
     words$INT_MAX (:'c)` by
    (mp_tac (Q.INST
       [`B` |-> `words$INT_MAX (:'w)`,
        `t` |-> `dimindex (:'t)`]
       smtfp_fma_width_consequences) >>
     impl_tac >- (asm_rewrite_tac []) >>
     metis_tac []) >>
  mp_tac (Q.INST
    [`sigx` |-> `FST (smtfp_word_unpack ex fx :
       'm word # 'c word)`,
     `expx` |-> `SND (smtfp_word_unpack ex fx :
       'm word # 'c word)`,
     `sigy` |-> `FST (smtfp_word_unpack ey fy :
       'm word # 'c word)`,
     `expy` |-> `SND (smtfp_word_unpack ey fy :
       'm word # 'c word)`,
     `sigz` |-> `FST (smtfp_word_unpack ez fz :
       'm word # 'c word)`,
     `expz` |-> `SND (smtfp_word_unpack ez fz :
       'm word # 'c word)`]
    smtfp_fma_three_working_exact) >>
  impl_tac >-
    asm_rewrite_tac [pairTheory.PAIR] >>
  simp_tac bool_ss [LET_THM] >>
  metis_tac []
QED

Theorem smtfp_fma_ordered_scale_from_case[local]:
  (if choose_product then (az : num) + bp + gap = ap + bz
   else ap + bz + gap = az + bp) ==>
  (if choose_product then az else ap) +
  (if choose_product then bp else bz) + gap =
  (if choose_product then ap else az) +
  (if choose_product then bz else bp)
Proof
  Cases_on `choose_product` >> simp []
QED

Theorem smtfp_fma_ordered_high_repr[local]:
  w2i (ep : 'c word) = &(ax + ay) - &(bx + by) /\
  w2i (expz : 'c word) = &az - &bz /\
  high_exp = (if choose_product then ep else expz) /\
  a_high = (if choose_product then ax + ay else az) /\
  b_high = (if choose_product then bx + by else bz) ==>
  w2i (high_exp : 'c word) = &a_high - &b_high
Proof
  Cases_on `choose_product` >> simp []
QED

Theorem smtfp_fma_pow2_upper_widen[local]:
  n < 2 ** (k + 4) ==> n < 2 ** (k + 5)
Proof
  strip_tac >>
  `0 < 2 ** (k + 4)` by simp [] >>
  `2 ** (k + 5) = 2 * 2 ** (k + 4)` by
    (`k + 5 = 1 + (k + 4)` by decide_tac >>
     asm_rewrite_tac [arithmeticTheory.EXP_ADD] >> simp []) >>
  decide_tac
QED

Theorem smtfp_word_fma_three_finite_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  B = words$INT_MAX (:'w) /\
  2 * B + 2 * dimindex (:'t) + 1 <=
    words$INT_MIN (:'c) /\
  B + 3 * dimindex (:'t) + 4 <=
    words$INT_MIN (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  ~(ex = 0w /\ (fx : 't word) = 0w) /\
  ~(ey = 0w /\ (fy : 't word) = 0w) /\
  ~(ez = 0w /\ (fz : 't word) = 0w) ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  strip_tac >>
  `0 < B /\ 0 < dimindex (:'t) /\
   B + dimindex (:'t) <= words$INT_MAX (:'c) /\
   2 * (B + dimindex (:'t)) <= words$INT_MIN (:'c) /\
   4 * B + 2 * dimindex (:'t) < dimword (:'c) /\
   dimindex (:'a) <= dimword (:'c) /\
   B < words$INT_MIN (:'c) /\
   2 * B <= words$INT_MAX (:'c) /\
   dimindex (:'t) + 3 < dimword (:'c) /\
   integer_word$INT_MIN (:'c) <=
     -(&(B + 3 * dimindex (:'t) + 4)) /\
   &(2 * B + 2) <= integer_word$INT_MAX (:'c) /\
   integer_word$INT_MIN (:'c) <=
     -(&(2 * B + 2 * dimindex (:'t) + 1))` by
    (mp_tac (Q.INST [`B` |-> `B`,
       `t` |-> `dimindex (:'t)`]
       smtfp_fma_width_consequences) >>
     impl_tac >- (asm_rewrite_tac []) >>
     metis_tac []) >>
  mp_tac (Q.INST
    [`ex` |-> `ex : 'w word`,
     `fx` |-> `fx : 't word`,
     `ey` |-> `ey : 'w word`,
     `fy` |-> `fy : 't word`,
     `ez` |-> `ez : 'w word`,
     `fz` |-> `fz : 't word`]
    smtfp_fma_three_unpacked_bounds) >>
  impl_tac >- (asm_rewrite_tac [] >> metis_tac []) >>
  simp_tac bool_ss [LET_THM] >>
  disch_then STRIP_ASSUME_TAC >>
  mp_tac (Q.INST
    [`B` |-> `B`, `t` |-> `dimindex (:'t)`,
     `expx` |-> `SND (smtfp_word_unpack (ex : 'w word) (fx : 't word) :
       'm word # 'c word)`,
     `expy` |-> `SND (smtfp_word_unpack (ey : 'w word) (fy : 't word) :
       'm word # 'c word)`,
     `expz` |-> `SND (smtfp_word_unpack (ez : 'w word) (fz : 't word) :
       'm word # 'c word)`,
     `ep` |-> `SND (smtfp_word_unpack (ex : 'w word) (fx : 't word) :
       'm word # 'c word) +
       SND (smtfp_word_unpack (ey : 'w word) (fy : 't word) :
       'm word # 'c word)`,
     `high_exp` |->
       `if SND (smtfp_word_unpack (ez : 'w word) (fz : 't word) :
          'm word # 'c word) <=
          SND (smtfp_word_unpack (ex : 'w word) (fx : 't word) :
          'm word # 'c word) +
          SND (smtfp_word_unpack (ey : 'w word) (fy : 't word) :
          'm word # 'c word)
        then SND (smtfp_word_unpack (ex : 'w word) (fx : 't word) :
          'm word # 'c word) +
          SND (smtfp_word_unpack (ey : 'w word) (fy : 't word) :
          'm word # 'c word)
        else SND (smtfp_word_unpack (ez : 'w word) (fz : 't word) :
          'm word # 'c word)`,
     `low_exp` |->
       `if SND (smtfp_word_unpack (ez : 'w word) (fz : 't word) :
          'm word # 'c word) <=
          SND (smtfp_word_unpack (ex : 'w word) (fx : 't word) :
          'm word # 'c word) +
          SND (smtfp_word_unpack (ey : 'w word) (fy : 't word) :
          'm word # 'c word)
        then SND (smtfp_word_unpack (ez : 'w word) (fz : 't word) :
          'm word # 'c word)
        else SND (smtfp_word_unpack (ex : 'w word) (fx : 't word) :
          'm word # 'c word) +
          SND (smtfp_word_unpack (ey : 'w word) (fy : 't word) :
          'm word # 'c word)`]
    smtfp_fma_three_exponent_order) >>
  impl_tac >-
    (asm_rewrite_tac [] >>
     rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => REFL_TAC (asl, gl))) >>
  disch_then STRIP_ASSUME_TAC >>
  Cases_on `smtfp_word_unpack (ex : 'w word) (fx : 't word) :
    'm word # 'c word` >>
  Cases_on `smtfp_word_unpack (ey : 'w word) (fy : 't word) :
    'm word # 'c word` >>
  Cases_on `smtfp_word_unpack (ez : 'w word) (fz : 't word) :
    'm word # 'c word` >>
  rename1 `smtfp_word_unpack ex fx = (sigx, expx)` >>
  rename1 `smtfp_word_unpack ey fy = (sigy, expy)` >>
  rename1 `smtfp_word_unpack ez fz = (sigz, expz)` >>
  asm_simp_tac std_ss [smtfp_word_fma_def,
    smtfp_word_fma_fields_def,
    smtfloatTheory.smtfp_nan_pattern_def, LET_THM] >>
  full_simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >>
  qabbrev_tac `product_mag =
    (w2w (smtfp_word_multiply
      (w2w (sigx : 'm word) : 'p word)
      (w2w (sigy : 'm word))) : 'a word) << 3` >>
  qabbrev_tac `addend_mag =
    (w2w (sigz : 'm word) : 'a word) <<
      (dimindex (:'t) + 3)` >>
  qabbrev_tac `product_high =
    ((expz : 'c word) <= (expx : 'c word) + (expy : 'c word))` >>
  qabbrev_tac `high_word : 'a word =
    if product_high then product_mag else addend_mag` >>
  qabbrev_tac `low_word : 'a word =
    if product_high then addend_mag else product_mag` >>
  qabbrev_tac `high_exp : 'c word =
    if product_high then (expx : 'c word) + expy else expz` >>
  qabbrev_tac `low_exp : 'c word =
    if product_high then expz else (expx : 'c word) + expy` >>
  qabbrev_tac `high_sign : word1 =
    if product_high then sx ?? sy else sz` >>
  qabbrev_tac `low_sign : word1 =
    if product_high then sz else sx ?? sy` >>
  Cases_on `smtfp_word_align_sticky
    (low_word : 'a word) (high_exp - low_exp : 'c word)` >>
  rename1 `smtfp_word_align_sticky low_word
    (high_exp - low_exp) = (quotient, sticky)` >>
  asm_simp_tac std_ss [LET_THM, pairTheory.PAIR] >>
  `w2n (high_word : 'a word) <
      2 ** (2 * dimindex (:'t) + 5) /\
   w2n (low_word : 'a word) <
      2 ** (2 * dimindex (:'t) + 5) /\
   w2n low_word MOD 8 = 0 /\
   ~word_lsb high_word /\
   (sticky ==> 2 ** (2 * dimindex (:'t) + 3) <=
      w2n high_word)` by
    (mp_tac (Q.INST
      [`lower` |-> `2 ** (2 * dimindex (:'t) + 3)`,
       `upper` |-> `2 ** (2 * dimindex (:'t) + 5)`,
       `product_mag` |-> `product_mag : 'a word`,
       `addend_mag` |-> `addend_mag : 'a word`,
       `choose_product` |-> `product_high`,
       `high_word` |-> `high_word : 'a word`,
       `low_word` |-> `low_word : 'a word`]
      smtfp_fma_ordered_magnitude_bounds) >>
     impl_tac >-
       (rpt conj_tac >>
        simp_tac bool_ss [Abbr `high_word`,
          Abbr `low_word`, Abbr `product_mag`,
          Abbr `addend_mag`] >>
        (fn (asl, gl) =>
          case List.find (fn a => aconv a gl) asl of
            SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
          | NONE =>
              (
               (MATCH_MP_TAC smtfp_fma_pow2_upper_widen >>
                (fn (asl', gl') =>
                  case List.find (fn a => aconv a gl') asl' of
                    SOME a => ACCEPT_TAC (ASSUME a) (asl', gl')
                  | NONE => ALL_TAC (asl', gl'))) (asl, gl)))) >>
     disch_then ACCEPT_TAC) >>
  `(if product_high then az else ax + ay) +
   (if product_high then bx + by else bz) +
   w2n ((high_exp : 'c word) - low_exp) =
   (if product_high then ax + ay else az) +
   (if product_high then bz else bx + by)` by
    (irule smtfp_fma_ordered_scale_from_case >>
     asm_simp_tac bool_ss [Abbr `product_high`,
       Abbr `high_exp`, Abbr `low_exp`]) >>
  qabbrev_tac `a_high =
    (if product_high then ax + ay else az)` >>
  qabbrev_tac `b_high =
    (if product_high then bx + by else bz)` >>
  qabbrev_tac `a_low =
    (if product_high then az else ax + ay)` >>
  qabbrev_tac `b_low =
    (if product_high then bz else bx + by)` >>
  `a_low + b_high +
   w2n ((high_exp : 'c word) - low_exp) =
   a_high + b_low` by
    asm_simp_tac bool_ss [Abbr `a_low`, Abbr `b_high`,
      Abbr `a_high`, Abbr `b_low`] >>
  qabbrev_tac `exact =
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) *
    float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) +
    float_to_real
      (<|Sign := sz; Exponent := ez; Significand := fz|> :
        ('t,'w) float)` >>
  `exact =
    (if (high_sign : word1) = 0w then
       &(w2n (high_word : 'a word)) * 2 pow a_high /
         2 pow (b_high + 2 * dimindex (:'t) + 3)
     else -(&(w2n high_word) * 2 pow a_high /
       2 pow (b_high + 2 * dimindex (:'t) + 3))) +
    (if (low_sign : word1) = 0w then
       &(w2n (low_word : 'a word)) * 2 pow a_low /
         2 pow (b_low + 2 * dimindex (:'t) + 3)
     else -(&(w2n low_word) * 2 pow a_low /
       2 pow (b_low + 2 * dimindex (:'t) + 3)))` by
    (Cases_on `product_high` >>
     asm_simp_tac bool_ss
       [Abbr `exact`, Abbr `a_high`, Abbr `b_high`,
        Abbr `a_low`, Abbr `b_low`,
        Abbr `high_word`, Abbr `low_word`,
        Abbr `high_sign`, Abbr `low_sign`,
        Abbr `product_mag`, Abbr `addend_mag`] >>
     metis_tac [realTheory.REAL_ADD_COMM]) >>
  qabbrev_tac `odd_sum : 'a word =
    smtfp_word_odd_addsub (high_sign <> low_sign)
      high_word quotient sticky` >>
  qabbrev_tac `negative = (odd_sum < 0w)` >>
  qabbrev_tac `mag_word : 'a word =
    if negative then -odd_sum else odd_sum` >>
  qabbrev_tac `aligned : real =
    if high_sign = low_sign then
      &(w2n (high_word : 'a word)) +
        &(w2n (low_word : 'a word)) /
          2 pow w2n ((high_exp : 'c word) - low_exp)
    else &(w2n high_word) - &(w2n low_word) /
      2 pow w2n ((high_exp : 'c word) - low_exp)` >>
  qabbrev_tac `r_value : real =
    if negative then -aligned else aligned` >>
  qabbrev_tac `result_sign : word1 =
    high_sign ?? (if negative then 1w else 0w)` >>
  (fn g => mp_tac (Q.INST
    [`t` |-> `dimindex (:'t)`,
     `high_word` |-> `high_word : 'a word`,
     `data` |-> `low_word : 'a word`,
     `amount` |-> `(high_exp : 'c word) - low_exp`,
     `quotient` |-> `quotient : 'a word`,
     `sticky` |-> `sticky : bool`,
     `a_low` |-> `a_low : num`,
     `b_high` |-> `b_high : num`,
     `a_high` |-> `a_high : num`,
     `b_low` |-> `b_low : num`,
     `k` |-> `2 * dimindex (:'t) + 3`,
     `exact` |-> `exact : real`,
     `high_sign` |-> `high_sign : word1`,
     `low_sign` |-> `low_sign : word1`,
     `odd_sum` |-> `odd_sum : 'a word`,
     `negative` |-> `negative : bool`,
     `mag_word` |-> `mag_word : 'a word`,
     `aligned` |-> `aligned : real`,
     `r` |-> `r_value : real`,
     `sign` |-> `result_sign : word1`]
    smtfp_word_fma_aligned_real_nonzero) g) >>
  impl_tac >-
    (rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE =>
           (simp_tac bool_ss
             [Abbr `odd_sum`, Abbr `negative`,
              Abbr `mag_word`, Abbr `aligned`,
              Abbr `r_value`, Abbr `result_sign`,
              arithmeticTheory.ADD_ASSOC] >>
            (fn (asl', gl') =>
              case List.find (fn a => aconv a gl') asl' of
                SOME a => ACCEPT_TAC (ASSUME a) (asl', gl')
              | NONE =>
                  ALL_TAC (asl', gl'))) (asl, gl))) >>
  disch_then STRIP_ASSUME_TAC >>
  qabbrev_tac `lz : 'c word =
    smtfp_word_leading_zeros (mag_word : 'a word)` >>
  qabbrev_tac `normalised : 'a word =
    smtfp_word_lsl_bv (mag_word : 'a word) lz` >>
  qabbrev_tac `sig : 's word =
    smtfp_word_fit (normalised : 'a word)` >>
  qabbrev_tac `exp_in : 'c word =
    (high_exp : 'c word) + 2w - lz` >>
  Cases_on `(mag_word : 'a word) = 0w`
  >- (`exact = 0` by metis_tac [] >>
      `~((ex = 0w /\ fx = 0w) \/
         (ey = 0w /\ fy = 0w))` by metis_tac [] >>
      (fn g => mp_tac (Q.INST
        [`ex` |-> `ex : 'w word`,
         `fx` |-> `fx : 't word`,
         `ey` |-> `ey : 'w word`,
         `fy` |-> `fy : 't word`,
         `ez` |-> `ez : 'w word`,
         `fz` |-> `fz : 't word`]
        smtfp_fma_finite_exact_zero) g) >>
      impl_tac >-
        (asm_simp_tac bool_ss [Abbr `exact`]) >>
      asm_simp_tac std_ss [LET_THM, pairTheory.PAIR]) >>
  `exact <> 0` by metis_tac [] >>
  `w2n (lz : 'c word) <= 2 * dimindex (:'t) + 6` by
    (simp_tac bool_ss [Abbr `lz`] >>
     MATCH_MP_TAC (Q.INST
       [`t` |-> `dimindex (:'t)`,
        `magnitude` |-> `mag_word : 'a word`]
       smtfp_fma_any_magnitude_lz) >>
     asm_rewrite_tac []) >>
  `w2i (high_exp : 'c word) =
     &a_high - &b_high` by
    (Cases_on `product_high` >>
     asm_simp_tac bool_ss
       [Abbr `high_exp`, Abbr `a_high`,
        Abbr `b_high`]) >>
  `-(&(B + dimindex (:'t))) <=
      w2i (high_exp : 'c word) /\
   w2i high_exp <= &(2 * B)` by
    asm_simp_tac bool_ss
      [Abbr `high_exp`, Abbr `product_high`] >>
  (fn g => mp_tac (Q.INST
    [`B` |-> `B : num`, `t` |-> `dimindex (:'t)`,
     `a` |-> `a_high : num`,
     `b` |-> `b_high : num`,
     `k` |-> `w2n (lz : 'c word)`,
     `high_exp` |-> `high_exp : 'c word`,
     `lz` |-> `lz : 'c word`,
     `exp_in` |-> `exp_in : 'c word`]
    smtfp_fma_ordered_round_nat_capacity) g) >>
  impl_tac >-
    (rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE =>
           (simp_tac bool_ss [Abbr `exp_in`] >>
            (fn (asl', gl') =>
              case List.find (fn a => aconv a gl') asl' of
                SOME a => ACCEPT_TAC (ASSUME a) (asl', gl')
              | NONE =>
                  (REFL_TAC ORELSE
                   ALL_TAC) (asl', gl'))) (asl, gl))) >>
  disch_then STRIP_ASSUME_TAC >>
  (fn g => mp_tac (Q.INST
    [`B` |-> `B : num`,
     `high_word` |-> `high_word : 'a word`,
     `data` |-> `low_word : 'a word`,
     `sticky` |-> `sticky : bool`,
     `amount` |-> `(high_exp : 'c word) - low_exp`,
     `quotient` |-> `quotient : 'a word`,
     `a_low` |-> `a_low : num`,
     `b_high` |-> `b_high : num`,
     `a_high` |-> `a_high : num`,
     `b_low` |-> `b_low : num`,
     `exact` |-> `exact : real`,
     `high_sign` |-> `high_sign : word1`,
     `low_sign` |-> `low_sign : word1`,
     `odd_sum` |-> `odd_sum : 'a word`,
     `negative` |-> `negative : bool`,
     `mag_word` |-> `mag_word : 'a word`,
     `aligned` |-> `aligned : real`,
     `r` |-> `r_value : real`,
     `sign` |-> `result_sign : word1`,
     `lz` |-> `lz : 'c word`,
     `normalised` |-> `normalised : 'a word`,
     `sig` |-> `sig : 's word`,
     `exp_in` |-> `exp_in : 'c word`,
     `high_exp` |-> `high_exp : 'c word`,
     `lz_count` |-> `w2n (lz : 'c word)`,
     `shape` |-> `ARB : 'd word`]
    smtfp_word_fma_ordered_nonzero_exact) g) >>
  impl_tac >-
    (rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE =>
           (simp_tac bool_ss
             [Abbr `odd_sum`, Abbr `negative`,
              Abbr `mag_word`, Abbr `aligned`,
              Abbr `r_value`, Abbr `result_sign`,
              Abbr `lz`, Abbr `normalised`,
              Abbr `sig`, Abbr `exp_in`,
              arithmeticTheory.ADD_ASSOC] >>
            (fn (asl', gl') =>
              case List.find (fn a => aconv a gl') asl' of
                SOME a => ACCEPT_TAC (ASSUME a) (asl', gl')
              | NONE =>
                  (REFL_TAC ORELSE
                   ALL_TAC) (asl', gl'))) (asl, gl))) >>
  disch_tac >>
  `(smtfp_word_round mode result_sign sig exp_in
      (ARB : 'd word) : ('t,'w) smtfp) =
   smtfp_fma mode (smtfp_bits sx ex fx)
     (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)` by
    (MATCH_MP_TAC (Q.INST
      [`exact` |-> `exact : real`]
      smtfp_fma_finite_round_to_native) >>
     rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => simp_tac bool_ss [Abbr `exact`] (asl, gl))) >>
  asm_simp_tac std_ss [LET_THM, pairTheory.PAIR] >>
  asm_rewrite_tac [smtfp_word_fma_pair_fields_bridge]
QED

Theorem smtfp_fma_exceptional_product_bool[local]:
  ~(n1 \/ n2 \/ n3) /\
  ~((a /\ z) \/ b) /\
  (a \/ c) /\ ~c ==>
  ~n1 /\ ~n2 /\ ~n3 /\ ~c /\ a /\ ~(a /\ z)
Proof
  tautLib.TAUT_TAC
QED

Theorem smtfp_fma_exceptional_z_bool[local]:
  ~((i /\ x) \/ (z /\ i /\ opp)) /\ z ==>
  ~(i /\ x) /\ ~(i /\ opp)
Proof
  tautLib.TAUT_TAC
QED

Theorem smtfp_fma_inf_fraction_zero[local]:
  ~smtfp_nan_pattern (e : 'w word) (f : 't word) /\
  e = UINT_MAXw ==>
  f = 0w
Proof
  strip_tac >>
  fs [smtfloatTheory.smtfp_nan_pattern_def]
QED

Theorem smtfp_word_fma_exceptional_exact:
  (ex : 'w word) = UINT_MAXw \/
  (ey : 'w word) = UINT_MAXw \/
  (ez : 'w word) = UINT_MAXw ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  disch_tac >>
  (fn (asl, gl) =>
    let
      val leaf = Drule.PART_MATCH
        (Lib.snd o boolSyntax.dest_imp)
        smtfp_word_fma_nan_exact gl
      val (nan_case, _) = boolSyntax.dest_imp (concl leaf)
    in
      ASM_CASES_TAC nan_case (asl, gl)
    end)
  >| [
      MATCH_MP_TAC smtfp_word_fma_nan_exact >>
      (fn (asl, gl) =>
        case List.find (fn a => aconv a gl) asl of
          SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
        | NONE => ALL_TAC (asl, gl)) >>
      ALL_TAC,
      qpat_x_assum `~_`
        (fn th => STRIP_ASSUME_TAC
          (REWRITE_RULE [boolTheory.DE_MORGAN_THM] th)) >>
      (fn (asl, gl) =>
        let
          val leaf = Drule.PART_MATCH
            (Lib.snd o boolSyntax.dest_imp)
            smtfp_word_fma_invalid_exact gl
          val (invalid_case, _) = boolSyntax.dest_imp (concl leaf)
        in
          ASM_CASES_TAC invalid_case (asl, gl)
        end)
      >| [
          MATCH_MP_TAC smtfp_word_fma_invalid_exact >>
          asm_simp_tac bool_ss [] >>
          ALL_TAC,
          ASM_CASES_TAC ``(ez : 'w word) = UINT_MAXw``
          >| [
              MATCH_MP_TAC smtfp_word_fma_zinfinite_exact >>
              fs [smtfloatTheory.smtfp_nan_pattern_def] >>
              fs [] >>
              ALL_TAC,
              MATCH_MP_TAC smtfp_word_fma_product_infinite_exact >>
              metis_tac [] >>
              ALL_TAC]]]

QED

Theorem smtfp_fma_single_round_nat_capacity:
  B = words$INT_MAX (:'w) /\ t = dimindex (:'t) /\
  w2i (high_exp : 'c word) = &a - &b /\
  -(&(2 * B + 2 * t)) <= w2i high_exp /\
  w2i high_exp <= &(2 * B) /\
  k = w2n (lz : 'c word) /\ k <= 3 /\
  integer_word$INT_MIN (:'c) <=
    -(&(2 * B + 2 * t + 1)) /\
  &(2 * B + 2) <= integer_word$INT_MAX (:'c) /\
  2 * B <= words$INT_MAX (:'c) /\
  t + 3 < dimword (:'c) /\
  (exp_in : 'c word) = high_exp + 2w - lz ==>
  integer_word$INT_MIN (:'c) <= &(a + 2) - &(b + k) /\
  &(a + 2) - &(b + k) <= integer_word$INT_MAX (:'c) /\
  smtfp_word_round_capacity (:'t # 'w) exp_in 0
Proof
  strip_tac >>
  `w2i (high_exp : 'c word) + 2 - &k =
    &(a + 2) - &(b + k)` by
    (MATCH_MP_TAC (Q.INST
       [`high_exp` |-> `high_exp : 'c word`,
        `lz` |-> `lz : 'c word`]
       smtfp_fma_adjusted_nat_int) >>
     asm_rewrite_tac []) >>
  `integer_word$INT_MIN (:'c) <=
     w2i (high_exp : 'c word) + 2 - &k /\
   w2i high_exp + 2 - &k <=
     integer_word$INT_MAX (:'c) /\
   integer_word$INT_MIN (:'c) <=
     w2i high_exp + 2 - &k + &B` by
    (MATCH_MP_TAC (Q.INST
       [`E` |-> `w2i (high_exp : 'c word)`,
        `B` |-> `B`, `t` |-> `t`, `k` |-> `k`]
       smtfp_fma_single_exponent_capacity) >>
     asm_rewrite_tac []) >>
  mp_tac (Q.INST [`B` |-> `B`, `t` |-> `t`,
    `high_exp` |-> `high_exp : 'c word`,
    `lz` |-> `lz : 'c word`,
    `exp_in` |-> `exp_in : 'c word`,
    `k` |-> `k`] smtfp_fma_single_round_capacity) >>
  impl_tac >- asm_rewrite_tac [] >>
  metis_tac []
QED

Theorem smtfp_fma_word_nonnegative_below_min[local]:
  w2n (value : 'a word) < words$INT_MIN (:'a) ==>
  ~(value < 0w)
Proof
  Cases_on `value` >>
  simp [GSYM wordsTheory.word_msb_neg,
    wordsTheory.word_msb_n2w_numeric,
    wordsTheory.w2n_n2w, arithmeticTheory.NOT_LESS]
QED

Theorem smtfp_word_fma_single_round_core:
  2 <= dimindex (:'w) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  B = words$INT_MAX (:'w) /\
  2 * B + 2 * dimindex (:'t) + 1 <=
    words$INT_MIN (:'c) /\
  B + 3 * dimindex (:'t) + 4 <=
    words$INT_MIN (:'c) /\
  2 ** (2 * dimindex (:'t) + 3) <=
    w2n (mag_word : 'a word) /\
  w2i (high_exp : 'c word) = &a - &b /\
  -(&(2 * B + 2 * dimindex (:'t))) <= w2i high_exp /\
  w2i high_exp <= &(2 * B) /\
  (lz : 'c word) = smtfp_word_leading_zeros mag_word /\
  (normalised : 'a word) = smtfp_word_lsl_bv mag_word lz /\
  (sig : 's word) = smtfp_word_fit normalised /\
  (exp_in : 'c word) = high_exp + 2w - lz /\
  (exact : real) =
    (if (sign : word1) = 0w then
       &(w2n mag_word) * 2 pow a /
         2 pow (b + 2 * dimindex (:'t) + 3)
     else -(&(w2n mag_word) * 2 pow a /
       2 pow (b + 2 * dimindex (:'t) + 3))) ==>
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
  (SmtFp (canon (smt_float_round mode (exact < 0) exact)) :
    ('t,'w) smtfp)
Proof
  strip_tac >>
  `dimindex (:'a) <= dimword (:'c) /\
   B < words$INT_MIN (:'c) /\
   2 * B <= words$INT_MAX (:'c) /\
   dimindex (:'t) + 3 < dimword (:'c) /\
   integer_word$INT_MIN (:'c) <=
     -(&(2 * B + 2 * dimindex (:'t) + 1)) /\
   &(2 * B + 2) <= integer_word$INT_MAX (:'c)` by
    (mp_tac (Q.INST [`B` |-> `B`,
      `t` |-> `dimindex (:'t)`]
      smtfp_fma_width_consequences) >>
     impl_tac >- asm_rewrite_tac [] >>
     metis_tac []) >>
  `mag_word <> 0w : 'a word` by
    (strip_tac >> fs []) >>
  `w2n (smtfp_word_leading_zeros
     (mag_word : 'a word) : 'c word) <= 3` by
    (MATCH_MP_TAC (Q.INST
      [`t` |-> `dimindex (:'t)`,
       `magnitude` |-> `mag_word : 'a word`]
      smtfp_fma_high_word_lz) >>
     asm_rewrite_tac []) >>
  `w2n (lz : 'c word) <= 3` by asm_rewrite_tac [] >>
  `integer_word$INT_MIN (:'c) <=
     &(a + 2) - &(b + w2n lz) /\
   &(a + 2) - &(b + w2n lz) <=
     integer_word$INT_MAX (:'c) /\
   smtfp_word_round_capacity (:'t # 'w) exp_in 0` by
    (MATCH_MP_TAC (Q.INST
      [`t` |-> `dimindex (:'t)`,
       `k` |-> `w2n (lz : 'c word)`,
       `high_exp` |-> `high_exp : 'c word`,
       `lz` |-> `lz : 'c word`,
       `exp_in` |-> `exp_in : 'c word`]
      smtfp_fma_single_round_nat_capacity) >>
     asm_rewrite_tac []) >>
  MATCH_MP_TAC (Q.INST
    [`r` |-> `&(w2n (mag_word : 'a word))`,
     `k` |-> `w2n (lz : 'c word)`,
     `high_exp` |-> `high_exp : 'c word`,
     `mag_word` |-> `mag_word : 'a word`,
     `lz` |-> `lz : 'c word`,
     `normalised` |-> `normalised : 'a word`,
     `sig` |-> `sig : 's word`,
     `exp_in` |-> `exp_in : 'c word`]
    smtfp_word_fma_round_nonzero_real) >>
  asm_rewrite_tac [smtfloatRoundTheory.smtfp_round_to_odd_def] >>
  `0 < w2n (mag_word : 'a word)` by
    (Cases_on `mag_word` >> fs [] >>
     Cases_on `n` >> fs []) >>
  asm_rewrite_tac [realTheory.REAL_OF_NUM_LT]
QED

Theorem smtfp_word_fma_addend_zero_circuit:
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  ~(ex = 0w /\ (fx : 't word) = 0w) /\
  ~(ey = 0w /\ (fy : 't word) = 0w) /\
  (ez : 'w word) = 0w /\ (fz : 't word) = 0w /\
  smtfp_word_unpack ex fx =
    (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack ey fy =
    (sigy : 'm word, expy : 'c word) /\
  (product_mag : 'a word) =
    (w2w (smtfp_word_multiply
      (w2w sigx : 'p word) (w2w sigy)) : 'a word) << 3 /\
  product_mag <> 0w /\ ~(product_mag < 0w) ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_word_round mode (sx ?? sy)
    (smtfp_word_fit (smtfp_word_lsl_bv product_mag
      (smtfp_word_leading_zeros product_mag : 'c word)) :
      's word)
    ((expx : 'c word) + expy + 2w -
      smtfp_word_leading_zeros product_mag)
    (ARB : 'd word)
Proof
  strip_tac >>
  `~smtfp_nan_pattern ex fx /\
   ~smtfp_nan_pattern ey fy /\
   ~smtfp_nan_pattern ez fz` by
    fs [smtfloatTheory.smtfp_nan_pattern_def] >>
  Cases_on `smtfp_word_unpack (ez : 'w word) (fz : 't word) :
    'm word # 'c word` >>
  rename1 `smtfp_word_unpack ez fz = (sigz, expz)` >>
  `sigz = 0w : 'm word` by
    metis_tac [smtfp_word_unpack_zero, pairTheory.FST] >>
  `((w2w (sigz : 'm word) : 'a word) <<
      (dimindex (:'t) + 3)) = 0w` by
    asm_simp_tac std_ss [smtfp_fma_working_addend_zero] >>
  `((w2w (smtfp_word_multiply
      (w2w (sigx : 'm word) : 'p word)
      (w2w (sigy : 'm word))) : 'a word) << 3) =
    product_mag` by asm_rewrite_tac [] >>
  rewrite_tac [smtfp_word_fma_def,
    smtfp_word_fma_fields_def] >>
  simp_tac bool_ss [LET_THM, pairTheory.PAIR] >>
  (fn (asl, gl) =>
    let
      fun original_alias a =
        boolSyntax.is_eq a andalso
        Term.is_var (boolSyntax.lhs a) andalso
        fst (Term.dest_var (boolSyntax.lhs a)) =
          "product_mag"
      val selected = List.filter
        (fn a => not (original_alias a)) asl
    in
      simp_tac bool_ss
        (List.map ASSUME selected @
         [smtfp_fma_max_exponent_nonzero,
          wordsTheory.WORD_LESS_EQ_REFL,
          wordsTheory.WORD_SUB_REFL,
          wordsTheory.w2w_0,
          wordsTheory.ZERO_SHIFT,
          smtfp_word_align_sticky_zero_gap,
          smtfp_word_align_sticky_zero_data,
          smtfp_word_odd_addsub_zero_low,
          smtfp_word_fma_round_fields_bridge,
          smtfp_word_fma_pair_fields_bridge,
          LET_THM, pairTheory.PAIR,
          pairTheory.pair_CASE_def,
          pairTheory.UNCURRY,
          pairTheory.FST, pairTheory.SND]) (asl, gl)
    end) >>
  BETA_TAC >>
  simp_tac bool_ss
    [LET_THM, pairTheory.PAIR,
     pairTheory.pair_CASE_def,
     pairTheory.UNCURRY,
     pairTheory.FST, pairTheory.SND,
     wordsTheory.w2w_0,
     wordsTheory.ZERO_SHIFT,
     smtfp_word_align_sticky_zero_gap,
     smtfp_word_align_sticky_zero_data,
     smtfp_word_odd_addsub_zero_low,
     smtfp_word_fma_round_fields_bridge,
     smtfp_word_fma_pair_fields_bridge] >>
  simp_tac std_ss [wordsTheory.WORD_XOR_CLAUSES]
QED

Theorem smtfp_fma_product_single_working_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  B = words$INT_MAX (:'w) /\
  2 * B + 2 * dimindex (:'t) + 1 <=
    words$INT_MIN (:'c) /\
  B + 3 * dimindex (:'t) + 4 <=
    words$INT_MIN (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  ~(ex = 0w /\ (fx : 't word) = 0w) /\
  ~(ey = 0w /\ (fy : 't word) = 0w) /\
  (ez : 'w word) = 0w /\ (fz : 't word) = 0w /\
  smtfp_word_unpack ex fx =
    (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack ey fy =
    (sigy : 'm word, expy : 'c word) ==>
  let product_mag =
    (w2w (smtfp_word_multiply
      (w2w sigx : 'p word) (w2w sigy)) : 'a word) << 3 in
  2 ** (2 * dimindex (:'t) + 3) <= w2n product_mag /\
  w2n product_mag < 2 ** (2 * dimindex (:'t) + 5) /\
  ?ax bx ay by.
    w2i expx = &ax - &bx /\
    w2i expy = &ay - &by /\
    ax <= 2 * B /\ ay <= 2 * B /\
    B <= bx /\ bx <= B + dimindex (:'t) /\
    B <= by /\ by <= B + dimindex (:'t) /\
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) *
    float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) +
    float_to_real
      (<|Sign := sz; Exponent := ez; Significand := fz|> :
        ('t,'w) float) =
      (if ((sx : word1) ?? sy) = 0w then
         &(w2n product_mag) * 2 pow (ax + ay) /
           2 pow (bx + by + 2 * dimindex (:'t) + 3)
       else -(&(w2n product_mag) * 2 pow (ax + ay) /
         2 pow (bx + by + 2 * dimindex (:'t) + 3)))
Proof
  strip_tac >>
  `B + dimindex (:'t) <= words$INT_MAX (:'c)` by
    (mp_tac (Q.INST [`B` |-> `B`,
      `t` |-> `dimindex (:'t)`]
      smtfp_fma_width_consequences) >>
     impl_tac >- asm_rewrite_tac [] >>
     metis_tac []) >>
  mp_tac (Q.INST
    [`e` |-> `ex : 'w word`, `f` |-> `fx : 't word`,
     `sig` |-> `sigx : 'm word`,
     `exp` |-> `expx : 'c word`,
     `s` |-> `sx : word1`]
    smtfloatWordMulTheory.smtfp_word_unpack_exact) >>
  impl_tac >- (rpt conj_tac >> metis_tac []) >>
  mp_tac (Q.INST
    [`e` |-> `ey : 'w word`, `f` |-> `fy : 't word`,
     `sig` |-> `sigy : 'm word`,
     `exp` |-> `expy : 'c word`,
     `s` |-> `sy : word1`]
    smtfloatWordMulTheory.smtfp_word_unpack_exact) >>
  impl_tac >- (rpt conj_tac >> metis_tac []) >>
  simp_tac bool_ss [LET_THM] >>
  rpt strip_tac >>
  `2 ** (2 * dimindex (:'t) + 3) <=
     w2n ((w2w (smtfp_word_multiply
       (w2w (sigx : 'm word) : 'p word) (w2w sigy)) :
       'a word) << 3) /\
   w2n ((w2w (smtfp_word_multiply
       (w2w (sigx : 'm word) : 'p word) (w2w sigy)) :
       'a word) << 3) <
     2 ** (2 * dimindex (:'t) + 5)` by
    (mp_tac (Q.INST
      [`sigx` |-> `sigx : 'm word`,
       `sigy` |-> `sigy : 'm word`]
      smtfp_fma_working_product_bounds) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM]) >>
  `w2n ((w2w (smtfp_word_multiply
      (w2w (sigx : 'm word) : 'p word) (w2w sigy)) :
      'a word) << 3) =
    w2n sigx * w2n sigy * 2 ** 3` by
    (mp_tac (Q.INST
      [`sigx` |-> `sigx : 'm word`,
       `sigy` |-> `sigy : 'm word`,
       `sigz` |-> `0w : 'm word`]
      smtfp_fma_working_values) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM]) >>
  `float_to_real
     (<|Sign := sz; Exponent := ez; Significand := fz|> :
       ('t,'w) float) = 0` by
    metis_tac [smtfp_fma_zero_flags] >>
  qexistsl_tac [`a'`, `b'`, `a`, `b`] >>
  asm_rewrite_tac [] >>
  ALL_TAC >>
  metis_tac [smtfp_fma_product_sign,
    smtfp_fma_product_working_scale,
    realTheory.REAL_ADD_RID]
QED

Theorem smtfp_word_fma_addend_zero_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  B = words$INT_MAX (:'w) /\
  2 * B + 2 * dimindex (:'t) + 1 <=
    words$INT_MIN (:'c) /\
  B + 3 * dimindex (:'t) + 4 <=
    words$INT_MIN (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  ~(ex = 0w /\ (fx : 't word) = 0w) /\
  ~(ey = 0w /\ (fy : 't word) = 0w) /\
  (ez : 'w word) = 0w /\ (fz : 't word) = 0w ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  strip_tac >>
  Cases_on `smtfp_word_unpack (ex : 'w word) (fx : 't word) :
    'm word # 'c word` >>
  rename1 `smtfp_word_unpack ex fx = (sigx, expx)` >>
  Cases_on `smtfp_word_unpack (ey : 'w word) (fy : 't word) :
    'm word # 'c word` >>
  rename1 `smtfp_word_unpack ey fy = (sigy, expy)` >>
  qabbrev_tac `product_mag : 'a word =
    (w2w (smtfp_word_multiply
      (w2w (sigx : 'm word) : 'p word) (w2w sigy)) : 'a word) << 3` >>
  mp_tac (Q.INST
    [`B` |-> `B`, `ex` |-> `ex : 'w word`,
     `fx` |-> `fx : 't word`,
     `ey` |-> `ey : 'w word`,
     `fy` |-> `fy : 't word`,
     `ez` |-> `ez : 'w word`,
     `fz` |-> `fz : 't word`,
     `sigx` |-> `sigx : 'm word`,
     `sigy` |-> `sigy : 'm word`,
     `expx` |-> `expx : 'c word`,
     `expy` |-> `expy : 'c word`]
    smtfp_fma_product_single_working_exact) >>
  impl_tac >- (rpt conj_tac >> metis_tac []) >>
  simp_tac bool_ss [LET_THM] >>
  disch_then STRIP_ASSUME_TAC >>
  `0 < B /\ 0 < dimindex (:'t) /\
   2 * (B + dimindex (:'t)) <= words$INT_MIN (:'c)` by
    (mp_tac (Q.INST [`B` |-> `B`,
      `t` |-> `dimindex (:'t)`]
      smtfp_fma_width_consequences) >>
     impl_tac >- asm_rewrite_tac [] >>
     metis_tac []) >>
  `w2i ((expx : 'c word) + expy) =
   &(ax + ay) - &(bx + by)` by
    (MATCH_MP_TAC (Q.INST
      [`B` |-> `B`, `t` |-> `dimindex (:'t)`,
       `ex` |-> `expx : 'c word`,
       `ey` |-> `expy : 'c word`]
      smtfp_fma_exponent_sum_exact) >>
     asm_rewrite_tac []) >>
  `-(&(2 * B + 2 * dimindex (:'t))) <=
      w2i ((expx : 'c word) + expy) /\
   w2i (expx + expy) <= &(2 * B)` by
    (mp_tac (Q.INST
      [`B` |-> `B`, `t` |-> `dimindex (:'t)`,
       `az` |-> `0`, `bz` |-> `B`]
      smtfp_fma_unpacked_exponent_bounds) >>
     impl_tac >- (asm_rewrite_tac [] >> decide_tac) >>
     asm_rewrite_tac [] >> metis_tac []) >>
  `2 ** (2 * dimindex (:'t) + 3) <=
   w2n (product_mag : 'a word)` by
    fs [Abbr `product_mag`] >>
  `0 < w2n (product_mag : 'a word)` by
    (MATCH_MP_TAC arithmeticTheory.LESS_LESS_EQ_TRANS >>
     qexists_tac `2 ** (2 * dimindex (:'t) + 3)` >>
     asm_rewrite_tac [] >> simp []) >>
  `product_mag <> 0w : 'a word` by
    (strip_tac >> fs []) >>
  `w2n (product_mag : 'a word) <
    2 ** (2 * dimindex (:'t) + 5)` by
    fs [Abbr `product_mag`] >>
  `w2n (product_mag : 'a word) < words$INT_MIN (:'a)` by
    (`words$INT_MIN (:'a) =
        2 ** (2 * dimindex (:'t) + 6)` by
       (`dimindex (:'a) - 1 =
           2 * dimindex (:'t) + 6` by decide_tac >>
        asm_simp_tac std_ss [wordsTheory.INT_MIN_def]) >>
     asm_rewrite_tac [] >>
     MATCH_MP_TAC arithmeticTheory.LESS_TRANS >>
     qexists_tac `2 ** (2 * dimindex (:'t) + 5)` >>
     asm_rewrite_tac [] >>
     simp [arithmeticTheory.EXP_BASE_LT_MONO]) >>
  `~(product_mag < 0w)` by
    (MATCH_MP_TAC smtfp_fma_word_nonnegative_below_min >>
     asm_rewrite_tac []) >>
  qabbrev_tac `exact : real =
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) *
    float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) +
    float_to_real
      (<|Sign := sz; Exponent := ez; Significand := fz|> :
        ('t,'w) float)` >>
  `exact <> 0` by
    (mp_tac (Q.INST
      [`r` |-> `&(w2n (product_mag : 'a word))`,
       `a` |-> `ax + ay`,
       `b` |-> `bx + by + 2 * dimindex (:'t) + 3`,
       `sign` |-> `(sx : word1) ?? sy`]
      smtfp_fma_nonzero_scaled_sign) >>
     impl_tac >-
       (simp [realTheory.REAL_OF_NUM_LT] >>
        metis_tac [wordsTheory.w2n_eq_0]) >>
     asm_simp_tac bool_ss [Abbr `exact`] >>
     Cases_on `((sx : word1) ?? sy) = 0w` >>
     fs [] >> realLib.REAL_ASM_ARITH_TAC) >>
  `(smtfp_word_round mode (sx ?? sy)
      (smtfp_word_fit
        (smtfp_word_lsl_bv product_mag
          (smtfp_word_leading_zeros product_mag : 'c word)) :
        's word)
      ((expx : 'c word) + expy + 2w -
        smtfp_word_leading_zeros product_mag)
      (ARB : 'd word) : ('t,'w) smtfp) =
   SmtFp (canon (smt_float_round mode (exact < 0) exact))` by
    (MATCH_MP_TAC (Q.INST
      [`B` |-> `B`, `a` |-> `ax + ay`,
       `b` |-> `bx + by`,
       `mag_word` |-> `product_mag : 'a word`,
       `high_exp` |-> `(expx : 'c word) + expy`,
       `lz` |-> `smtfp_word_leading_zeros
         (product_mag : 'a word) : 'c word`,
       `normalised` |-> `smtfp_word_lsl_bv
         (product_mag : 'a word)
         (smtfp_word_leading_zeros product_mag : 'c word) :
         'a word`,
       `sig` |-> `smtfp_word_fit
         (smtfp_word_lsl_bv (product_mag : 'a word)
           (smtfp_word_leading_zeros product_mag : 'c word)) :
         's word`,
       `exp_in` |-> `(expx : 'c word) + expy + 2w -
         smtfp_word_leading_zeros (product_mag : 'a word)`,
       `exact` |-> `exact : real`]
      smtfp_word_fma_single_round_core) >>
     rpt conj_tac >>
     asm_simp_tac bool_ss [Abbr `exact`,
       Abbr `product_mag`]) >>
  `ez <> UINT_MAXw : 'w word` by
    (asm_rewrite_tac [] >>
     MATCH_ACCEPT_TAC
       (NOT_EQ_SYM smtfp_fma_max_exponent_nonzero)) >>
  `exact =
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) *
    float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) +
    float_to_real
      (<|Sign := sz; Exponent := ez; Significand := fz|> :
        ('t,'w) float)` by
    (qunabbrev_tac `exact` >> REFL_TAC) >>
  `smtfp_word_round mode (sx ?? sy)
      (smtfp_word_fit
        (smtfp_word_lsl_bv product_mag
          (smtfp_word_leading_zeros product_mag : 'c word)) :
        's word)
      ((expx : 'c word) + expy + 2w -
        smtfp_word_leading_zeros product_mag)
      (ARB : 'd word) =
   smtfp_fma mode (smtfp_bits sx ex fx)
      (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)` by
    (MATCH_MP_TAC (Q.INST [`exact` |-> `exact : real`]
      smtfp_fma_finite_round_to_native) >>
     rpt conj_tac >>
     (fn (asl, gl) =>
       (case List.find (fn a => aconv a gl) asl of
          SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
        | NONE =>
            ALL_TAC (asl, gl)))) >>
  MATCH_MP_TAC EQ_TRANS >>
  qexists_tac `smtfp_word_round mode (sx ?? sy)
      (smtfp_word_fit
        (smtfp_word_lsl_bv product_mag
          (smtfp_word_leading_zeros product_mag : 'c word)) :
        's word)
      ((expx : 'c word) + expy + 2w -
        smtfp_word_leading_zeros product_mag)
      (ARB : 'd word)` >>
  conj_tac >-
    (MATCH_MP_TAC smtfp_word_fma_addend_zero_circuit >>
     rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE =>
           (simp_tac bool_ss [Abbr `product_mag`]
              (asl, gl)))) >>
  asm_rewrite_tac []
QED

Theorem smtfp_fma_zero_high_signed_magnitude[local]:
  0 < w2n (low : 'a word) /\
  w2n low < words$INT_MIN (:'a) ==>
  let sum = if subtract then -low else low in
  (sum < 0w <=> subtract) /\
  (if sum < 0w then -sum else sum) = low
Proof
  strip_tac >>
  `low <> 0w : 'a word` by
    (strip_tac >> fs []) >>
  `~(low < 0w)` by
    (MATCH_MP_TAC smtfp_fma_word_nonnegative_below_min >>
     asm_rewrite_tac []) >>
  `-low < 0w` by
    (mp_tac (Q.SPEC `low : 'a word`
      wordsTheory.TWO_COMP_POS) >>
     asm_simp_tac bool_ss
       [wordsTheory.word_msb_neg]) >>
  Cases_on `subtract` >>
  asm_simp_tac bool_ss [LET_THM, wordsTheory.WORD_NEG_NEG]
QED

Theorem smtfp_fma_zero_high_sign[local]:
  0 < w2n (low : 'a word) /\
  w2n low < words$INT_MIN (:'a) ==>
  let subtract = ~((sp : word1) = sz) in
  let sum = if subtract then -low else low in
  (sp ?? (if sum < 0w then 1w else 0w)) = sz /\
  (if sum < 0w then -sum else sum) = low
Proof
  strip_tac >>
  `((if (sp : word1) <> sz then -low else low) < 0w <=>
     sp <> sz) /\
   (if (if sp <> sz then -low else low) < 0w then
      -(if sp <> sz then -low else low)
    else (if sp <> sz then -low else low)) = low` by
    (mp_tac (Q.INST [`subtract` |-> `(sp : word1) <> sz`]
      smtfp_fma_zero_high_signed_magnitude) >>
     asm_simp_tac bool_ss [LET_THM]) >>
  simp_tac bool_ss [LET_THM] >>
  wordsLib.Cases_on_word_value `sp` >>
  wordsLib.Cases_on_word_value `sz` >>
  EVAL_TAC >> fs []
QED

Theorem smtfp_word_fma_product_zero_circuit:
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  ((ex = 0w /\ (fx : 't word) = 0w) \/
   (ey = 0w /\ (fy : 't word) = 0w)) /\
  ~(ez = 0w /\ (fz : 't word) = 0w) /\
  smtfp_word_unpack ex fx =
    (sigx : 'm word, expx : 'c word) /\
  smtfp_word_unpack ey fy =
    (sigy : 'm word, expy : 'c word) /\
  smtfp_word_unpack ez fz =
    (sigz : 'm word, expz : 'c word) /\
  (product_mag : 'a word) =
    (w2w (smtfp_word_multiply
      (w2w sigx : 'p word) (w2w sigy)) : 'a word) << 3 /\
  (addend_mag : 'a word) =
    (w2w sigz : 'a word) << (dimindex (:'t) + 3) /\
  product_mag = 0w /\
  0 < w2n addend_mag /\
  w2n addend_mag < words$INT_MIN (:'a) ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_word_round mode sz
    (smtfp_word_fit (smtfp_word_lsl_bv addend_mag
      (smtfp_word_leading_zeros addend_mag : 'c word)) :
      's word)
    ((expz : 'c word) + 2w -
      smtfp_word_leading_zeros addend_mag)
    (ARB : 'd word)
Proof
  strip_tac >>
  `~smtfp_nan_pattern ex fx /\
   ~smtfp_nan_pattern ey fy /\
   ~smtfp_nan_pattern ez fz` by
    fs [smtfloatTheory.smtfp_nan_pattern_def] >>
  `addend_mag <> 0w : 'a word` by
    (strip_tac >> fs []) >>
  `((w2w (smtfp_word_multiply
      (w2w (sigx : 'm word) : 'p word)
      (w2w (sigy : 'm word))) : 'a word) << 3) =
    product_mag` by
    (fn (asl, gl) =>
       case List.find
         (fn a => boolSyntax.is_eq a andalso
           aconv (lhs gl) (rhs a) andalso
           aconv (rhs gl) (lhs a)) asl of
         SOME a => ACCEPT_TAC (GSYM (ASSUME a)) (asl, gl)
       | NONE => ALL_TAC (asl, gl)) >>
  `((w2w (sigz : 'm word) : 'a word) <<
      (dimindex (:'t) + 3)) = addend_mag` by
    (fn (asl, gl) =>
       case List.find
         (fn a => boolSyntax.is_eq a andalso
           aconv (lhs gl) (rhs a) andalso
           aconv (rhs gl) (lhs a)) asl of
         SOME a => ACCEPT_TAC (GSYM (ASSUME a)) (asl, gl)
       | NONE => ALL_TAC (asl, gl)) >>
  `(((sx : word1) ?? sy) ??
      (if (if (sx ?? sy) <> sz then -addend_mag
           else addend_mag) < 0w then 1w else 0w)) = sz /\
   (if (if (sx ?? sy) <> sz then -addend_mag
        else addend_mag) < 0w then
      -(if (sx ?? sy) <> sz then -addend_mag
        else addend_mag)
    else (if (sx ?? sy) <> sz then -addend_mag
      else addend_mag)) = addend_mag` by
    (MATCH_MP_TAC (SIMP_RULE bool_ss [LET_THM]
      (Q.INST
        [`sp` |-> `(sx : word1) ?? sy`,
         `sz` |-> `sz : word1`,
         `low` |-> `addend_mag : 'a word`]
        smtfp_fma_zero_high_sign)) >>
     rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => ALL_TAC (asl, gl))) >>
  rewrite_tac [smtfp_word_fma_def,
    smtfp_word_fma_fields_def] >>
  simp_tac bool_ss [LET_THM, pairTheory.PAIR] >>
  (fn (asl, gl) =>
    let
      fun original_alias a =
        boolSyntax.is_eq a andalso
        Term.is_var (boolSyntax.lhs a) andalso
        List.exists
          (fn n => fst (Term.dest_var (boolSyntax.lhs a)) = n)
          ["product_mag", "addend_mag"] andalso
        not (aconv (boolSyntax.rhs a)
          ``0w : 'a word``)
      val selected = List.filter
        (fn a => not (original_alias a)) asl
    in
      simp_tac bool_ss
        (List.map ASSUME selected @
         [smtfp_fma_max_exponent_nonzero,
          wordsTheory.WORD_LESS_EQ_REFL,
          wordsTheory.WORD_SUB_REFL,
          smtfp_word_align_sticky_zero_gap,
          smtfp_word_align_sticky_zero_data,
          smtfp_word_odd_addsub_zero_high,
          smtfp_word_fma_round_fields_bridge,
          smtfp_word_fma_pair_fields_bridge,
          LET_THM, pairTheory.PAIR,
          pairTheory.pair_CASE_def,
          pairTheory.UNCURRY,
          pairTheory.FST, pairTheory.SND]) (asl, gl)
    end) >>
  simp_tac bool_ss
    [smtfp_fma_zero_high_sign,
     smtfp_word_fma_round_fields_bridge,
     smtfp_word_fma_pair_fields_bridge,
     LET_THM, pairTheory.PAIR,
     pairTheory.pair_CASE_def,
     pairTheory.UNCURRY,
     pairTheory.FST, pairTheory.SND]
QED

Theorem smtfp_fma_addend_single_working_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  B = words$INT_MAX (:'w) /\
  2 * B + 2 * dimindex (:'t) + 1 <=
    words$INT_MIN (:'c) /\
  B + 3 * dimindex (:'t) + 4 <=
    words$INT_MIN (:'c) /\
  ((ex = 0w /\ (fx : 't word) = 0w) \/
   (ey = 0w /\ (fy : 't word) = 0w)) /\
  (ez : 'w word) <> UINT_MAXw /\
  ~(ez = 0w /\ (fz : 't word) = 0w) /\
  smtfp_word_unpack ez fz =
    (sigz : 'm word, expz : 'c word) ==>
  let addend_mag = (w2w sigz : 'a word) <<
    (dimindex (:'t) + 3) in
  2 ** (2 * dimindex (:'t) + 3) <= w2n addend_mag /\
  w2n addend_mag < 2 ** (2 * dimindex (:'t) + 4) /\
  ?az bz.
    w2i expz = &az - &bz /\
    az <= 2 * B /\
    B <= bz /\ bz <= B + dimindex (:'t) /\
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) *
    float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) +
    float_to_real
      (<|Sign := sz; Exponent := ez; Significand := fz|> :
        ('t,'w) float) =
      (if (sz : word1) = 0w then
         &(w2n addend_mag) * 2 pow az /
           2 pow (bz + 2 * dimindex (:'t) + 3)
       else -(&(w2n addend_mag) * 2 pow az /
         2 pow (bz + 2 * dimindex (:'t) + 3)))
Proof
  disch_then (fn th => MAP_EVERY assume_tac
    (CONJUNCTS th)) >>
  `B + dimindex (:'t) <= words$INT_MAX (:'c)` by
    (mp_tac (Q.INST [`B` |-> `B`,
      `t` |-> `dimindex (:'t)`]
      smtfp_fma_width_consequences) >>
     impl_tac >- asm_rewrite_tac [] >>
     metis_tac []) >>
  `words$INT_MAX (:'w) + dimindex (:'t) <=
    words$INT_MAX (:'c)` by
    (qpat_x_assum `B = _`
       (fn th => once_rewrite_tac [GSYM th]) >>
     asm_rewrite_tac []) >>
  `2 ** dimindex (:'t) <= w2n (sigz : 'm word) /\
   ?az bz.
     w2i (expz : 'c word) = &az - &bz /\
     az <= 2 * words$INT_MAX (:'w) /\
     words$INT_MAX (:'w) <= bz /\
     bz <= words$INT_MAX (:'w) + dimindex (:'t) /\
     0 < az /\
     float_to_real
       (<|Sign := sz; Exponent := ez; Significand := fz|> :
         ('t,'w) float) =
       (if sz = 0w then 1 else -1) *
       (&(w2n sigz) * 2 pow az /
         2 pow (bz + dimindex (:'t)))` by
    (MATCH_MP_TAC (Q.INST
      [`e` |-> `ez : 'w word`,
       `f` |-> `fz : 't word`,
       `sig` |-> `sigz : 'm word`,
       `exp` |-> `expz : 'c word`,
       `s` |-> `sz : word1`]
      smtfloatWordMulTheory.smtfp_word_unpack_exact) >>
     rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => ALL_TAC (asl, gl))) >>
  pop_assum STRIP_ASSUME_TAC >>
  `2 ** (2 * dimindex (:'t) + 3) <=
     w2n ((w2w (sigz : 'm word) : 'a word) <<
       (dimindex (:'t) + 3)) /\
   w2n ((w2w (sigz : 'm word) : 'a word) <<
       (dimindex (:'t) + 3)) <
     2 ** (2 * dimindex (:'t) + 4)` by
    (mp_tac (Q.INST [`sigz` |-> `sigz : 'm word`]
      smtfp_fma_working_addend_bounds) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM]) >>
  pop_assum (fn th => MAP_EVERY assume_tac
    (CONJUNCTS th)) >>
  `w2n ((w2w (sigz : 'm word) : 'a word) <<
     (dimindex (:'t) + 3)) =
    w2n sigz * 2 ** (dimindex (:'t) + 3)` by
    (mp_tac (Q.INST
      [`sigx` |-> `0w : 'm word`,
       `sigy` |-> `0w : 'm word`,
       `sigz` |-> `sigz : 'm word`]
      smtfp_fma_working_values) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM]) >>
  `float_to_real
     (<|Sign := sx; Exponent := ex; Significand := fx|> :
       ('t,'w) float) *
   float_to_real
     (<|Sign := sy; Exponent := ey; Significand := fy|> :
       ('t,'w) float) = 0` by
    metis_tac [smtfp_fma_zero_flags] >>
  simp_tac bool_ss [LET_THM] >>
  conj_tac >-
    (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => ALL_TAC (asl, gl)) >>
  conj_tac >-
    (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => ALL_TAC (asl, gl)) >>
  qexistsl_tac [`az`, `bz`] >>
  asm_rewrite_tac [] >>
  once_rewrite_tac [GSYM (Q.INST
    [`nz` |-> `w2n (sigz : 'm word)`,
     `az` |-> `az`, `bz` |-> `bz`,
     `t` |-> `dimindex (:'t)`]
    smtfp_fma_addend_working_scale)] >>
  Cases_on `(sz : word1) = 0w` >>
  asm_simp_tac bool_ss [realTheory.REAL_ADD_LID,
    realTheory.REAL_MUL_LID, realTheory.REAL_MUL_LNEG]
QED

Theorem smtfp_word_fma_product_zero_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  B = words$INT_MAX (:'w) /\
  2 * B + 2 * dimindex (:'t) + 1 <=
    words$INT_MIN (:'c) /\
  B + 3 * dimindex (:'t) + 4 <=
    words$INT_MIN (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (ez : 'w word) <> UINT_MAXw /\
  ((ex = 0w /\ (fx : 't word) = 0w) \/
   (ey = 0w /\ (fy : 't word) = 0w)) /\
  ~(ez = 0w /\ (fz : 't word) = 0w) ==>
  smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  disch_then (fn th => MAP_EVERY assume_tac
    (CONJUNCTS th)) >>
  Cases_on `smtfp_word_unpack (ex : 'w word) (fx : 't word) :
    'm word # 'c word` >>
  rename1 `smtfp_word_unpack ex fx = (sigx, expx)` >>
  Cases_on `smtfp_word_unpack (ey : 'w word) (fy : 't word) :
    'm word # 'c word` >>
  rename1 `smtfp_word_unpack ey fy = (sigy, expy)` >>
  Cases_on `smtfp_word_unpack (ez : 'w word) (fz : 't word) :
    'm word # 'c word` >>
  rename1 `smtfp_word_unpack ez fz = (sigz, expz)` >>
  qabbrev_tac `product_mag : 'a word =
    (w2w (smtfp_word_multiply
      (w2w (sigx : 'm word) : 'p word) (w2w sigy)) : 'a word) << 3` >>
  qabbrev_tac `addend_mag : 'a word =
    (w2w (sigz : 'm word) : 'a word) <<
      (dimindex (:'t) + 3)` >>
  mp_tac (Q.INST
    [`B` |-> `B`, `ex` |-> `ex : 'w word`,
     `fx` |-> `fx : 't word`,
     `ey` |-> `ey : 'w word`,
     `fy` |-> `fy : 't word`,
     `ez` |-> `ez : 'w word`,
     `fz` |-> `fz : 't word`,
     `sigz` |-> `sigz : 'm word`,
     `expz` |-> `expz : 'c word`]
    smtfp_fma_addend_single_working_exact) >>
  impl_tac >- (rpt conj_tac >>
    (fn (asl, gl) =>
      case List.find (fn a => aconv a gl) asl of
        SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
      | NONE => ALL_TAC (asl, gl))) >>
  simp_tac bool_ss [LET_THM] >>
  disch_then STRIP_ASSUME_TAC >>
  `0 < B /\ 0 < dimindex (:'t)` by
    (mp_tac (Q.INST [`B` |-> `B`,
      `t` |-> `dimindex (:'t)`]
      smtfp_fma_width_consequences) >>
     impl_tac >- asm_rewrite_tac [] >>
     metis_tac []) >>
  `-(&(2 * B + 2 * dimindex (:'t))) <=
      w2i (expz : 'c word) /\
   w2i expz <= &(2 * B)` by
    (mp_tac (Q.INST
      [`B` |-> `B`, `t` |-> `dimindex (:'t)`,
       `ax` |-> `0`, `ay` |-> `0`,
       `bx` |-> `B`, `by` |-> `B`,
       `az` |-> `az`, `bz` |-> `bz`]
      smtfp_fma_unpacked_exponent_bounds) >>
     impl_tac >- (asm_rewrite_tac [] >> decide_tac) >>
     asm_rewrite_tac [] >> intLib.ARITH_TAC) >>
  `2 ** (2 * dimindex (:'t) + 3) <=
   w2n (addend_mag : 'a word)` by
    fs [Abbr `addend_mag`] >>
  `w2n (addend_mag : 'a word) <
    2 ** (2 * dimindex (:'t) + 4)` by
    fs [Abbr `addend_mag`] >>
  `0 < w2n (addend_mag : 'a word)` by
    (MATCH_MP_TAC arithmeticTheory.LESS_LESS_EQ_TRANS >>
     qexists_tac `2 ** (2 * dimindex (:'t) + 3)` >>
     asm_rewrite_tac [] >> simp []) >>
  `addend_mag <> 0w : 'a word` by
    (strip_tac >> fs []) >>
  `w2n (addend_mag : 'a word) <
    words$INT_MIN (:'a)` by
    (`words$INT_MIN (:'a) =
        2 ** (2 * dimindex (:'t) + 6)` by
       (`dimindex (:'a) - 1 =
           2 * dimindex (:'t) + 6` by decide_tac >>
        asm_simp_tac std_ss [wordsTheory.INT_MIN_def]) >>
     asm_rewrite_tac [] >>
     MATCH_MP_TAC arithmeticTheory.LESS_TRANS >>
     qexists_tac `2 ** (2 * dimindex (:'t) + 4)` >>
     asm_rewrite_tac [] >>
     simp [arithmeticTheory.EXP_BASE_LT_MONO]) >>
  `sigx = 0w : 'm word \/ sigy = 0w : 'm word` by
    metis_tac [smtfp_word_unpack_zero, pairTheory.FST] >>
  `product_mag = 0w : 'a word` by
    (qunabbrev_tac `product_mag` >>
     MATCH_MP_TAC smtfp_fma_working_product_zero >>
     asm_rewrite_tac []) >>
  qabbrev_tac `exact : real =
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) *
    float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) +
    float_to_real
      (<|Sign := sz; Exponent := ez; Significand := fz|> :
        ('t,'w) float)` >>
  `exact =
    (if (sz : word1) = 0w then
       &(w2n addend_mag) * 2 pow az /
         2 pow (bz + 2 * dimindex (:'t) + 3)
     else -(&(w2n addend_mag) * 2 pow az /
       2 pow (bz + 2 * dimindex (:'t) + 3)))` by
    (qunabbrev_tac `exact` >>
     simp_tac bool_ss [Abbr `addend_mag`] >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => ALL_TAC (asl, gl))) >>
  `0 < &(w2n (addend_mag : 'a word)) * 2 pow az /
     2 pow (bz + 2 * dimindex (:'t) + 3)` by
    (MATCH_MP_TAC realTheory.REAL_LT_DIV >>
     simp [realTheory.REAL_LT_MUL,
       realTheory.REAL_OF_NUM_LT]) >>
  `exact <> 0` by
    (Cases_on `(sz : word1) = 0w` >>
     asm_simp_tac bool_ss [realTheory.REAL_NEG_EQ0] >>
     realLib.REAL_ASM_ARITH_TAC) >>
  `(smtfp_word_round mode sz
      (smtfp_word_fit
        (smtfp_word_lsl_bv addend_mag
          (smtfp_word_leading_zeros addend_mag : 'c word)) :
        's word)
      ((expz : 'c word) + 2w -
        smtfp_word_leading_zeros addend_mag)
      (ARB : 'd word) : ('t,'w) smtfp) =
   SmtFp (canon (smt_float_round mode (exact < 0) exact))` by
    (MATCH_MP_TAC (Q.INST
      [`B` |-> `B`, `a` |-> `az`, `b` |-> `bz`,
       `mag_word` |-> `addend_mag : 'a word`,
       `high_exp` |-> `expz : 'c word`,
       `lz` |-> `smtfp_word_leading_zeros
         (addend_mag : 'a word) : 'c word`,
       `normalised` |-> `smtfp_word_lsl_bv
         (addend_mag : 'a word)
         (smtfp_word_leading_zeros addend_mag : 'c word) :
         'a word`,
       `sig` |-> `smtfp_word_fit
         (smtfp_word_lsl_bv (addend_mag : 'a word)
           (smtfp_word_leading_zeros addend_mag : 'c word)) :
         's word`,
       `exp_in` |-> `(expz : 'c word) + 2w -
         smtfp_word_leading_zeros (addend_mag : 'a word)`,
       `exact` |-> `exact : real`]
      smtfp_word_fma_single_round_core) >>
     rpt conj_tac >>
     asm_simp_tac bool_ss []) >>
  `exact =
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) *
    float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) +
    float_to_real
      (<|Sign := sz; Exponent := ez; Significand := fz|> :
        ('t,'w) float)` by
    (qunabbrev_tac `exact` >> REFL_TAC) >>
  `smtfp_word_round mode sz
      (smtfp_word_fit
        (smtfp_word_lsl_bv addend_mag
          (smtfp_word_leading_zeros addend_mag : 'c word)) :
        's word)
      ((expz : 'c word) + 2w -
        smtfp_word_leading_zeros addend_mag)
      (ARB : 'd word) =
   smtfp_fma mode (smtfp_bits sx ex fx)
      (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)` by
    (MATCH_MP_TAC (Q.INST [`exact` |-> `exact : real`]
      smtfp_fma_finite_round_to_native) >>
     rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => ALL_TAC (asl, gl))) >>
  `smtfp_word_fma mode sx ex fx sy ey fy sz ez fz
      (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
   smtfp_word_round mode sz
      (smtfp_word_fit
        (smtfp_word_lsl_bv addend_mag
          (smtfp_word_leading_zeros addend_mag : 'c word)) :
        's word)
      ((expz : 'c word) + 2w -
        smtfp_word_leading_zeros addend_mag)
      (ARB : 'd word)` by
    (MATCH_MP_TAC smtfp_word_fma_product_zero_circuit >>
     rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE =>
           (simp_tac bool_ss
              [Abbr `product_mag`, Abbr `addend_mag`]
              (asl, gl)))) >>
  asm_rewrite_tac []
QED

Theorem smtfp_word_fma_exact_with_bound[local]:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  B = words$INT_MAX (:'w) /\
  2 * B + 2 * dimindex (:'t) + 1 <=
    words$INT_MIN (:'c) /\
  B + 3 * dimindex (:'t) + 4 <=
    words$INT_MIN (:'c) ==>
  smtfp_word_fma mode sx (ex : 'w word)
    (fx : 't word) sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  disch_then (fn th => MAP_EVERY assume_tac
    (CONJUNCTS th)) >>
  (fn (asl, gl) =>
    let
      fun width_type eqtm =
        let
          val (lhs, _) = boolSyntax.dest_eq eqtm
          val (_, args) = strip_comb lhs
        in
          type_of (List.last args)
        end
      fun matched th =
        let
          val (_, result) = boolSyntax.dest_imp
            (concl th)
          val tys = Type.match_type
            (width_type result) (width_type gl)
        in
          Drule.PART_MATCH
            (Lib.snd o boolSyntax.dest_imp)
            (INST_TYPE tys th) gl
        end
      val exceptional_leaf = matched
        smtfp_word_fma_exceptional_exact
      val both_zero_leaf = matched
        smtfp_word_fma_both_zero_exact
      val product_zero_leaf = matched
        smtfp_word_fma_product_zero_exact
      val addend_zero_leaf = matched
        smtfp_word_fma_addend_zero_exact
      val finite_leaf = matched
        smtfp_word_fma_three_finite_exact
      val (exceptional, _) = boolSyntax.dest_imp
        (concl exceptional_leaf)
      val (product_pre, _) = boolSyntax.dest_imp
        (concl product_zero_leaf)
      val product_parts = boolSyntax.strip_conj
        product_pre
      val product_zero = valOf (List.find
        boolSyntax.is_disj product_parts)
      val zzero = boolSyntax.dest_neg (valOf
        (List.find
          (fn p => boolSyntax.is_neg p andalso
            boolSyntax.is_conj (boolSyntax.dest_neg p))
          product_parts))
      fun has p assumptions = List.exists
        (fn q => aconv p q) assumptions
      val finish = fn (assumptions, goal) =>
        let
          val leaf =
            if has exceptional assumptions then
              exceptional_leaf
            else if has product_zero assumptions then
              if has zzero assumptions then both_zero_leaf
              else product_zero_leaf
            else if has zzero assumptions then
              addend_zero_leaf
            else finite_leaf
        in
          (MATCH_MP_TAC leaf >>
           asm_simp_tac bool_ss
             [smtfp_fma_max_exponent_nonzero] >>
           metis_tac [smtfp_fma_max_exponent_nonzero])
            (assumptions, goal)
        end
    in
      (ASM_CASES_TAC exceptional >>
       ASM_CASES_TAC product_zero >>
       ASM_CASES_TAC zzero >> finish) (asl, gl)
    end)
QED

Theorem smtfp_word_fma_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'m) = dimindex (:'t) + 1 /\
  dimindex (:'p) = 2 * dimindex (:'m) /\
  dimindex (:'a) = 2 * dimindex (:'t) + 7 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * words$INT_MAX (:'w) + 2 * dimindex (:'t) + 1 <=
    words$INT_MIN (:'c) /\
  words$INT_MAX (:'w) + 3 * dimindex (:'t) + 4 <=
    words$INT_MIN (:'c) ==>
  smtfp_word_fma mode sx (ex : 'w word)
    (fx : 't word) sy ey fy sz ez fz
    (widths : ('m # 'p # 'a # 's # 'd # 'c) itself) =
  smtfp_fma mode (smtfp_bits sx ex fx)
    (smtfp_bits sy ey fy) (smtfp_bits sz ez fz)
Proof
  strip_tac >>
  MATCH_MP_TAC (Q.INST
    [`B` |-> `words$INT_MAX (:'w)`]
    smtfp_word_fma_exact_with_bound) >>
  asm_rewrite_tac []
QED

val _ = export_theory ();
