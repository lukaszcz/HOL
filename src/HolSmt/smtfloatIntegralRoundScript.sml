(* Certificates for ground and symbolic SMT floating-point integral
   rounding. *)
Theory smtfloatIntegralRound
Ancestors
  arithmetic integer intreal real words smtfloat
Libs
  intLib

Theorem RTZ_positive_closest[local]:
  0 < float_to_real (y : ('t,'w) float) /\
  float_to_real y <= x /\ x < float_to_real y + 1 /\
  float_is_integral y ==>
  is_closest
    {a | float_is_integral a /\ abs (float_to_real a) <= abs x} x y
Proof
  strip_tac >> fs [] >>
  simp [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  conj_tac >- realLib.REAL_ASM_ARITH_TAC >>
  rpt strip_tac >>
  `0 < x` by realLib.REAL_ASM_ARITH_TAC >>
  `binary_ieee$is_integral (float_to_real y) /\
   binary_ieee$is_integral (float_to_real b)` by
    metis_tac [float_is_integral_to_real] >>
  `float_to_real b <= float_to_real y` by
    (CCONTR_TAC >> fs [] >>
     `1 <= abs (float_to_real b - float_to_real y)` by
       (irule is_integral_separated >> simp [] >>
        realLib.REAL_ASM_ARITH_TAC) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem RTZ_positive_unique[local]:
  0 < float_to_real (y : ('t,'w) float) /\
  float_to_real y <= x /\ x < float_to_real y + 1 /\
  float_is_integral y /\
  is_closest
    {a | float_is_integral a /\ abs (float_to_real a) <= abs x} x z ==>
  z = y
Proof
  strip_tac >>
  fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  `0 < x` by realLib.REAL_ASM_ARITH_TAC >>
  `binary_ieee$is_integral (float_to_real z) /\
   binary_ieee$is_integral (float_to_real y)` by
    metis_tac [float_is_integral_to_real] >>
  `float_to_real z <= float_to_real y` by
    (CCONTR_TAC >> fs [] >>
     `1 <= abs (float_to_real z - float_to_real y)` by
       (irule is_integral_separated >> simp [] >>
     realLib.REAL_ASM_ARITH_TAC) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  `abs (float_to_real z - x) <= abs (float_to_real y - x)` by
    (qpat_x_assum
       `!b. float_is_integral b /\ abs (float_to_real b) <= abs x ==>
          abs (float_to_real z - x) <= abs (float_to_real b - x)`
       (qspec_then `y` mp_tac) >>
     simp [] >> realLib.REAL_ASM_ARITH_TAC) >>
  `float_to_real z = float_to_real y` by
    (CCONTR_TAC >>
     `1 <= abs (float_to_real z - float_to_real y)` by
       (irule is_integral_separated >> simp []) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  mp_tac (Q.SPECL [`z`, `y`] binary_ieeeTheory.float_to_real_eq) >>
  simp [binary_ieeeTheory.float_is_zero_to_real] >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem integral_round_RTZ_positive:
  0 < float_to_real (y : ('t,'w) float) /\
  float_to_real y <= x /\ x < float_to_real y + 1 /\
  x <= largest (:'t # 'w) /\ float_is_integral y ==>
  integral_round roundTowardZero x = y
Proof
  strip_tac >> fs [] >>
  `0 < x` by realLib.REAL_ASM_ARITH_TAC >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by
    (conj_tac >- (simp [] >> realLib.REAL_ASM_ARITH_TAC) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  simp [binary_ieeeTheory.integral_round_def,
        binary_ieeeTheory.closest_def,
        binary_ieeeTheory.closest_such_def] >>
  SELECT_ELIM_TAC >>
  conj_tac
  >- (qexists_tac `y` >>
      irule RTZ_positive_closest >> simp [])
  >- metis_tac [RTZ_positive_unique]
QED

Theorem RTZ_negative_closest[local]:
  float_to_real (y : ('t,'w) float) < 0 /\
  float_to_real y - 1 < x /\ x <= float_to_real y /\
  float_is_integral y ==>
  is_closest
    {a | float_is_integral a /\ abs (float_to_real a) <= abs x} x y
Proof
  strip_tac >> fs [] >>
  simp [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  conj_tac >- realLib.REAL_ASM_ARITH_TAC >>
  rpt strip_tac >>
  `x < 0` by realLib.REAL_ASM_ARITH_TAC >>
  `binary_ieee$is_integral (float_to_real y) /\
   binary_ieee$is_integral (float_to_real b)` by
    metis_tac [float_is_integral_to_real] >>
  `float_to_real y <= float_to_real b` by
    (CCONTR_TAC >> fs [] >>
     `1 <= abs (float_to_real y - float_to_real b)` by
       (irule is_integral_separated >> simp [] >>
        realLib.REAL_ASM_ARITH_TAC) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem RTZ_negative_unique[local]:
  float_to_real (y : ('t,'w) float) < 0 /\
  float_to_real y - 1 < x /\ x <= float_to_real y /\
  float_is_integral y /\
  is_closest
    {a | float_is_integral a /\ abs (float_to_real a) <= abs x} x z ==>
  z = y
Proof
  strip_tac >>
  fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  `x < 0` by realLib.REAL_ASM_ARITH_TAC >>
  `binary_ieee$is_integral (float_to_real z) /\
   binary_ieee$is_integral (float_to_real y)` by
    metis_tac [float_is_integral_to_real] >>
  `float_to_real y <= float_to_real z` by
    (CCONTR_TAC >> fs [] >>
     `1 <= abs (float_to_real y - float_to_real z)` by
       (irule is_integral_separated >> simp [] >>
        realLib.REAL_ASM_ARITH_TAC) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  `abs (float_to_real z - x) <= abs (float_to_real y - x)` by
    (qpat_x_assum
       `!b. float_is_integral b /\ abs (float_to_real b) <= abs x ==>
          abs (float_to_real z - x) <= abs (float_to_real b - x)`
       (qspec_then `y` mp_tac) >>
     simp [] >> realLib.REAL_ASM_ARITH_TAC) >>
  `float_to_real z = float_to_real y` by
    (CCONTR_TAC >>
     `1 <= abs (float_to_real z - float_to_real y)` by
       (irule is_integral_separated >> simp []) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  mp_tac (Q.SPECL [`z`, `y`] binary_ieeeTheory.float_to_real_eq) >>
  simp [binary_ieeeTheory.float_is_zero_to_real] >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem integral_round_RTZ_negative:
  float_to_real (y : ('t,'w) float) < 0 /\
  float_to_real y - 1 < x /\ x <= float_to_real y /\
  -largest (:'t # 'w) <= x /\ float_is_integral y ==>
  integral_round roundTowardZero x = y
Proof
  strip_tac >> fs [] >>
  `x < 0` by realLib.REAL_ASM_ARITH_TAC >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by
    (conj_tac >- realLib.REAL_ASM_ARITH_TAC >>
     simp [] >> realLib.REAL_ASM_ARITH_TAC) >>
  simp [binary_ieeeTheory.integral_round_def,
        binary_ieeeTheory.closest_def,
        binary_ieeeTheory.closest_such_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `y` >>
      irule RTZ_negative_closest >> simp [])
  >- metis_tac [RTZ_negative_unique]
QED

Theorem integral_round_RNE_underflow:
  x <= -threshold (:'t # 'w) ==>
  integral_round roundTiesToEven x =
    float_minus_infinity (:'t # 'w)
Proof
  fs [binary_ieeeTheory.integral_round_def, realTheory.real_ge, realTheory.real_gt]
QED

Theorem integral_round_RNE_overflow:
  threshold (:'t # 'w) <= x ==>
  integral_round roundTiesToEven x =
    float_plus_infinity (:'t # 'w)
Proof
  strip_tac >>
  `0 < threshold (:'t # 'w)` by simp [] >>
  `~(x <= -threshold (:'t # 'w))` by
    realLib.REAL_ASM_ARITH_TAC >>
  fs [binary_ieeeTheory.integral_round_def, realTheory.real_ge, realTheory.real_gt]
QED

Theorem integral_round_RTZ_underflow:
  x < -largest (:'t # 'w) ==>
  integral_round roundTowardZero x = float_bottom (:'t # 'w)
Proof
  fs [binary_ieeeTheory.integral_round_def, realTheory.real_ge, realTheory.real_gt]
QED

Theorem integral_round_RTZ_overflow:
  largest (:'t # 'w) < x ==>
  integral_round roundTowardZero x = float_top (:'t # 'w)
Proof
  strip_tac >>
  `0 <= largest (:'t # 'w)` by simp [] >>
  `~(x < -largest (:'t # 'w))` by
    realLib.REAL_ASM_ARITH_TAC >>
  fs [binary_ieeeTheory.integral_round_def, realTheory.real_ge, realTheory.real_gt]
QED

Theorem integral_round_RTP_underflow:
  x < -largest (:'t # 'w) ==>
  integral_round roundTowardPositive x = float_bottom (:'t # 'w)
Proof
  simp [binary_ieeeTheory.integral_round_def, realTheory.real_ge, realTheory.real_gt]
QED

Theorem integral_round_RTP_overflow:
  largest (:'t # 'w) < x ==>
  integral_round roundTowardPositive x =
    float_plus_infinity (:'t # 'w)
Proof
  strip_tac >>
  `0 <= largest (:'t # 'w)` by simp [] >>
  `~(x < -largest (:'t # 'w))` by
    realLib.REAL_ASM_ARITH_TAC >>
  fs [binary_ieeeTheory.integral_round_def, realTheory.real_ge, realTheory.real_gt]
QED

Theorem integral_round_RTN_underflow:
  x < -largest (:'t # 'w) ==>
  integral_round roundTowardNegative x =
    float_minus_infinity (:'t # 'w)
Proof
  simp [binary_ieeeTheory.integral_round_def, realTheory.real_ge, realTheory.real_gt]
QED

Theorem integral_round_RTN_overflow:
  largest (:'t # 'w) < x ==>
  integral_round roundTowardNegative x = float_top (:'t # 'w)
Proof
  strip_tac >>
  `0 <= largest (:'t # 'w)` by simp [] >>
  `~(x < -largest (:'t # 'w))` by
    realLib.REAL_ASM_ARITH_TAC >>
  fs [binary_ieeeTheory.integral_round_def, realTheory.real_ge, realTheory.real_gt]
QED

(* A real integral value strictly between -1 and 1 is zero.  The
   float-facing operation needs precisely this zero-class fact: choosing a
   particular raw +0/-0 record here would lose the input sign that SMT-LIB
   requires the outer operation to restore. *)
Theorem integral_float_abs_lt_one_is_zero[local]:
  float_is_integral (y : ('t,'w) float) /\
  abs (float_to_real y) < 1 ==>
  float_is_zero y
Proof
  strip_tac >>
  rewrite_tac [binary_ieeeTheory.float_is_zero_to_real] >>
  `binary_ieee$is_integral (float_to_real y)` by
    metis_tac [float_is_integral_to_real] >>
  fs [is_integral_real_of_int] >>
  Cases_on `i` >> fs [realTheory.abs]
QED

Theorem integral_zero_is_closest_at_half[local]:
  abs x <= 1 / 2 ==>
  is_closest float_is_integral x
    (float_plus_zero (:'t # 'w))
Proof
  rw [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  `binary_ieee$is_integral (float_to_real b)` by
    metis_tac [float_is_integral_to_real] >>
  fs [binary_ieeeTheory.is_integral_def] >>
  Cases_on `n`
  >- fs []
  >- (`1 <= abs (float_to_real b)` by fs [] >>
      `abs (float_to_real b) <=
       abs (float_to_real b - x) + abs x` by
        (mp_tac (Q.SPECL [`float_to_real b - x`, `x`]
           realTheory.ABS_TRIANGLE) >>
         realLib.REAL_ASM_ARITH_TAC) >>
      realLib.REAL_ASM_ARITH_TAC)
QED

Theorem even_float_abs_le_one_is_zero[local]:
  (?n. EVEN n /\ abs (float_to_real y) = &n) /\
  abs (float_to_real y) <= 1 ==>
  float_is_zero (y : ('t,'w) float)
Proof
  rw [arithmeticTheory.EVEN_EXISTS] >>
  Cases_on `m`
  >- fs [binary_ieeeTheory.float_is_zero_to_real]
  >- (`2 <= (&(2 * SUC n) : real)` by simp [] >>
      realLib.REAL_ASM_ARITH_TAC)
QED

Theorem closest_such_prefers_even_integral[local]:
  (float_is_integral : ('t,'w) float -> bool) <> {} /\
  is_closest (float_is_integral : ('t,'w) float -> bool) x
    (float_plus_zero (:'t # 'w)) ==>
  ?n. EVEN n /\
      abs (float_to_real
        (closest_such
          (\a : ('t,'w) float.
            ?n. EVEN n /\ abs (float_to_real a) = &n)
          (float_is_integral : ('t,'w) float -> bool) x)) = &n
Proof
  strip_tac >>
  simp [binary_ieeeTheory.closest_such_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `float_plus_zero (:'t # 'w)` >> simp [])
  >- (rpt strip_tac >>
      first_x_assum
        (qspec_then `float_plus_zero (:'t # 'w)` mp_tac) >>
      simp [])
QED

Theorem integral_round_RNE_zero_class:
  -threshold (:'t # 'w) < x /\ x < threshold (:'t # 'w) /\
  abs x <= 1 / 2 ==>
  float_is_zero
    (integral_round roundTiesToEven x : ('t,'w) float)
Proof
  strip_tac >>
  `~(x <= -threshold (:'t # 'w)) /\
   ~(x >= threshold (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  simp [binary_ieeeTheory.integral_round_def] >>
  qabbrev_tac `y : ('t,'w) float =
    closest_such (\a. ?n. EVEN n /\ abs (float_to_real a) = &n)
      float_is_integral x` >>
  `(float_is_integral : ('t,'w) float -> bool) <> {}` by
    (simp [pred_setTheory.EXTENSION, IN_DEF] >>
     qexists_tac `float_plus_zero (:'t # 'w)` >> simp []) >>
  `is_closest float_is_integral x y` by
    (simp [Abbr `y`] >>
     irule (cj 1 closest_such_properties) >> simp []) >>
  `is_closest float_is_integral x
     (float_plus_zero (:'t # 'w))` by
    metis_tac [integral_zero_is_closest_at_half] >>
  irule even_float_abs_le_one_is_zero >>
  conj_tac
  >- (rw [Abbr `y`] >>
      irule closest_such_prefers_even_integral >> simp [])
  >- (`abs (float_to_real y - x) <= abs x` by
        (qpat_x_assum `is_closest float_is_integral x y`
           (mp_tac o Q.SPEC `float_plus_zero (:'t # 'w)` o cj 2 o
            REWRITE_RULE [binary_ieeeTheory.is_closest_def, IN_DEF]) >>
         simp []) >>
      `abs (float_to_real y) <=
       abs (float_to_real y - x) + abs x` by
        (mp_tac (Q.SPECL [`float_to_real y - x`, `x`]
         realTheory.ABS_TRIANGLE) >> realLib.REAL_ASM_ARITH_TAC) >>
      realLib.REAL_ASM_ARITH_TAC)
QED

Theorem integral_round_RTZ_zero_class:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  abs x < 1 ==>
  float_is_zero
    (integral_round roundTowardZero x : ('t,'w) float)
Proof
  strip_tac >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  simp [binary_ieeeTheory.integral_round_def,
        binary_ieeeTheory.closest_def] >>
  qabbrev_tac `s = {a : ('t,'w) float |
    float_is_integral a /\ abs (float_to_real a) <= abs x}` >>
  qabbrev_tac `y : ('t,'w) float = closest_such (K T) s x` >>
  `float_plus_zero (:'t # 'w) IN s` by
    (simp [Abbr `s`, IN_DEF] >> realLib.REAL_ASM_ARITH_TAC) >>
  `s <> {}` by metis_tac [pred_setTheory.MEMBER_NOT_EMPTY] >>
  `is_closest s x y` by
    (simp [Abbr `y`] >>
     irule (cj 1 closest_such_properties) >> simp []) >>
  `float_is_integral y /\ abs (float_to_real y) <= abs x` by
    fs [binary_ieeeTheory.is_closest_def, Abbr `s`, IN_DEF] >>
  irule integral_float_abs_lt_one_is_zero >>
  simp [] >> realLib.REAL_ASM_ARITH_TAC
QED

Theorem integral_round_RTP_zero_class:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  -1 < x /\ x <= 0 ==>
  float_is_zero
    (integral_round roundTowardPositive x : ('t,'w) float)
Proof
  strip_tac >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  simp [binary_ieeeTheory.integral_round_def,
        binary_ieeeTheory.closest_def] >>
  qabbrev_tac `s = {a : ('t,'w) float |
    float_is_integral a /\ float_to_real a >= x}` >>
  qabbrev_tac `y : ('t,'w) float = closest_such (K T) s x` >>
  `float_plus_zero (:'t # 'w) IN s` by
    (simp [Abbr `s`, IN_DEF] >> realLib.REAL_ASM_ARITH_TAC) >>
  `s <> {}` by metis_tac [pred_setTheory.MEMBER_NOT_EMPTY] >>
  `is_closest s x y` by
    (simp [Abbr `y`] >>
     irule (cj 1 closest_such_properties) >> simp []) >>
  `float_is_integral y /\ float_to_real y >= x` by
    fs [binary_ieeeTheory.is_closest_def, Abbr `s`, IN_DEF] >>
  `abs (float_to_real y - x) <= -x` by
    (qpat_x_assum `is_closest s x y`
       (mp_tac o Q.SPEC `float_plus_zero (:'t # 'w)` o cj 2 o
        REWRITE_RULE [binary_ieeeTheory.is_closest_def, IN_DEF]) >>
     simp [Abbr `s`, IN_DEF] >> realLib.REAL_ASM_ARITH_TAC) >>
  `abs (float_to_real y) < 1` by
    (Cases_on `0 <= float_to_real y` >>
     fs [realTheory.abs] >> realLib.REAL_ASM_ARITH_TAC) >>
  metis_tac [integral_float_abs_lt_one_is_zero]
QED

Theorem integral_round_RTN_zero_class:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  0 <= x /\ x < 1 ==>
  float_is_zero
    (integral_round roundTowardNegative x : ('t,'w) float)
Proof
  strip_tac >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  simp [binary_ieeeTheory.integral_round_def,
        binary_ieeeTheory.closest_def] >>
  qabbrev_tac `s = {a : ('t,'w) float |
    float_is_integral a /\ float_to_real a <= x}` >>
  qabbrev_tac `y : ('t,'w) float = closest_such (K T) s x` >>
  `float_plus_zero (:'t # 'w) IN s` by
    (simp [Abbr `s`, IN_DEF] >> realLib.REAL_ASM_ARITH_TAC) >>
  `s <> {}` by metis_tac [pred_setTheory.MEMBER_NOT_EMPTY] >>
  `is_closest s x y` by
    (simp [Abbr `y`] >>
     irule (cj 1 closest_such_properties) >> simp []) >>
  `float_is_integral y /\ float_to_real y <= x` by
    fs [binary_ieeeTheory.is_closest_def, Abbr `s`, IN_DEF] >>
  `abs (float_to_real y - x) <= x` by
    (qpat_x_assum `is_closest s x y`
       (mp_tac o Q.SPEC `float_plus_zero (:'t # 'w)` o cj 2 o
        REWRITE_RULE [binary_ieeeTheory.is_closest_def, IN_DEF]) >>
     simp [Abbr `s`, IN_DEF] >> realLib.REAL_ASM_ARITH_TAC) >>
  `abs (float_to_real y) < 1` by
    (Cases_on `0 <= float_to_real y` >>
     fs [realTheory.abs] >> realLib.REAL_ASM_ARITH_TAC) >>
  metis_tac [integral_float_abs_lt_one_is_zero]
QED

Theorem integral_round_RNA_zero_class:
  -threshold (:'t # 'w) < x /\ x < threshold (:'t # 'w) /\
  abs x < 1 / 2 /\
  abs x <
    abs (float_to_real (float_plus_infinity (:'t # 'w)) - x) /\
  abs x <
    abs (float_to_real (float_minus_infinity (:'t # 'w)) - x) ==>
  float_is_zero
    (integral_round_tiesToAway x : ('t,'w) float)
Proof
  strip_tac >>
  `is_closest integral_round_candidate x
     (integral_round_tiesToAway x : ('t,'w) float)` by
    metis_tac [integral_round_tiesToAway_is_closest] >>
  qabbrev_tac `y : ('t,'w) float = integral_round_tiesToAway x` >>
  `abs (float_to_real y - x) <= abs x` by
    (qpat_x_assum `is_closest integral_round_candidate x y`
       (mp_tac o Q.SPEC `float_plus_zero (:'t # 'w)` o cj 2 o
        REWRITE_RULE [binary_ieeeTheory.is_closest_def, IN_DEF]) >>
     simp [integral_round_candidate_def]) >>
  `integral_round_candidate y` by
    fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  `~float_is_infinite y` by
    (strip_tac >>
     fs [GSYM IN_DEF, binary_ieeeTheory.float_sets] >>
     qpat_x_assum `y = _` SUBST_ALL_TAC >>
     realLib.REAL_ASM_ARITH_TAC) >>
  `float_is_integral y` by fs [integral_round_candidate_def] >>
  `abs (float_to_real y) <=
   abs (float_to_real y - x) + abs x` by
    (mp_tac (Q.SPECL [`float_to_real y - x`, `x`]
       realTheory.ABS_TRIANGLE) >> realLib.REAL_ASM_ARITH_TAC) >>
  irule integral_float_abs_lt_one_is_zero >>
  simp [] >> realLib.REAL_ASM_ARITH_TAC
QED

Theorem integral_floor_closest[local]:
  float_to_real (y : ('t,'w) float) <= x /\
  x < float_to_real y + 1 /\ float_is_integral y ==>
  is_closest {a | float_is_integral a /\ float_to_real a <= x} x y
Proof
  strip_tac >> fs [] >>
  simp [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  rpt strip_tac >>
  `binary_ieee$is_integral (float_to_real y) /\
   binary_ieee$is_integral (float_to_real b)` by
    metis_tac [float_is_integral_to_real] >>
  `float_to_real b <= float_to_real y` by
    (CCONTR_TAC >> fs [] >>
     `1 <= abs (float_to_real b - float_to_real y)` by
       (irule is_integral_separated >> simp [] >>
        realLib.REAL_ASM_ARITH_TAC) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem integral_floor_unique[local]:
  float_to_real (y : ('t,'w) float) <= x /\
  x < float_to_real y + 1 /\ float_is_integral y /\
  ~float_is_zero y /\
  is_closest {a | float_is_integral a /\ float_to_real a <= x} x z ==>
  z = y
Proof
  strip_tac >> fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  `binary_ieee$is_integral (float_to_real z) /\
   binary_ieee$is_integral (float_to_real y)` by
    metis_tac [float_is_integral_to_real] >>
  `float_to_real z <= float_to_real y` by
    (CCONTR_TAC >> fs [] >>
     `1 <= abs (float_to_real z - float_to_real y)` by
       (irule is_integral_separated >> simp [] >>
        realLib.REAL_ASM_ARITH_TAC) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  `abs (float_to_real z - x) <= abs (float_to_real y - x)` by
    (qpat_x_assum
       `!b. float_is_integral b /\ float_to_real b <= x ==>
          abs (float_to_real z - x) <= abs (float_to_real b - x)`
       (qspec_then `y` mp_tac) >> simp []) >>
  `float_to_real z = float_to_real y` by
    (CCONTR_TAC >>
     `1 <= abs (float_to_real z - float_to_real y)` by
       (irule is_integral_separated >> simp []) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  mp_tac (Q.SPECL [`z`, `y`] binary_ieeeTheory.float_to_real_eq) >>
  simp []
QED

Theorem integral_round_RTN_inrange:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  float_to_real (y : ('t,'w) float) <= x /\
  x < float_to_real y + 1 /\ float_is_integral y /\
  ~float_is_zero y ==>
  integral_round roundTowardNegative x = y
Proof
  strip_tac >> fs [] >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  simp [binary_ieeeTheory.integral_round_def,
        binary_ieeeTheory.closest_def,
        binary_ieeeTheory.closest_such_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `y` >> irule integral_floor_closest >> simp [])
  >- metis_tac [integral_floor_unique]
QED

Theorem integral_ceiling_closest[local]:
  float_to_real (y : ('t,'w) float) - 1 < x /\
  x <= float_to_real y /\ float_is_integral y ==>
  is_closest {a | float_is_integral a /\ float_to_real a >= x} x y
Proof
  strip_tac >> fs [] >>
  simp [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  conj_tac >- realLib.REAL_ASM_ARITH_TAC >>
  rpt strip_tac >>
  `binary_ieee$is_integral (float_to_real y) /\
   binary_ieee$is_integral (float_to_real b)` by
    metis_tac [float_is_integral_to_real] >>
  `float_to_real y <= float_to_real b` by
    (CCONTR_TAC >> fs [] >>
     `1 <= abs (float_to_real y - float_to_real b)` by
       (irule is_integral_separated >> simp [] >>
        realLib.REAL_ASM_ARITH_TAC) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem integral_ceiling_unique[local]:
  float_to_real (y : ('t,'w) float) - 1 < x /\
  x <= float_to_real y /\ float_is_integral y /\
  ~float_is_zero y /\
  is_closest {a | float_is_integral a /\ float_to_real a >= x} x z ==>
  z = y
Proof
  strip_tac >> fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  `binary_ieee$is_integral (float_to_real z) /\
   binary_ieee$is_integral (float_to_real y)` by
    metis_tac [float_is_integral_to_real] >>
  `float_to_real y <= float_to_real z` by
    (CCONTR_TAC >> fs [] >>
     `1 <= abs (float_to_real y - float_to_real z)` by
       (irule is_integral_separated >> simp [] >>
        realLib.REAL_ASM_ARITH_TAC) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  `abs (float_to_real z - x) <= abs (float_to_real y - x)` by
    (qpat_x_assum
       `!b. float_is_integral b /\ float_to_real b >= x ==>
          abs (float_to_real z - x) <= abs (float_to_real b - x)`
       (qspec_then `y` mp_tac) >> simp [] >>
     realLib.REAL_ASM_ARITH_TAC) >>
  `float_to_real z = float_to_real y` by
    (CCONTR_TAC >>
     `1 <= abs (float_to_real y - float_to_real z)` by
       (irule is_integral_separated >> simp []) >>
     realLib.REAL_ASM_ARITH_TAC) >>
  mp_tac (Q.SPECL [`z`, `y`] binary_ieeeTheory.float_to_real_eq) >>
  simp []
QED

Theorem integral_round_RTP_inrange:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  float_to_real (y : ('t,'w) float) - 1 < x /\
  x <= float_to_real y /\ float_is_integral y /\
  ~float_is_zero y ==>
  integral_round roundTowardPositive x = y
Proof
  strip_tac >> fs [] >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  simp [binary_ieeeTheory.integral_round_def,
        binary_ieeeTheory.closest_def,
        binary_ieeeTheory.closest_such_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `y` >> irule integral_ceiling_closest >> simp [])
  >- metis_tac [integral_ceiling_unique]
QED

Theorem directed_floor_result_is_closest:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  integral_round roundTowardNegative x = lo /\
  float_is_integral lo /\ float_to_real lo <= x ==>
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a <= x} x lo
Proof
  strip_tac >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  fs [binary_ieeeTheory.integral_round_def,
      binary_ieeeTheory.closest_def] >>
  qpat_x_assum `closest_such (K T) _ x = lo`
    (fn result_eq =>
      rewrite_tac [GSYM result_eq] >>
      irule (cj 1 closest_such_properties) >>
      rewrite_tac [GSYM pred_setTheory.MEMBER_NOT_EMPTY] >>
      qexists_tac `lo` >> simp [IN_DEF])
QED

Theorem directed_ceiling_result_is_closest:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  integral_round roundTowardPositive x = hi /\
  float_is_integral hi /\ float_to_real hi >= x ==>
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a >= x} x hi
Proof
  strip_tac >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  fs [binary_ieeeTheory.integral_round_def,
      binary_ieeeTheory.closest_def] >>
  qpat_x_assum `closest_such (K T) _ x = hi`
    (fn result_eq =>
      rewrite_tac [GSYM result_eq] >>
      irule (cj 1 closest_such_properties) >>
      rewrite_tac [GSYM pred_setTheory.MEMBER_NOT_EMPTY] >>
      qexists_tac `hi` >> simp [IN_DEF])
QED

Theorem integral_round_RNE_certificate[local]:
  -threshold (:'t # 'w) < x /\ x < threshold (:'t # 'w) /\
  is_closest float_is_integral x (y : ('t,'w) float) /\
  (?n. EVEN n /\ abs (float_to_real y) = &n) /\
  (!z. is_closest float_is_integral x z /\
       (?n. EVEN n /\ abs (float_to_real z) = &n) ==> z = y) ==>
  integral_round roundTiesToEven x = y
Proof
  strip_tac >> fs [] >>
  `~(x <= -threshold (:'t # 'w)) /\
   ~(x >= threshold (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  simp [binary_ieeeTheory.integral_round_def,
        binary_ieeeTheory.closest_such_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `y` >> simp [])
  >- metis_tac []
QED

Theorem even_num_reals_separated[local]:
  m <> n ==> 2 <= abs (&(2 * m) - &(2 * n))
Proof
  strip_tac >> Cases_on `m < n`
  >- (`SUC m <= n` by fs [arithmeticTheory.LESS_EQ] >>
      `&(SUC m) <= (&n : real)` by simp [] >>
      `(&(2 * m) : real) = 2 * &m /\
       (&(2 * n) : real) = 2 * &n /\
       (&(SUC m) : real) = &m + 1` by simp [] >>
      `abs (&(2 * m) - &(2 * n)) =
       -(&(2 * m) - &(2 * n))` by
        (irule realTheory.ABS_EQ_NEG' >>
         realLib.REAL_ASM_ARITH_TAC) >>
      realLib.REAL_ASM_ARITH_TAC)
  >- (`n < m` by metis_tac [arithmeticTheory.LESS_CASES_IMP] >>
      `SUC n <= m` by fs [arithmeticTheory.LESS_EQ] >>
      `&(SUC n) <= (&m : real)` by simp [] >>
      `(&(2 * m) : real) = 2 * &m /\
       (&(2 * n) : real) = 2 * &n /\
       (&(SUC n) : real) = &n + 1` by simp [] >>
      `abs (&(2 * m) - &(2 * n)) =
       &(2 * m) - &(2 * n)` by
        (irule realTheory.ABS_REDUCE >>
         realLib.REAL_ASM_ARITH_TAC) >>
      realLib.REAL_ASM_ARITH_TAC)
QED

Theorem even_absolute_reals_separated[local]:
  (?m. EVEN m /\ abs a = &m) /\
  (?n. EVEN n /\ abs b = &n) /\ a <> b ==>
  2 <= abs (a - b)
Proof
  rw [arithmeticTheory.EVEN_EXISTS] >>
  Cases_on `0 <= a` >> Cases_on `0 <= b`
  >- (fs [realTheory.ABS_REDUCE] >>
      irule even_num_reals_separated >>
      CCONTR_TAC >> fs [] >> metis_tac [])
  >- (`b < 0` by realLib.REAL_ASM_ARITH_TAC >>
      `abs b = -b` by metis_tac [realTheory.ABS_EQ_NEG] >>
      fs [realTheory.ABS_REDUCE] >>
      qpat_x_assum `-b = _` (fn th =>
        assume_tac (SIMP_RULE (srw_ss ()) []
          (AP_TERM ``\r : real. -r`` th))) >>
      fs [realTheory.REAL_SUB_RNEG])
  >- (`a < 0` by realLib.REAL_ASM_ARITH_TAC >>
      `abs a = -a` by metis_tac [realTheory.ABS_EQ_NEG] >>
      fs [realTheory.ABS_REDUCE] >>
      qpat_x_assum `-a = _` (fn th =>
        assume_tac (SIMP_RULE (srw_ss ()) []
          (AP_TERM ``\r : real. -r`` th))) >>
      once_rewrite_tac [realTheory.ABS_SUB] >>
      fs [realTheory.REAL_SUB_RNEG])
  >- (`a < 0 /\ b < 0` by realLib.REAL_ASM_ARITH_TAC >>
      `abs a = -a /\ abs b = -b` by
        metis_tac [realTheory.ABS_EQ_NEG] >>
      fs [] >>
      qpat_x_assum `-a = _` (fn th =>
        assume_tac (SIMP_RULE (srw_ss ()) []
          (AP_TERM ``\r : real. -r`` th))) >>
      qpat_x_assum `-b = _` (fn th =>
        assume_tac (SIMP_RULE (srw_ss ()) []
          (AP_TERM ``\r : real. -r`` th))) >>
      fs [realTheory.REAL_SUB_NEG2] >>
      irule even_num_reals_separated >>
      CCONTR_TAC >> fs [] >> metis_tac [])
QED

Theorem integral_candidate_closest_is_integral[local]:
  is_closest integral_round_candidate x
    (y : ('t,'w) float) /\ float_is_integral y ==>
  is_closest float_is_integral x y
Proof
  rw [binary_ieeeTheory.is_closest_def, IN_DEF,
      integral_round_candidate_def] >>
  metis_tac []
QED

(* realLib.REAL_ASM_ARITH_TAC feeds the whole assumption list to the
   arithmetic procedure, which case-splits on every abs and if in it and
   gets exponential in the goals below.  Pass it only the assumptions
   matching the given patterns. *)
fun real_arith_from pats =
  MAP_EVERY (fn p => qpat_x_assum p mp_tac) pats >> realLib.REAL_ARITH_TAC

Theorem even_integral_closest_unique[local]:
  is_closest float_is_integral x (y : ('t,'w) float) /\
  (?n. EVEN n /\ abs (float_to_real y) = &n) /\
  ~float_is_zero y /\
  2 * abs (float_to_real y - x) <= 1 ==>
  !z. is_closest float_is_integral x z /\
      (?n. EVEN n /\ abs (float_to_real z) = &n) ==> z = y
Proof
  strip_tac >> gen_tac >> strip_tac >>
  fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  `abs (float_to_real y - x) <=
   abs (float_to_real z - x) /\
   abs (float_to_real z - x) <=
   abs (float_to_real y - x)` by metis_tac [] >>
  `abs (float_to_real y - float_to_real z) <=
   abs (float_to_real y - x) +
   abs (float_to_real z - x)` by
    (qspec_then `float_to_real y - x`
       (qspec_then `x - float_to_real z` mp_tac)
       realTheory.ABS_TRIANGLE >>
     simp [] >> realLib.REAL_ARITH_TAC) >>
  `float_to_real y = float_to_real z` by
    (CCONTR_TAC >>
     `2 <= abs (float_to_real y - float_to_real z)` by
       (irule even_absolute_reals_separated >> simp []) >>
     real_arith_from
       [`2 <= abs (float_to_real y - float_to_real z)`,
        `abs (float_to_real y - float_to_real z) <=
         abs (float_to_real y - x) + abs (float_to_real z - x)`,
        `abs (float_to_real y - x) <= abs (float_to_real z - x)`,
        `abs (float_to_real z - x) <= abs (float_to_real y - x)`,
        `2 * abs (float_to_real y - x) <= 1`]) >>
  mp_tac (Q.SPECL [`y`, `z`]
    binary_ieeeTheory.float_to_real_eq) >>
  simp []
QED

Theorem integral_round_RNE_nearest:
  -threshold (:'t # 'w) < x /\ x < threshold (:'t # 'w) /\
  float_is_integral (y : ('t,'w) float) /\ ~float_is_zero y /\
  2 * abs (float_to_real y - x) <= 1 /\
  (?n. EVEN n /\ abs (float_to_real y) = &n) /\
  abs (float_to_real y - x) <
    abs (float_to_real (float_plus_infinity (:'t # 'w)) - x) /\
  abs (float_to_real y - x) <
    abs (float_to_real (float_minus_infinity (:'t # 'w)) - x) ==>
  integral_round roundTiesToEven x = y
Proof
  strip_tac >>
  `is_closest integral_round_candidate x y` by
    (irule integral_candidate_nearest >> simp []) >>
  `is_closest float_is_integral x y` by
    (irule integral_candidate_closest_is_integral >> simp []) >>
  irule integral_round_RNE_certificate >> simp [] >>
  metis_tac [even_integral_closest_unique]
QED

(* When the two directed integral rounds expose distinct neighboring
   candidates, a strict distance comparison makes the closest integral
   record unique.  This is the coarse-spacing path: it never rounds a
   mathematical integer and then rounds that result a second time. *)
Theorem integral_round_RNE_from_directed_lower:
  -threshold (:'t # 'w) < x /\ x < threshold (:'t # 'w) /\
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a <= x} x lo /\
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a >= x} x hi /\
  float_is_integral lo /\ float_to_real lo <= x /\
  float_is_integral hi /\ float_to_real hi >= x /\
  ~float_is_zero lo /\
  abs (float_to_real lo - x) < abs (float_to_real hi - x) /\
  (?n. EVEN n /\ abs (float_to_real lo) = &n) ==>
  integral_round roundTiesToEven x = lo
Proof
  strip_tac >>
  irule integral_round_RNE_certificate >> simp [] >>
  conj_tac
  >- (fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
      rpt strip_tac >>
      Cases_on `float_to_real z <= x`
      >- (qpat_x_assum
            `!b. float_is_integral b /\ float_to_real b <= x ==> _`
            (qspec_then `z` mp_tac) >>
          qpat_x_assum `!b. float_is_integral b ==> _`
            (qspec_then `lo` mp_tac) >>
          mp_tac (Q.SPECL [`lo`, `z`]
            binary_ieeeTheory.float_to_real_eq) >>
          simp [] >> rpt strip_tac >> sym_tac >>
          qpat_x_assum
            `float_to_real lo = float_to_real z <=> lo = z`
            (irule o iffLR) >>
          real_arith_from
            [`abs (float_to_real lo - x) <= abs (float_to_real z - x)`,
             `abs (float_to_real z - x) <= abs (float_to_real lo - x)`,
             `float_to_real z <= x`, `float_to_real lo <= x`])
      >- (qpat_x_assum
            `!b. float_is_integral b /\ float_to_real b >= x ==> _`
            (qspec_then `z` mp_tac) >>
          qpat_x_assum `!b. float_is_integral b ==> _`
            (qspec_then `lo` mp_tac) >>
          simp [] >>
          real_arith_from
            [`~(float_to_real z <= x)`, `float_is_integral z`,
             `float_is_integral lo`,
             `abs (float_to_real lo - x) < abs (float_to_real hi - x)`])) >>
  (fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
   rpt strip_tac >>
   Cases_on `float_to_real b <= x`
   >- (qpat_x_assum
         `!c. float_is_integral c /\ float_to_real c <= x ==> _`
         (qspec_then `b` mp_tac) >>
       simp [])
   >- (qpat_x_assum
         `!c. float_is_integral c /\ float_to_real c >= x ==> _`
         (qspec_then `b` mp_tac) >>
       simp [] >>
       real_arith_from
         [`~(float_to_real b <= x)`, `float_is_integral b`,
          `abs (float_to_real lo - x) < abs (float_to_real hi - x)`]))
QED

Theorem integral_round_RNE_from_directed_upper:
  -threshold (:'t # 'w) < x /\ x < threshold (:'t # 'w) /\
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a <= x} x lo /\
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a >= x} x hi /\
  float_is_integral lo /\ float_to_real lo <= x /\
  float_is_integral hi /\ float_to_real hi >= x /\
  ~float_is_zero hi /\
  abs (float_to_real hi - x) < abs (float_to_real lo - x) /\
  (?n. EVEN n /\ abs (float_to_real hi) = &n) ==>
  integral_round roundTiesToEven x = hi
Proof
  strip_tac >>
  irule integral_round_RNE_certificate >> simp [] >>
  conj_tac
  >- (fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
      rpt strip_tac >>
      Cases_on `x <= float_to_real z`
      >- (qpat_x_assum
            `!b. float_is_integral b /\ float_to_real b >= x ==> _`
            (qspec_then `z` mp_tac) >>
          qpat_x_assum `!b. float_is_integral b ==> _`
            (qspec_then `hi` mp_tac) >>
          mp_tac (Q.SPECL [`hi`, `z`]
            binary_ieeeTheory.float_to_real_eq) >>
          simp [realTheory.real_ge] >> rpt strip_tac >> sym_tac >>
          qpat_x_assum
            `float_to_real hi = float_to_real z <=> hi = z`
            (irule o iffLR) >>
          real_arith_from
            [`abs (float_to_real hi - x) <= abs (float_to_real z - x)`,
             `abs (float_to_real z - x) <= abs (float_to_real hi - x)`,
             `x <= float_to_real z`, `float_to_real hi >= x`])
      >- (qpat_x_assum
            `!b. float_is_integral b /\ float_to_real b <= x ==> _`
            (qspec_then `z` mp_tac) >>
          qpat_x_assum `!b. float_is_integral b ==> _`
            (qspec_then `hi` mp_tac) >>
          simp [] >>
          real_arith_from
            [`~(x <= float_to_real z)`, `float_is_integral z`,
             `float_is_integral hi`,
             `abs (float_to_real hi - x) < abs (float_to_real lo - x)`])) >>
  (fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
   rpt strip_tac >>
   Cases_on `x <= float_to_real b`
   >- (qpat_x_assum
         `!c. float_is_integral c /\ float_to_real c >= x ==> _`
         (qspec_then `b` mp_tac) >>
       simp [] >>
       real_arith_from [`x <= float_to_real b`, `float_is_integral b`])
   >- (qpat_x_assum
         `!c. float_is_integral c /\ float_to_real c <= x ==> _`
         (qspec_then `b` mp_tac) >>
       simp [] >>
       real_arith_from
         [`~(x <= float_to_real b)`, `float_is_integral b`,
          `abs (float_to_real hi - x) < abs (float_to_real lo - x)`]))
QED

Theorem integral_float_is_finite[local]:
  float_is_integral (y : ('t,'w) float) ==> float_is_finite y
Proof
  fs [binary_ieeeTheory.float_is_integral_def,
      binary_ieeeTheory.float_is_finite_def] >>
  Cases_on `float_value y` >> fs []
QED

Theorem integral_float_within_largest[local]:
  float_is_integral (y : ('t,'w) float) ==>
  -largest (:'t # 'w) <= float_to_real y /\
  float_to_real y <= largest (:'t # 'w)
Proof
  strip_tac >> drule integral_float_is_finite >> strip_tac >>
  drule lift_ieeeTheory.float_to_real_finite >>
  Cases_on `0 <= float_to_real y` >>
  fs [realTheory.abs] >> realLib.REAL_ASM_ARITH_TAC
QED

Theorem directed_round_floor_integral_closest[local]:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  round roundTowardNegative x = (y : ('t,'w) float) /\
  float_is_integral y /\ float_to_real y <= x ==>
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a <= x} x y
Proof
  strip_tac >>
  `float_is_finite y` by metis_tac [integral_float_is_finite] >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  `is_closest
     {a : ('t,'w) float |
        float_is_finite a /\ float_to_real a <= x} x y` by
    (fs [binary_ieeeTheory.round_def,
         binary_ieeeTheory.closest_def] >>
     qpat_x_assum `closest_such (K T) _ x = y`
       (fn result_eq =>
         rewrite_tac [GSYM result_eq] >>
         irule (cj 1 closest_such_properties) >>
         rewrite_tac [GSYM pred_setTheory.MEMBER_NOT_EMPTY] >>
         qexists_tac `y` >> simp [IN_DEF])) >>
  fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  rpt strip_tac >> first_x_assum irule >>
  simp [] >> metis_tac [integral_float_is_finite]
QED

Theorem directed_round_ceiling_integral_closest[local]:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  round roundTowardPositive x = (y : ('t,'w) float) /\
  float_is_integral y /\ float_to_real y >= x ==>
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a >= x} x y
Proof
  strip_tac >>
  `float_is_finite y` by metis_tac [integral_float_is_finite] >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  `is_closest
     {a : ('t,'w) float |
        float_is_finite a /\ float_to_real a >= x} x y` by
    (fs [binary_ieeeTheory.round_def,
         binary_ieeeTheory.closest_def] >>
     qpat_x_assum `closest_such (K T) _ x = y`
       (fn result_eq =>
         rewrite_tac [GSYM result_eq] >>
         irule (cj 1 closest_such_properties) >>
         rewrite_tac [GSYM pred_setTheory.MEMBER_NOT_EMPTY] >>
         qexists_tac `y` >> simp [IN_DEF])) >>
  fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  rpt strip_tac >> first_x_assum irule >>
  simp [] >> metis_tac [integral_float_is_finite]
QED

Theorem directed_floor_integral_closest_unique[local]:
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a <= x} x y /\
  ~float_is_zero y /\
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a <= x} x z ==>
  z = y
Proof
  strip_tac >> fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  `abs (float_to_real y - x) <= abs (float_to_real z - x) /\
   abs (float_to_real z - x) <= abs (float_to_real y - x)` by
    metis_tac [] >>
  `float_to_real z = float_to_real y` by
    (Cases_on `0 <= float_to_real z - x` >>
     Cases_on `0 <= float_to_real y - x` >>
     fs [realTheory.abs] >> realLib.REAL_ASM_ARITH_TAC) >>
  mp_tac (Q.SPECL [`z`, `y`] binary_ieeeTheory.float_to_real_eq) >>
  simp []
QED

Theorem directed_ceiling_integral_closest_unique[local]:
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a >= x} x y /\
  ~float_is_zero y /\
  is_closest
    {a : ('t,'w) float |
       float_is_integral a /\ float_to_real a >= x} x z ==>
  z = y
Proof
  strip_tac >> fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  `abs (float_to_real y - x) <= abs (float_to_real z - x) /\
   abs (float_to_real z - x) <= abs (float_to_real y - x)` by
    metis_tac [] >>
  `float_to_real z = float_to_real y` by
    (Cases_on `0 <= float_to_real z - x` >>
     Cases_on `0 <= float_to_real y - x` >>
     fs [realTheory.abs] >> realLib.REAL_ASM_ARITH_TAC) >>
  mp_tac (Q.SPECL [`z`, `y`] binary_ieeeTheory.float_to_real_eq) >>
  simp []
QED

Theorem integral_round_RTN_from_float_round:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  round roundTowardNegative x = (y : ('t,'w) float) /\
  float_is_integral y /\ float_to_real y <= x /\
  ~float_is_zero y ==>
  integral_round roundTowardNegative x = y
Proof
  strip_tac >>
  `is_closest
     {a : ('t,'w) float |
        float_is_integral a /\ float_to_real a <= x} x y` by
    (irule directed_round_floor_integral_closest >> simp []) >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  simp [binary_ieeeTheory.integral_round_def,
        binary_ieeeTheory.closest_def,
        binary_ieeeTheory.closest_such_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `y` >> simp [])
  >- metis_tac [directed_floor_integral_closest_unique]
QED

Theorem integral_round_RTP_from_float_round:
  -largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w) /\
  round roundTowardPositive x = (y : ('t,'w) float) /\
  float_is_integral y /\ float_to_real y >= x /\
  ~float_is_zero y ==>
  integral_round roundTowardPositive x = y
Proof
  strip_tac >>
  `is_closest
     {a : ('t,'w) float |
        float_is_integral a /\ float_to_real a >= x} x y` by
    (irule directed_round_ceiling_integral_closest >> simp []) >>
  `~(x < -largest (:'t # 'w)) /\
   ~(x > largest (:'t # 'w))` by realLib.REAL_ASM_ARITH_TAC >>
  simp [binary_ieeeTheory.integral_round_def,
        binary_ieeeTheory.closest_def,
        binary_ieeeTheory.closest_such_def] >>
  SELECT_ELIM_TAC >> conj_tac
  >- (qexists_tac `y` >> simp [])
  >- metis_tac [directed_ceiling_integral_closest_unique]
QED

Theorem above_largest_integral_closest[local]:
  largest (:'t # 'w) < x /\
  float_is_integral (y : ('t,'w) float) /\
  float_to_real y = largest (:'t # 'w) ==>
  is_closest float_is_integral x y
Proof
  strip_tac >>
  simp [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  rpt strip_tac >>
  drule integral_float_within_largest >>
  Cases_on `0 <= float_to_real b - x` >>
  Cases_on `0 <= float_to_real y - x` >>
  fs [realTheory.abs] >> realLib.REAL_ASM_ARITH_TAC
QED

Theorem above_largest_integral_closest_unique[local]:
  largest (:'t # 'w) < x /\
  float_is_integral (y : ('t,'w) float) /\
  float_to_real y = largest (:'t # 'w) /\
  ~float_is_zero y /\
  is_closest float_is_integral x z ==>
  z = y
Proof
  strip_tac >>
  fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  drule integral_float_within_largest >> strip_tac >>
  qpat_x_assum `!b. float_is_integral b ==> _`
    (qspec_then `y` mp_tac) >> simp [] >> strip_tac >>
  `float_to_real z = float_to_real y` by
    (Cases_on `0 <= float_to_real z - x` >>
     Cases_on `0 <= float_to_real y - x` >>
     fs [realTheory.abs] >> realLib.REAL_ASM_ARITH_TAC) >>
  mp_tac (Q.SPECL [`z`, `y`] binary_ieeeTheory.float_to_real_eq) >>
  simp []
QED

Theorem below_minus_largest_integral_closest[local]:
  x < -largest (:'t # 'w) /\
  float_is_integral (y : ('t,'w) float) /\
  float_to_real y = -largest (:'t # 'w) ==>
  is_closest float_is_integral x y
Proof
  strip_tac >>
  simp [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  rpt strip_tac >>
  drule integral_float_within_largest >>
  Cases_on `0 <= float_to_real b - x` >>
  Cases_on `0 <= float_to_real y - x` >>
  fs [realTheory.abs] >> realLib.REAL_ASM_ARITH_TAC
QED

Theorem below_minus_largest_integral_closest_unique[local]:
  x < -largest (:'t # 'w) /\
  float_is_integral (y : ('t,'w) float) /\
  float_to_real y = -largest (:'t # 'w) /\
  ~float_is_zero y /\
  is_closest float_is_integral x z ==>
  z = y
Proof
  strip_tac >>
  fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  drule integral_float_within_largest >> strip_tac >>
  qpat_x_assum `!b. float_is_integral b ==> _`
    (qspec_then `y` mp_tac) >> simp [] >> strip_tac >>
  `float_to_real z = float_to_real y` by
    (Cases_on `0 <= float_to_real z - x` >>
     Cases_on `0 <= float_to_real y - x` >>
     fs [realTheory.abs] >> realLib.REAL_ASM_ARITH_TAC) >>
  mp_tac (Q.SPECL [`z`, `y`] binary_ieeeTheory.float_to_real_eq) >>
  simp []
QED

Theorem integral_round_RNE_just_below_overflow:
  largest (:'t # 'w) < x /\ x < threshold (:'t # 'w) /\
  float_is_integral (y : ('t,'w) float) /\
  float_to_real y = largest (:'t # 'w) /\ ~float_is_zero y /\
  (?n. EVEN n /\ abs (float_to_real y) = &n) ==>
  integral_round roundTiesToEven x = y
Proof
  strip_tac >> irule integral_round_RNE_certificate >> simp [] >>
  conj_tac
  >- (rpt strip_tac >>
      metis_tac [above_largest_integral_closest_unique])
  >- (conj_tac
      >- (`0 <= largest (:'t # 'w)` by simp [] >>
          `0 < threshold (:'t # 'w)` by simp [] >>
          realLib.REAL_ASM_ARITH_TAC)
      >- (irule above_largest_integral_closest >> simp []))
QED

Theorem integral_round_RNE_just_above_underflow:
  -threshold (:'t # 'w) < x /\ x < -largest (:'t # 'w) /\
  float_is_integral (y : ('t,'w) float) /\
  float_to_real y = -largest (:'t # 'w) /\ ~float_is_zero y /\
  (?n. EVEN n /\ abs (float_to_real y) = &n) ==>
  integral_round roundTiesToEven x = y
Proof
  strip_tac >> irule integral_round_RNE_certificate >> simp [] >>
  conj_tac
  >- (rpt strip_tac >>
      metis_tac [below_minus_largest_integral_closest_unique])
  >- (conj_tac
      >- (`0 <= largest (:'t # 'w)` by simp [] >>
          `0 < threshold (:'t # 'w)` by simp [] >>
          realLib.REAL_ASM_ARITH_TAC)
      >- (irule below_minus_largest_integral_closest >> simp []))
QED

Theorem integral_distance_compare[local]:
  binary_ieee$is_integral a /\ binary_ieee$is_integral b /\
  a <> b /\ 2 * abs (a - x) <= 1 ==>
  abs (a - x) <= abs (b - x) /\
  (abs (b - x) <= abs (a - x) ==> 2 * abs (a - x) = 1)
Proof
  strip_tac >>
  `1 <= abs (a - b)` by metis_tac [is_integral_separated] >>
  `abs (a - b) <= abs (a - x) + abs (b - x)` by
    (mp_tac (Q.SPECL [`a - x`, `x - b`] realTheory.ABS_TRIANGLE) >>
     realLib.REAL_ARITH_TAC) >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem integral_round_RNE_strict_value:
  -threshold (:'t # 'w) < x /\ x < threshold (:'t # 'w) /\
  float_is_integral (y : ('t,'w) float) /\
  2 * abs (float_to_real y - x) < 1 ==>
  float_to_real (integral_round roundTiesToEven x : ('t,'w) float) =
  float_to_real y
Proof
  strip_tac >>
  `~(x <= -threshold (:'t # 'w)) /\ ~(x >= threshold (:'t # 'w))`
    by realLib.REAL_ASM_ARITH_TAC >>
  simp [binary_ieeeTheory.integral_round_def] >>
  qabbrev_tac `z : ('t,'w) float = closest_such
    (\a. ?n. EVEN n /\ abs (float_to_real a) = &n)
    float_is_integral x` >>
  `(float_is_integral : ('t,'w) float -> bool) <> {}` by
    (simp [pred_setTheory.EXTENSION, IN_DEF] >> qexists_tac `y` >> simp []) >>
  `is_closest float_is_integral x z` by
    (simp [Abbr `z`] >> irule (cj 1 closest_such_properties) >> simp []) >>
  fs [binary_ieeeTheory.is_closest_def, IN_DEF] >>
  `abs (float_to_real z - x) <= abs (float_to_real y - x)` by metis_tac [] >>
  CCONTR_TAC >>
  `2 * abs (float_to_real y - x) = 1` by
    metis_tac [integral_distance_compare, float_is_integral_to_real,
               realTheory.REAL_LT_IMP_LE] >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem integral_round_RNE_strict:
  -threshold (:'t # 'w) < x /\ x < threshold (:'t # 'w) /\
  float_is_integral (y : ('t,'w) float) /\ ~float_is_zero y /\
  2 * abs (float_to_real y - x) < 1 ==>
  integral_round roundTiesToEven x = y
Proof
  metis_tac [integral_round_RNE_strict_value,
             binary_ieeeTheory.float_to_real_eq]
QED

val _ = intLib.deprecate_int ();

Theorem integral_floor_fraction[local]:
  0 <= f /\ f < 1 ==> INT_FLOOR (&q + f) = &q
Proof
  REWRITE_TAC [INT_FLOOR, real_of_int_add, real_of_int_num] >>
  realLib.REAL_ARITH_TAC
QED

Theorem integral_ceiling_fraction[local]:
  0 <= f /\ f < 1 ==>
   INT_CEILING (&q + f) = &(q + if f = 0 then 0 else 1)
Proof
  strip_tac >> Cases_on `f = 0` >> gvs[] >>
  REWRITE_TAC [INT_CEILING', real_of_int_num, GSYM REAL_OF_NUM_ADD] >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem integral_half_scale[local]:
  !f:real.
   (f < 1 / 2 <=> 2 * f < 1) /\
   (f = 1 / 2 <=> 2 * f = 1) /\
   (1 / 2 < f <=> 1 < 2 * f)
Proof
  gen_tac >>
  `0 < (2:real) /\ 2 <> (0:real)` by simp[] >>
  metis_tac[REAL_LT_LMUL, REAL_EQ_LMUL, HALF_CANCEL]
QED

Theorem integral_remainder_half[local]:
  0 < d ==>
   (&r / &d < (1/2:real) <=> 2 * r < d) /\
   (&r / &d = (1/2:real) <=> 2 * r = d) /\
   ((1/2:real) < &r / &d <=> d < 2 * r)
Proof
  strip_tac >>
  `0 < (&d:real)` by simp[] >>
  `2 * (&r / &d) = (&(2*r) / &d : real)` by
    simp[real_div, REAL_MUL_ASSOC, REAL_OF_NUM_MUL] >>
  `(&(2*r) / &d < (1:real) <=> 2 * r < d) /\
   (&(2*r) / &d = (1:real) <=> 2 * r = d) /\
   ((1:real) < &(2*r) / &d <=> d < 2 * r)` by
    asm_simp_tac std_ss [REAL_LT_LDIV_EQ, REAL_EQ_LDIV_EQ,
        REAL_LT_RDIV_EQ, REAL_MUL_LID, REAL_OF_NUM_LT, REAL_INJ] >>
  mp_tac (Q.SPEC `(&r / &d : real)` integral_half_scale) >>
  asm_rewrite_tac[]
QED

Theorem smt_real_to_int_exact_integer:
  smt_real_to_int mode (real_of_int z) = z
Proof
  `INT_FLOOR (real_of_int z) = z` by
    (REWRITE_TAC [INT_FLOOR, real_of_int_add] >> simp[]) >>
  `INT_CEILING (real_of_int z) = z` by
    (REWRITE_TAC [INT_CEILING', real_of_int_add] >> simp[]) >>
  Cases_on `mode` >>
  simp[smt_real_to_int_def, smt_nearest_integer_def,
       smt_integer_ties_to_away_def]
QED

Theorem smt_real_to_int_quotient_positive[local]:
  r < d ==>
   smt_real_to_int mode (&q + &r / &d) =
   &(smtfp_circuit_round mode 0w q r d)
Proof
  strip_tac >>
  `0 < d` by decide_tac >>
  `0 < (&d:real)` by simp[] >>
  `0 <= (&r / &d : real) /\ &r / &d < (1:real)` by
    (conj_tac >- (irule REAL_LE_DIV >> simp[]) >>
     irule REAL_LT_1 >> simp[]) >>
  `INT_FLOOR (&q + &r / &d) = &q` by metis_tac[integral_floor_fraction] >>
  `INT_CEILING (&q + &r / &d) = &(q + if r = 0 then 0 else 1)` by
    (mp_tac (Q.INST [`f` |-> `(&r / &d : real)`] integral_ceiling_fraction) >>
     simp[REAL_DIV_ZERO]) >>
  `(&r / &d < (1/2:real) <=> 2 * r < d) /\
   (&r / &d = (1/2:real) <=> 2 * r = d) /\
   ((1/2:real) < &r / &d <=> d < 2 * r)` by
    metis_tac [integral_remainder_half] >>
  `(&q + &r / &d - &q : real) = &r / &d` by simp[REAL_ADD_SUB] >>
  `~((&q + &r / &d : real) < 0)` by
    (rewrite_tac [REAL_NOT_LT] >> irule REAL_LE_ADD >> simp[]) >>
  `abs (&r / &d : real) = &r / &d` by simp[ABS_REFL] >>
  Cases_on `r = 0` >>
  Cases_on `mode` >>
  asm_simp_tac std_ss [smt_real_to_int_def, smt_nearest_integer_def,
     smt_integer_ties_to_away_def, smtfp_circuit_round_def,
     smtfp_circuit_round_up_def, INT_ABS_NUM, NUM_OF_INT, EVEN_ODD,
     real_of_int_num, LET_THM, ADD_CLAUSES] >>
  BasicProvers.EVERY_CASE_TAC >> fs[] >> metis_tac[]
QED

Theorem smt_real_to_int_quotient_negative[local]:
  r < d ==>
   smt_real_to_int mode (-(&q + &r / &d)) =
   -&(smtfp_circuit_round mode 1w q r d)
Proof
  strip_tac >>
  Cases_on `r = 0` >-
    (fs[] >> rewrite_tac [GSYM real_of_int_num, GSYM real_of_int_neg] >>
     simp[smt_real_to_int_exact_integer]) >>
  `0 < d /\ 0 < r` by decide_tac >>
  qabbrev_tac `f = (&r / &d : real)` >>
  `0 < f /\ f < 1` by
    (qunabbrev_tac `f` >> conj_tac >- (irule REAL_LT_DIV >> simp[]) >>
     irule REAL_LT_1 >> simp[]) >>
  `0 <= f /\ f <> 0` by realLib.REAL_ASM_ARITH_TAC >>
  `INT_FLOOR (&q + f) = &q` by metis_tac[integral_floor_fraction] >>
  `INT_CEILING (&q + f) = &(q + 1)` by
    (mp_tac integral_ceiling_fraction >> asm_rewrite_tac[]) >>
  `-(&q + f) < (0:real)` by
    (simp [REAL_NEG_LT0] >> realLib.REAL_ASM_ARITH_TAC) >>
  `-(&q + f) - -&(q + 1) = (1 - f : real)` by
    (rewrite_tac [GSYM REAL_OF_NUM_ADD] >> realLib.REAL_ARITH_TAC) >>
  `-(&q + f) - -&q = (-f:real)` by realLib.REAL_ARITH_TAC >>
  `abs f = f /\ abs (1 - f) = (1 - f : real)` by
    (simp[ABS_REFL] >> realLib.REAL_ASM_ARITH_TAC) >>
  `((1:real) - f < 1 / 2 <=> 1 / 2 < f) /\
    ((1:real) - f = 1 / 2 <=> f = 1 / 2)` by
    (mp_tac ONE_MINUS_HALF >> realLib.REAL_ARITH_TAC) >>
  `(f < (1/2:real) <=> 2 * r < d) /\
   (f = (1/2:real) <=> 2 * r = d) /\
   ((1/2:real) < f <=> d < 2 * r)` by
    (simp[Abbr `f`] >> metis_tac[integral_remainder_half]) >>
  Cases_on `mode` >>
  asm_simp_tac std_ss [smt_real_to_int_def, smt_nearest_integer_def,
     smt_integer_ties_to_away_def, smtfp_circuit_round_def,
     smtfp_circuit_round_up_def, INT_FLOOR_NEG, INT_CEILING_NEG,
     real_of_int_neg, real_of_int_num, INT_ABS_NEG, INT_ABS_NUM, NUM_OF_INT,
     EVEN_ADD, EVEN_ODD, ABS_NEG, LET_THM, ADD_CLAUSES] >>
  BasicProvers.EVERY_CASE_TAC >> fs[ODD_ADD] >> metis_tac[]
QED

Theorem integral_quotient_value:
  0 < d ==>
    (&m / &d : real) = &(m DIV d) + &(m MOD d) / &d
Proof
  strip_tac >>
  `m DIV d * d + m MOD d = m` by metis_tac[DIVISION] >>
  `(&(m DIV d) * &d + &(m MOD d) : real) = &m` by
    simp[REAL_OF_NUM_MUL, REAL_OF_NUM_ADD] >>
  `0 < (&d:real)` by simp[] >>
  asm_simp_tac std_ss
    [REAL_EQ_LDIV_EQ, REAL_ADD_RDISTRIB, REAL_DIV_RMUL, REAL_POS_NZ]
QED

Theorem smt_real_to_int_quotient:
  0 < d ==>
   smt_real_to_int mode
     (if s = 0w then (&m / &d : real) else -(&m / &d)) =
   let n = smtfp_circuit_round mode s (m DIV d) (m MOD d) d in
   if s = 0w then &n else -&n
Proof
  strip_tac >>
  `m MOD d < d` by simp[MOD_LESS] >>
  `(&m / &d : real) = &(m DIV d) + &(m MOD d) / &d` by
    metis_tac[integral_quotient_value] >>
  wordsLib.Cases_on_word_value `s` >>
  asm_simp_tac std_ss
    [LET_THM, smt_real_to_int_quotient_positive,
     smt_real_to_int_quotient_negative,
     wordsLib.WORD_DECIDE ``(1w : word1) <> 0w``]
QED

(* The local rounding intervals distinguish the adjacent integers.
   The nearest candidates must also beat the two virtual infinity
   endpoints used by the underlying IEEE rounding operation. *)
Definition integral_choice_bounds_def:
  integral_choice_bounds mode (x : real) (y : real) <=>
   case mode of
      RNE => 2 * abs (y - x) <= 1 /\
             (2 * abs (y - x) = 1 ==> ?n. EVEN n /\ abs y = &n)
    | RNA => 2 * abs (y - x) <= 1 /\
             (2 * abs (y - x) = 1 ==> abs x <= abs y)
    | RTP => y - 1 < x /\ x <= y
    | RTN => y <= x /\ x < y + 1
    | RTZ => abs y <= abs x /\ abs x < abs y + 1 /\
             ((0 <= x /\ 0 <= y) \/ (x <= 0 /\ y <= 0))
End

Theorem integral_nonzero_input[local]:
  float_is_integral (y : ('t,'w) float) /\ ~float_is_zero y /\
  2 * abs (float_to_real y - x) <= 1 ==> x <> 0
Proof
  strip_tac >>
  `1 <= abs (float_to_real y)` by
    metis_tac [integral_float_abs_lt_one_is_zero, REAL_NOT_LT] >>
  strip_tac >>
  qpat_x_assum `2 * abs (float_to_real y - x) <= 1` mp_tac >>
  qpat_x_assum `1 <= abs (float_to_real y)` mp_tac >>
  asm_rewrite_tac [REAL_SUB_RZERO] >> realLib.REAL_ARITH_TAC
QED

Theorem integral_choice_RNA_value[local]:
  -threshold (:'t # 'w) < x /\ x < threshold (:'t # 'w) /\
  float_is_integral (y : ('t,'w) float) /\
  2 * abs (float_to_real y - x) <= 1 /\
  (2 * abs (float_to_real y - x) = 1 ==> abs x <= abs (float_to_real y)) /\
  abs (float_to_real y - x) <
    abs (float_to_real (float_plus_infinity (:'t # 'w)) - x) /\
  abs (float_to_real y - x) <
    abs (float_to_real (float_minus_infinity (:'t # 'w)) - x) ==>
  float_to_real (integral_round_tiesToAway x : ('t,'w) float) =
  float_to_real y
Proof
  strip_tac >> Cases_on `float_is_zero y`
  >- (fs [binary_ieeeTheory.float_is_zero_to_real, ABS_NEG] >>
      irule (iffLR binary_ieeeTheory.float_is_zero_to_real) >>
      irule integral_round_RNA_zero_class >> simp [] >>
      qpat_x_assum `2 * abs x <= 1` mp_tac >>
      qpat_x_assum `2 * abs x = 1 ==> abs x <= 0` mp_tac >>
      realLib.REAL_ARITH_TAC) >>
  `x <> 0` by (irule integral_nonzero_input >> metis_tac []) >>
  Cases_on `2 * abs (float_to_real y - x) = 1`
  >- (`integral_round_tiesToAway x = y` by
       (irule integral_round_tiesToAway_nearest >> simp []) >> simp []) >>
  `2 * abs (float_to_real y - x) < 1` by metis_tac [REAL_LT_LE] >>
  `integral_round_tiesToAway x = y` by
    (irule integral_round_tiesToAway_strict_nearest >> simp []) >>
  simp []
QED

Theorem integral_choice_RTZ_bracket[local]:
  abs (y : real) <= abs x /\ abs x < abs y + 1 /\
  ((0 <= x /\ 0 <= y) \/ (x <= 0 /\ y <= 0)) /\ y <> 0 ==>
  (0 < y /\ y <= x /\ x < y + 1) \/
  (y < 0 /\ y - 1 < x /\ x <= y)
Proof
  realLib.REAL_ARITH_TAC
QED

Theorem integral_choice_value[local]:
  abs x <= largest (:'t # 'w) /\ float_is_integral (y : ('t,'w) float) /\
  integral_choice_bounds mode x (float_to_real y) /\
  ((mode = RNE \/ mode = RNA) ==>
   abs (float_to_real y - x) <
     abs (float_to_real (float_plus_infinity (:'t # 'w)) - x) /\
   abs (float_to_real y - x) <
     abs (float_to_real (float_minus_infinity (:'t # 'w)) - x)) ==>
  float_to_real (smt_integral_round mode x : ('t,'w) float) =
  float_to_real y
Proof
  strip_tac >>
  `-largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w)` by
    fs [ABS_BOUNDS] >>
  `-threshold (:'t # 'w) < x /\ x < threshold (:'t # 'w)` by
    (rewrite_tac [GSYM ABS_BOUNDS_LT] >>
     metis_tac [REAL_LET_TRANS, binary_ieeeTheory.largest_lt_threshold]) >>
  Cases_on `mode` >> fs [smt_integral_round_def, integral_choice_bounds_def]
  >- (Cases_on `2 * abs (float_to_real y - x) = 1`
      >- (Cases_on `float_is_zero y`
          >- (fs [binary_ieeeTheory.float_is_zero_to_real, ABS_NEG] >>
              irule (iffLR binary_ieeeTheory.float_is_zero_to_real) >>
              irule integral_round_RNE_zero_class >> simp [] >>
              qpat_x_assum `2 * abs x <= 1` mp_tac >>
              realLib.REAL_ARITH_TAC) >>
          `integral_round roundTiesToEven x = y` by
            (irule integral_round_RNE_nearest >> simp []) >> simp []) >>
      `2 * abs (float_to_real y - x) < 1` by metis_tac [REAL_LT_LE] >>
      irule integral_round_RNE_strict_value >> simp [])
  >- (irule integral_choice_RNA_value >> simp [])
  >- (Cases_on `float_is_zero y`
      >- (fs [binary_ieeeTheory.float_is_zero_to_real] >>
          irule (iffLR binary_ieeeTheory.float_is_zero_to_real) >>
          irule integral_round_RTP_zero_class >> simp []) >>
      `integral_round roundTowardPositive x = y` by
        (irule integral_round_RTP_inrange >> simp []) >> simp [])
  >- (Cases_on `float_is_zero y`
      >- (fs [binary_ieeeTheory.float_is_zero_to_real] >>
          irule (iffLR binary_ieeeTheory.float_is_zero_to_real) >>
          irule integral_round_RTN_zero_class >> simp []) >>
      `integral_round roundTowardNegative x = y` by
        (irule integral_round_RTN_inrange >> simp []) >> simp []) >>
  (Cases_on `float_is_zero y`
   >- (fs [binary_ieeeTheory.float_is_zero_to_real] >>
       irule (iffLR binary_ieeeTheory.float_is_zero_to_real) >>
       irule integral_round_RTZ_zero_class >> simp []) >>
   `(0 < float_to_real y /\ float_to_real y <= x /\
     x < float_to_real y + 1) \/
    (float_to_real y < 0 /\ float_to_real y - 1 < x /\
     x <= float_to_real y)` by
     (irule integral_choice_RTZ_bracket >>
      fs [binary_ieeeTheory.float_is_zero_to_real]) >>
   `integral_round roundTowardZero x = y` by
     metis_tac [integral_round_RTZ_positive, integral_round_RTZ_negative] >>
   simp [])
QED

Theorem integral_restore_value[local]:
  x.Sign = y.Sign /\ float_to_real z = float_to_real y ==>
  smt_float_restore_zero_sign (x : ('t,'w) float) z = y
Proof
  strip_tac >> Cases_on `float_is_zero y`
  >- (`float_is_zero z` by
        metis_tac [binary_ieeeTheory.float_is_zero_to_real] >>
      `y = float_plus_zero (:'t # 'w) \/ y = float_minus_zero (:'t # 'w)` by
        metis_tac [binary_ieeeTheory.float_is_zero_to_real,
                   binary_ieeePropsTheory.float_to_real_EQ0_cases] >>
      fs [smt_float_restore_zero_sign_def,
          binary_ieeeTheory.float_plus_zero_def,
          binary_ieeeTheory.float_minus_zero_def,
          binary_ieeeTheory.float_negate_def]) >>
  `z = y` by metis_tac [binary_ieeeTheory.float_to_real_eq] >>
  simp [smt_float_restore_zero_sign_def]
QED

Theorem smt_float_round_to_integral_candidate:
  float_value (x : ('t,'w) float) = Float r /\
  float_is_finite y /\ x.Sign = y.Sign /\
  float_to_real y = real_of_int (smt_real_to_int mode r) /\
  integral_choice_bounds mode r (float_to_real y) /\
  ((mode = RNE \/ mode = RNA) ==>
   abs (float_to_real y - r) <
     abs (float_to_real (float_plus_infinity (:'t # 'w)) - r) /\
   abs (float_to_real y - r) <
     abs (float_to_real (float_minus_infinity (:'t # 'w)) - r)) ==>
  smt_float_round_to_integral mode x = y
Proof
  strip_tac >>
  `float_to_real x = r` by
    metis_tac [binary_ieeePropsTheory.float_value_float_to_real] >>
  `float_is_finite x` by metis_tac [binary_ieeeTheory.float_is_finite_thm] >>
  `abs r <= largest (:'t # 'w)` by
    metis_tac [lift_ieeeTheory.float_to_real_finite] >>
  `float_is_integral y` by
    (imp_res_tac binary_ieeePropsTheory.float_value_eq_float_to_real >>
     asm_rewrite_tac [binary_ieeeTheory.float_is_integral_def] >>
     simp [is_integral_real_of_int]) >>
  `abs (float_to_real y) <= largest (:'t # 'w)` by
    simp [lift_ieeeTheory.float_to_real_finite] >>
  `~smt_float_integral_overflow mode x` by
    (asm_rewrite_tac [smt_float_integral_overflow_def] >>
     metis_tac [REAL_NOT_LT]) >>
  `float_to_real (smt_integral_round mode r : ('t,'w) float) =
   float_to_real y` by
    (irule integral_choice_value >> metis_tac []) >>
  simp [smt_float_round_to_integral_def] >>
  irule integral_restore_value >> simp []
QED
