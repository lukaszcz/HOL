(* Copyright (c) 2026 The HOL4 contributors. *)

(* Rounding a real number that lies between two neighbouring floating-point
   values.  A cell is the distance between the two neighbours, and the rest is
   the distance of the number's magnitude from the neighbour closer to zero.
   The number need not be a multiple of the least ULP, so these results apply
   to products, quotients and roots as well as to sums. *)
Theory smtfloatRound
Ancestors
  arithmetic binary_ieee smtfloat smtfloatReplay
Libs
  wordsLib

(* [REAL_ASM_ARITH_TAC] case-splits on every [abs] and conditional among the
   assumptions.  Rewrite with the known absolute values instead and give the
   decision procedure only the comparisons of reals that split no cases: those
   without a disequality or a conditional. *)
val linear_tac : tactic = fn (goal as (asms, _)) =>
  let
    fun comparison tm =
      case strip_comb (if is_neg tm then dest_neg tm else tm) of
        (_, [l, _]) => type_of l = ``:real``
      | _ => false
    fun is_abs_value a =
      is_eq a andalso can (match_term ``abs (x : real)``) (lhs a)
    val abs_values = filter is_abs_value asms
    fun usable a =
      comparison a andalso not (is_abs_value a) andalso
      not (is_neg a andalso is_eq (dest_neg a)) andalso
      not (can (find_term is_cond) a)
    val facts = filter usable asms
  in
    (MAP_EVERY (mp_tac o ASSUME) facts >>
     rewrite_tac (map ASSUME abs_values) >> realLib.REAL_ARITH_TAC) goal
  end;

Theorem word1_distinct[local]:
  (1w : word1) <> 0w
Proof
  wordsLib.WORD_DECIDE_TAC
QED

(* Split on the sign, the positive case first, and resolve the conditionals
   on it in the assumptions. *)
val signed_tac =
  reverse (wordsLib.Cases_on_word_value `sign`) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss
    [markerTheory.Abbrev_def, word1_distinct, realTheory.REAL_MUL_LNEG]);

(* Conclude a mode case from the value of the rounding: the number of the
   resulting endpoint is [q] or [q + 1], as the assumptions about the
   conditions in the goal decide. *)
val result_tac : tactic = fn (goal as (asms, w)) =>
  let
    fun decides a =
      can (find_term (aconv (if is_neg a then dest_neg a else a))) w
    val conditions = map ASSUME (filter decides asms)
  in
    disch_then (fn th =>
      rewrite_tac (th :: word1_distinct :: conditions) >>
      TRY (qpat_x_assum `q <> 0` mp_tac) >>
      TRY (qpat_assum `q = 0` mp_tac) >>
      TRY (qunabbrev_tac `lo`) >> TRY (qunabbrev_tac `hi`) >>
      simp_tac arith_ss [word1_distinct]) goal
  end;

(* The premises of a lemma about two neighbouring floats. *)
val neighbour_tac =
  TRY (qpat_assum `next_hi _ = _` (fn th => rewrite_tac [th])) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> linear_tac;

(* [th] says that one of two neighbouring floats is closest to [sx]. *)
fun closest_tac th =
  mp_tac (Q.INST [`x` |-> `sx`] th) >>
  impl_tac >- neighbour_tac >> rewrite_tac [];

Definition smtfp_real_round_up_def:
  smtfp_real_round_up mode (sign : word1) (q : num) (rest : real) cell <=>
    rest <> 0 /\
    case mode of
      RNE => cell < 2 * rest \/ cell = 2 * rest /\ ODD q
    | RNA => cell <= 2 * rest
    | RTP => sign = 0w
    | RTN => sign = 1w
    | RTZ => F
End

(* Directed rounding of a nonzero number below the least positive float
   towards zero gives a zero. *)
Theorem round_small_inward_is_zero[local]:
  abs x < ulp (:'t # 'w) /\
  (mode = roundTowardPositive /\ x < 0 \/
   mode = roundTowardNegative /\ 0 < x) ==>
  float_is_zero (round mode x : ('t,'w) float)
Proof
  strip_tac >>
  `-largest (:'t # 'w) <= x /\ x <= largest (:'t # 'w)` by
    (mp_tac (INST_TYPE [alpha |-> ``:'t``, beta |-> ``:'w``]
       ulp_lt_largest) >>
     linear_tac) >>
  qabbrev_tac `y : ('t,'w) float = round mode x` >>
  `?s. y IN s /\ (!a. a IN s ==> abs (float_to_real y - x) <=
                                 abs (float_to_real a - x)) /\
       float_plus_zero (:'t # 'w) IN s /\
       (mode = roundTowardPositive ==> x <= float_to_real y) /\
       (mode = roundTowardNegative ==> float_to_real y <= x)` by
    (qexists_tac
       `{a : ('t,'w) float | float_is_finite a /\
           if mode = roundTowardPositive then x <= float_to_real a
           else float_to_real a <= x}` >>
     qabbrev_tac
       `s = {a : ('t,'w) float | float_is_finite a /\
               if mode = roundTowardPositive then x <= float_to_real a
               else float_to_real a <= x}` >>
     `float_plus_zero (:'t # 'w) IN s` by
       (fs [Abbr `s`, zero_properties, zero_to_real] >>
        linear_tac) >>
     `y = closest_such (K T) s x` by
       (fs [Abbr `y`, Abbr `s`, round_def, closest_def,
            realTheory.real_ge, realTheory.REAL_NOT_LT] >>
        `~(x < -largest (:'t # 'w)) /\ ~(largest (:'t # 'w) < x)` by
          linear_tac >>
        fs [round_def, closest_def, realTheory.real_ge,
            realTheory.real_gt]) >>
     `s <> {}` by (strip_tac >> fs []) >>
     `is_closest s x y` by
       metis_tac [closest_such_properties] >>
     fs [is_closest_def] >>
     qpat_x_assum `y IN s` mp_tac >>
     simp [Abbr `s`] >> rw [] >> fs []) >>
  `abs (float_to_real y - x) <= abs x` by
    (first_x_assum (qspec_then `float_plus_zero (:'t # 'w)` mp_tac) >>
     simp [zero_to_real]) >>
  `abs (float_to_real y) < ulp (:'t # 'w)` by
    (gvs [] >> linear_tac) >>
  CCONTR_TAC >>
  mp_tac (Q.SPEC `y` (GEN_ALL nonzero_float_at_least_ulp)) >>
  simp [] >> linear_tac
QED

(* The exponent and significand fields of an endpoint determine its ULP and
   whether it starts a binade. *)
Theorem smtfp_circuit_endpoint_binade[local]:
  2 <= dimindex (:'w) /\ 1 <= e /\ e <= dimword (:'w) - 2 /\
  0 < r /\ r <= 2 ** (dimindex (:'t) + 1) /\
  (r <= 2 ** dimindex (:'t) ==> e = 1) /\
  r <> 2 ** (dimindex (:'t) + 1) ==>
  let y = smtfp_rep
    (smtfp_circuit_endpoint (format : ('t,'w) smtfp) sign e r)
  in
    y.Significand = 0w ==> y.Exponent = 1w
Proof
  simp_tac pure_ss [LET_THM] >> BETA_TAC >> strip_tac >>
  `e < dimword (:'w) - 1` by decide_tac >>
  Cases_on `r < 2 ** dimindex (:'t)`
  >- (`r < dimword (:'t)` by fs [wordsTheory.dimword_def] >>
      `0 < dimword (:'w) - 1` by decide_tac >>
      simp [smtfp_circuit_endpoint_def, smtfp_rep_finite_n2w_bits] >>
      fs [wordsTheory.dimword_def]) >>
  `r - 2 ** dimindex (:'t) < dimword (:'t)` by
    (fs [wordsTheory.dimword_def, arithmeticTheory.EXP_ADD] >>
     decide_tac) >>
  simp [smtfp_circuit_endpoint_def, smtfp_rep_finite_n2w_bits] >>
  strip_tac >>
  `r = 2 ** dimindex (:'t)` by
    (fs [wordsTheory.n2w_11, arithmeticTheory.LESS_MOD] >> decide_tac) >>
  `e = 1` by (first_x_assum irule >> decide_tac) >>
  simp []
QED

Theorem smtfp_circuit_endpoint_cell_value[local]:
  2 <= dimindex (:'w) /\ 1 <= e /\ e <= dimword (:'w) - 2 /\
  r <= 2 ** (dimindex (:'t) + 1) /\
  (r < 2 ** dimindex (:'t) ==> e = 1) /\
  (r = 2 ** (dimindex (:'t) + 1) ==> e < dimword (:'w) - 2) ==>
  float_to_real
    (smtfp_rep
      (smtfp_circuit_endpoint (format : ('t,'w) smtfp) sign e r)) =
  (if sign = 0w then &r else -&r) * (2 pow (e - 1) * ulp (:'t # 'w))
Proof
  strip_tac >>
  mp_tac (Q.INST [`exponent` |-> `e`, `rounded` |-> `r`]
    smtfp_circuit_endpoint_value) >>
  impl_tac >- simp [] >>
  disch_then SUBST1_TAC >>
  `&(r * 2 ** (e - 1)) = (&r : real) * 2 pow (e - 1)` by
    simp [realTheory.REAL_OF_NUM_POW, realTheory.REAL_OF_NUM_MUL] >>
  asm_rewrite_tac [ulp_def, ULP_def] >>
  Cases_on `sign = 0w` >> simp []
QED

(* A positive [x] between [q] and [q + 1] cells rounds to the endpoint of one
   of these two numbers, and similarly for [-x]. *)
Theorem smt_float_round_cell:
  !mode (format : ('t,'w) smtfp) sign e q x cell.
    2 <= dimindex (:'w) /\ 1 <= e /\ e <= dimword (:'w) - 2 /\
    q < 2 ** (dimindex (:'t) + 1) /\
    (q < 2 ** dimindex (:'t) ==> e = 1) /\
    (q + 1 = 2 ** (dimindex (:'t) + 1) ==> e < dimword (:'w) - 2) /\
    cell = 2 pow (e - 1) * ulp (:'t # 'w) /\
    0 < x /\ &q * cell <= x /\ x < &(q + 1) * cell ==>
    (smt_float_round mode (sign = 1w) (if sign = 0w then x else -x) :
       ('t,'w) float) =
    smtfp_rep
      (smtfp_circuit_endpoint format sign e
        (if smtfp_real_round_up mode sign q (x - &q * cell) cell
         then q + 1 else q))
Proof
  rpt strip_tac >>
  assume_tac word1_distinct >>
  qabbrev_tac `lo : ('t,'w) float =
    smtfp_rep (smtfp_circuit_endpoint format sign e q)` >>
  qabbrev_tac `hi : ('t,'w) float =
    smtfp_rep (smtfp_circuit_endpoint format sign e (q + 1))` >>
  qabbrev_tac `sx : real = if sign = 0w then x else -x` >>
  `0 < cell /\ ulp (:'t # 'w) <= cell` by
    (`0 < ulp (:'t # 'w)` by simp [ulp_def] >>
     `1 <= 2 pow (e - 1)` by simp [realTheory.POW_2_LE1] >>
     `0 < 2 pow (e - 1)` by simp [] >>
     conj_tac
     >- (qpat_x_assum `cell = _` SUBST1_TAC >>
         irule realTheory.REAL_LT_MUL >> simp []) >>
     qpat_x_assum `cell = _` SUBST1_TAC >>
     mp_tac (Q.SPECL [`1`, `2 pow (e - 1)`, `ulp (:'t # 'w)`]
       realTheory.REAL_LE_RMUL) >>
     asm_rewrite_tac [realTheory.REAL_MUL_LID]) >>
  `q + 1 <= 2 ** (dimindex (:'t) + 1) /\
   q <= 2 ** (dimindex (:'t) + 1) /\
   q <> 2 ** (dimindex (:'t) + 1)` by decide_tac >>
  `float_is_finite lo /\ float_is_finite hi` by
    (simp [Abbr `lo`, Abbr `hi`] >> conj_tac >>
     irule smtfp_circuit_endpoint_finite >> simp []) >>
  `next_hi lo = hi` by
    (simp [Abbr `lo`, Abbr `hi`] >>
     irule smtfp_circuit_endpoint_next_hi >> simp []) >>
  `float_to_real lo = (if sign = 0w then &q else -&q) * cell` by
    (qunabbrev_tac `lo` >> qpat_x_assum `cell = _` SUBST1_TAC >>
     irule smtfp_circuit_endpoint_cell_value >> simp []) >>
  `float_to_real hi =
   (if sign = 0w then &(q + 1) else -&(q + 1)) * cell` by
    (qunabbrev_tac `hi` >> qpat_x_assum `cell = _` SUBST1_TAC >>
     irule smtfp_circuit_endpoint_cell_value >> simp [] >>
     strip_tac >> first_x_assum irule >> decide_tac) >>
  `0 <= &q * cell /\ 0 < &(q + 1) * cell` by
    (conj_tac
     >- (irule realTheory.REAL_LE_MUL >> simp [] >>
         linear_tac) >>
     irule realTheory.REAL_LT_MUL >> simp []) >>
  `&(q + 1) * cell = &q * cell + cell` by
    rewrite_tac [GSYM realTheory.REAL_OF_NUM_ADD,
      realTheory.REAL_ADD_RDISTRIB, realTheory.REAL_MUL_LID] >>
  `abs (float_to_real lo) = &q * cell /\
   abs (float_to_real hi) = &(q + 1) * cell /\ abs sx = x /\ sx <> 0` by
    (qunabbrev_tac `sx` >>
     qpat_x_assum `float_to_real lo = _` SUBST1_TAC >>
     qpat_x_assum `float_to_real hi = _` SUBST1_TAC >>
     wordsLib.Cases_on_word_value `sign` >>
     simp_tac bool_ss [word1_distinct, realTheory.REAL_MUL_LNEG] >>
     rpt conj_tac >> linear_tac) >>
  `&(q + 1) * cell <= largest (:'t # 'w)` by
    (mp_tac (Q.INST [`f` |-> `hi`]
       (INST_TYPE [alpha |-> ``:'t``, beta |-> ``:'w``] abs_float_bounds)) >>
     impl_tac >- simp [] >>
     simp [float_to_real_float_abs]) >>
  `largest (:'t # 'w) < threshold (:'t # 'w)` by
    simp [largest_lt_threshold] >>
  `x < largest (:'t # 'w)` by linear_tac >>
  `-largest (:'t # 'w) <= sx /\ sx <= largest (:'t # 'w) /\
   -threshold (:'t # 'w) < sx /\ sx < threshold (:'t # 'w)` by
    (qunabbrev_tac `sx` >>
     wordsLib.Cases_on_word_value `sign` >> simp [] >>
     linear_tac) >>
  `~float_is_zero hi` by
    (rewrite_tac [float_is_zero_to_real] >>
     strip_tac >> qpat_x_assum `abs (float_to_real hi) = _` mp_tac >>
     qpat_x_assum `float_to_real hi = 0` SUBST1_TAC >>
     rewrite_tac [realTheory.ABS_0] >> linear_tac) >>
  `q <> 0 ==> ~float_is_zero lo /\ ulp (:'t # 'w) <= &q * cell /\
     float_to_real lo <> 0` by
    (strip_tac >>
     `cell <= &q * cell` by
       (mp_tac (Q.SPECL [`1`, `&q`, `cell`] realTheory.REAL_LE_RMUL) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        simp_tac bool_ss [realTheory.REAL_MUL_LID] >>
        disch_then SUBST1_TAC >>
        simp_tac bool_ss [realTheory.REAL_OF_NUM_LE] >> decide_tac) >>
     `float_to_real lo <> 0` by
       (strip_tac >> qpat_x_assum `abs (float_to_real lo) = _` mp_tac >>
        qpat_x_assum `float_to_real lo = 0` SUBST1_TAC >>
     rewrite_tac [realTheory.ABS_0] >> linear_tac) >>
     rewrite_tac [float_is_zero_to_real] >> rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC) >> linear_tac) >>
  Cases_on `x = &q * cell`
  >- (`q <> 0` by (strip_tac >> fs []) >>
      `sx = float_to_real lo` by
        (qunabbrev_tac `sx` >>
         qpat_x_assum `float_to_real lo = _` SUBST1_TAC >>
         wordsLib.Cases_on_word_value `sign` >>
         simp_tac bool_ss [word1_distinct, realTheory.REAL_MUL_LNEG] >>
         asm_rewrite_tac []) >>
      `smtfp_real_round_up mode sign q (x - &q * cell) cell = F` by
        simp [smtfp_real_round_up_def, realTheory.REAL_SUB_REFL] >>
      pop_assum (fn th => rewrite_tac [th]) >>
      simp_tac bool_ss [] >>
      qpat_x_assum `sx = _` SUBST1_TAC >>
      qpat_assum `Abbrev (lo = _)` (fn th =>
        rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      first_x_assum drule >> strip_tac >>
      irule smt_float_round_representable_nonzero >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `&q * cell < x /\ x - &q * cell <> 0` by
    (qpat_x_assum `x <> &q * cell` mp_tac >> linear_tac) >>
  qabbrev_tac
    `r = if smtfp_real_round_up mode sign q (x - &q * cell) cell
         then q + 1 else q` >>
  `(r <> 0 ==>
      smt_round mode sx =
      smtfp_rep (smtfp_circuit_endpoint format sign e r) /\
      ~float_is_zero
        (smtfp_rep (smtfp_circuit_endpoint format sign e r) :
           ('t,'w) float)) /\
   (r = 0 ==> float_is_zero (smt_round mode sx : ('t,'w) float))` suffices_by
    (strip_tac >> Cases_on `r = 0`
     >- (`q = 0` by
           (qpat_x_assum `r = 0` mp_tac >> qunabbrev_tac `r` >> rw []) >>
         `e = 1` by (first_x_assum irule >> simp []) >>
         `0 < dimword (:'w) - 1` by decide_tac >>
         `smtfp_rep (smtfp_circuit_endpoint format sign e r) =
          if sign = 1w then float_minus_zero (:'t # 'w)
          else float_plus_zero (:'t # 'w)` by
           (wordsLib.Cases_on_word_value `sign` >>
            simp [smtfp_circuit_endpoint_def, smtfp_rep_finite_n2w_bits,
                  float_plus_zero_def, float_minus_zero_def,
                  float_negate_def, float_component_equality]) >>
         simp [smt_float_round_def]) >>
     simp [smt_float_round_def]) >>
  `r <> 0 ==>
     smt_round mode sx =
       smtfp_rep (smtfp_circuit_endpoint format sign e r) ==>
     ~float_is_zero
       (smtfp_rep (smtfp_circuit_endpoint format sign e r) :
          ('t,'w) float)` by
    (rpt strip_tac >> Cases_on `r = q`
     >- fs [Abbr `lo`] >>
     `r = q + 1` by (qunabbrev_tac `r` >> rw [] >> fs []) >>
     fs [Abbr `hi`]) >>
  `(r <> 0 ==>
      smt_round mode sx =
      smtfp_rep (smtfp_circuit_endpoint format sign e r)) /\
   (r = 0 ==> float_is_zero (smt_round mode sx : ('t,'w) float))` suffices_by
    metis_tac [] >>
  qpat_x_assum `r <> 0 ==> _ ==> _` kall_tac >>
  qunabbrev_tac `r` >>
  `q = 0 ==> x < ulp (:'t # 'w) /\ cell = ulp (:'t # 'w) /\ e = 1` by
    (strip_tac >>
     `e = 1` by (first_x_assum irule >> simp []) >>
     `cell = ulp (:'t # 'w)` by simp [] >>
     fs []) >>
  Cases_on `mode` >>
  qpat_assum `x - &q * cell <> 0` (fn th =>
    simp_tac bool_ss [th, smtfp_real_round_up_def, smt_round_def,
                      TypeBase.case_def_of ``:smt_rounding``])
  >- suspend "RNE"
  >- suspend "RNA"
  >- suspend "RTP"
  >- suspend "RTN"
  >- suspend "RTZ"
QED

Resume smt_float_round_cell[RTP]:
  reverse (wordsLib.Cases_on_word_value `sign`)
  >- (`round roundTowardPositive sx = hi` suffices_by
        result_tac >>
      RULE_ASSUM_TAC (SIMP_RULE bool_ss [markerTheory.Abbrev_def]) >>
      qpat_assum `next_hi lo = hi` (SUBST1_TAC o SYM) >>
      irule round_RTP_positive_next_hi >> neighbour_tac) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss
    [word1_distinct, realTheory.REAL_MUL_LNEG]) >>
  Cases_on `q = 0`
  >- (`float_is_zero (round roundTowardPositive sx : ('t,'w) float)`
        suffices_by result_tac >>
      `sx = -x` by
        (TRY (qunabbrev_tac `sx`) >> asm_simp_tac bool_ss [word1_distinct]) >>
      qpat_x_assum `q = 0 ==> _` mp_tac >>
      impl_tac >- first_assum ACCEPT_TAC >>
      strip_tac >> irule round_small_inward_is_zero >>
      qpat_assum `abs sx = x` (fn th => rewrite_tac [th]) >>
      simp_tac (srw_ss()) [] >> qpat_assum `sx = _` SUBST1_TAC >>
      rpt conj_tac >> linear_tac) >>
  `round roundTowardPositive sx = lo` suffices_by
    result_tac >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [markerTheory.Abbrev_def]) >>
  first_x_assum drule >> strip_tac >>
  `0 < ulp (:'t # 'w)` by simp [ulp_def] >>
  irule round_RTP_negative_inward >> neighbour_tac
QED

Resume smt_float_round_cell[RTN]:
  reverse (wordsLib.Cases_on_word_value `sign`)
  >- (RULE_ASSUM_TAC (SIMP_RULE bool_ss
        [word1_distinct]) >>
      Cases_on `q = 0`
      >- (`float_is_zero (round roundTowardNegative sx : ('t,'w) float)`
            suffices_by result_tac >>
          `sx = x` by
            (TRY (qunabbrev_tac `sx`) >>
             asm_simp_tac bool_ss [word1_distinct]) >>
          qpat_x_assum `q = 0 ==> _` mp_tac >>
          impl_tac >- first_assum ACCEPT_TAC >>
          strip_tac >> irule round_small_inward_is_zero >>
          qpat_assum `abs sx = x` (fn th => rewrite_tac [th]) >>
          simp_tac (srw_ss()) [] >> qpat_assum `sx = _` SUBST1_TAC >>
          rpt conj_tac >> linear_tac) >>
      `round roundTowardNegative sx = lo` suffices_by
        result_tac >>
      RULE_ASSUM_TAC (SIMP_RULE bool_ss [markerTheory.Abbrev_def]) >>
      first_x_assum drule >> strip_tac >>
      `0 < ulp (:'t # 'w)` by simp [ulp_def] >>
      irule round_RTN_positive_inward >> neighbour_tac) >>
  `round roundTowardNegative sx = hi` suffices_by
    result_tac >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss
    [markerTheory.Abbrev_def, word1_distinct, realTheory.REAL_MUL_LNEG]) >>
  Cases_on `q = 0`
  >- (`float_to_real hi =
       float_to_real (float_negate (float_plus_min (:'t # 'w)))` by
        (rewrite_tac [GSYM neg_ulp] >>
         qpat_assum `float_to_real hi = _` SUBST1_TAC >> fs []) >>
      `hi = float_negate (float_plus_min (:'t # 'w))` by
        (fs [float_to_real_eq] >> fs []) >>
      pop_assum SUBST1_TAC >>
      irule round_RTN_small_negative >> fs [] >> linear_tac) >>
  first_x_assum drule >> strip_tac >>
  `0 < ulp (:'t # 'w)` by simp [ulp_def] >>
  qpat_assum `next_hi lo = hi` (SUBST1_TAC o SYM) >>
  irule round_RTN_negative_next_hi >> neighbour_tac
QED

Resume smt_float_round_cell[RTZ]:
  Cases_on `q = 0`
  >- (`abs sx < ulp (:'t # 'w)` by
        (qpat_x_assum `q = 0 ==> _` mp_tac >>
         impl_tac >- first_assum ACCEPT_TAC >>
         strip_tac >> qpat_assum `abs sx = x` (fn th => rewrite_tac [th]) >>
         first_assum ACCEPT_TAC) >>
      drule round_roundTowardZero_is_zero >> strip_tac >>
      asm_rewrite_tac [] >> simp [zero_properties]) >>
  `round roundTowardZero sx = lo` suffices_by
    result_tac >>
  first_x_assum drule >> strip_tac >>
  `ULP (lo.Exponent, (:'t)) = cell` by
    (qunabbrev_tac `lo` >>
     mp_tac (Q.INST [`exponent` |-> `e`, `rounded` |-> `q`]
       smtfp_circuit_endpoint_ULP) >>
     impl_tac >- simp [] >>
     disch_then SUBST1_TAC >>
     `2 pow e = 2 pow (e - 1) * 2 pow 1` by
       (rewrite_tac [GSYM realTheory.POW_ADD] >> simp []) >>
     asm_rewrite_tac [ulp_def, ULP_def] >>
     simp [realTheory.real_div]) >>
  `abs (float_to_real lo - sx) = x - &q * cell` by
    (qpat_x_assum `float_to_real lo = _` SUBST1_TAC >>
     qunabbrev_tac `sx` >>
     wordsLib.Cases_on_word_value `sign` >>
     simp_tac bool_ss [word1_distinct, realTheory.REAL_MUL_LNEG] >>
     linear_tac) >>
  irule round_roundTowardZero >> rpt conj_tac
  >- (qexists_tac `float_to_real lo` >> rpt conj_tac
      >- (irule smtfp_float_value_finite >> simp []) >>
      linear_tac) >>
  linear_tac
QED

Resume smt_float_round_cell[RNA]:
  `abs (float_to_real lo - sx) = x - &q * cell /\
   abs (float_to_real hi - sx) = &(q + 1) * cell - x` by
    (qpat_x_assum `float_to_real lo = _` SUBST1_TAC >>
     qpat_x_assum `float_to_real hi = _` SUBST1_TAC >>
     qunabbrev_tac `sx` >>
     wordsLib.Cases_on_word_value `sign` >>
     simp_tac bool_ss [word1_distinct, realTheory.REAL_MUL_LNEG] >>
     rpt conj_tac >> linear_tac) >>
  Cases_on `cell <= 2 * (x - &q * cell)`
  >- (`round_tiesToAway sx = hi` suffices_by
        result_tac >>
      irule round_tiesToAway_from_closest_away >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- linear_tac >>
      signed_tac
      >- closest_tac smtfp_circuit_adjacent_positive_closest_hi >>
      closest_tac smtfp_circuit_adjacent_negative_closest_hi) >>
  Cases_on `q = 0`
  >- (`float_is_zero (round_tiesToAway sx : ('t,'w) float)` suffices_by
        result_tac >>
      CCONTR_TAC >>
      `is_closest float_is_finite sx
         (round_tiesToAway sx : ('t,'w) float)` by
        (irule round_tiesToAway_is_closest >> conj_tac >>
         first_assum ACCEPT_TAC) >>
      pop_assum (strip_assume_tac o SIMP_RULE bool_ss
        [is_closest_def, IN_DEF]) >>
      first_x_assum (qspec_then `float_plus_zero (:'t # 'w)` mp_tac) >>
      simp_tac (srw_ss()) [zero_properties, zero_to_real,
        realTheory.ABS_NEG] >>
      strip_tac >>
      `ulp (:'t # 'w) <=
       abs (float_to_real (round_tiesToAway sx : ('t,'w) float))` by
        (irule nonzero_float_at_least_ulp >> asm_rewrite_tac []) >>
      mp_tac (Q.SPECL
        [`float_to_real (round_tiesToAway sx : ('t,'w) float) - sx`, `sx`]
        realTheory.ABS_TRIANGLE) >>
      rewrite_tac [realTheory.REAL_SUB_ADD] >>
      `&q * cell = 0 /\ cell = ulp (:'t # 'w)` by
        (qpat_x_assum `q = 0 ==> _` mp_tac >>
         impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
         qpat_assum `q = 0` (fn th =>
           rewrite_tac [th, realTheory.REAL_MUL_LZERO]) >>
         first_assum ACCEPT_TAC) >>
      linear_tac) >>
  `round_tiesToAway sx = lo` suffices_by
    result_tac >>
  first_x_assum drule >> strip_tac >>
  `0 < &q * cell` by
    (`0 < ulp (:'t # 'w)` by simp [ulp_def] >>
     linear_tac) >>
  signed_tac
  >- (`is_closest float_is_finite sx lo` by
        closest_tac smtfp_circuit_adjacent_positive_closest_lo >>
      irule round_tiesToAway_positive_inward >> neighbour_tac) >>
  `is_closest float_is_finite sx lo` by
    closest_tac smtfp_circuit_adjacent_negative_closest_lo >>
  irule round_tiesToAway_negative_inward >> neighbour_tac
QED

Resume smt_float_round_cell[RNE]:
  `abs (abs (float_to_real lo) - abs sx) = x - &q * cell /\
   abs (abs (float_to_real hi) - abs sx) = &(q + 1) * cell - x` by
    (qpat_x_assum `abs (float_to_real lo) = _` SUBST1_TAC >>
     qpat_x_assum `abs (float_to_real hi) = _` SUBST1_TAC >>
     qpat_x_assum `abs sx = _` SUBST1_TAC >>
     rpt conj_tac >> linear_tac) >>
  `abs (float_to_real lo - sx) = x - &q * cell /\
   abs (float_to_real hi - sx) = &(q + 1) * cell - x` by
    (qpat_x_assum `float_to_real lo = _` SUBST1_TAC >>
     qpat_x_assum `float_to_real hi = _` SUBST1_TAC >>
     qunabbrev_tac `sx` >>
     wordsLib.Cases_on_word_value `sign` >>
     simp_tac bool_ss [word1_distinct, realTheory.REAL_MUL_LNEG] >>
     rpt conj_tac >> linear_tac) >>
  `0 < ulp (:'t # 'w)` by simp [ulp_def] >>
  `ULP (lo.Exponent, (:'t)) = cell` by
    (qunabbrev_tac `lo` >>
     mp_tac (Q.INST [`exponent` |-> `e`, `rounded` |-> `q`]
       smtfp_circuit_endpoint_ULP) >>
     impl_tac >- simp [] >>
     disch_then SUBST1_TAC >>
     `2 pow e = 2 pow (e - 1) * 2 pow 1` by
       (rewrite_tac [GSYM realTheory.POW_ADD] >> simp []) >>
     asm_rewrite_tac [ulp_def, ULP_def] >>
     simp [realTheory.real_div]) >>
  Cases_on `cell < 2 * (x - &q * cell) \/
            cell = 2 * (x - &q * cell) /\ ODD q`
  >- (`round roundTiesToEven sx = hi` suffices_by
        result_tac >>
      `ulp (:'t # 'w) < 2 * abs sx` by
        (Cases_on `q = 0`
         >- (`~ODD q /\ &q * cell = 0 /\ cell = ulp (:'t # 'w)` by
               (qpat_x_assum `q = 0 ==> _` mp_tac >>
                impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
                qpat_assum `q = 0` (fn th =>
                  rewrite_tac [th, ODD, realTheory.REAL_MUL_LZERO]) >>
                first_assum ACCEPT_TAC) >>
             qpat_x_assum `_ \/ _` strip_assume_tac >> linear_tac) >>
         qpat_x_assum `q <> 0 ==> _` mp_tac >>
         impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
         qpat_x_assum `_ \/ _` strip_assume_tac >> linear_tac) >>
      `cell <= 2 * (x - &q * cell)` by
        (qpat_assum `_ \/ _` strip_assume_tac >> linear_tac) >>
      `abs sx < threshold (:'t # 'w)` by
        (asm_rewrite_tac [] >> linear_tac) >>
      `float_value hi = Float (float_to_real hi)` by
        (irule smtfp_float_value_finite >> simp []) >>
      Cases_on `q + 1 = 2 ** (dimindex (:'t) + 1)`
      >- (`hi.Significand = 0w /\ hi.Exponent <> 1w /\
           ULP (hi.Exponent, (:'t)) = 2 * cell` by
            (`e + 1 < dimword (:'w) - 1` by
               (first_x_assum drule >> decide_tac) >>
             `e + 1 < dimword (:'w)` by decide_tac >>
             `(2 : num) ** dimindex (:'t) < 2 ** (dimindex (:'t) + 1)` by
               simp [EXP_BASE_LT_MONO] >>
             `hi.Significand = 0w /\ hi.Exponent = n2w (e + 1)` by
               (qunabbrev_tac `hi` >>
                simp [smtfp_circuit_endpoint_def,
                      smtfp_rep_finite_n2w_bits]) >>
             asm_rewrite_tac [] >>
             conj_tac
             >- simp [wordsTheory.n2w_11, LESS_MOD] >>
             simp [ULP_def, wordsTheory.w2n_n2w, LESS_MOD, wordsTheory.n2w_11,
                   ulp_def] >>
             `2 pow (e + 1) = 2 * (2 pow (e - 1) * 2 pow 1)` by
               (rewrite_tac [GSYM realTheory.POW_ADD] >>
                rewrite_tac [GSYM (CONJUNCT2 realTheory.pow)] >>
                `e + 1 = SUC (e - 1 + 1)` by decide_tac >>
                pop_assum (fn th => rewrite_tac [GSYM th])) >>
             asm_rewrite_tac [] >> simp [realTheory.real_div]) >>
          qspecl_then [`hi`, `sx`, `float_to_real hi`]
            mp_tac round_roundTiesToEven0 >>
          impl_tac
          >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> linear_tac) >>
          rewrite_tac []) >>
      `ULP (hi.Exponent, (:'t)) = cell /\
       (~word_lsb hi.Significand <=> EVEN (q + 1)) /\
       (hi.Significand = 0w ==> hi.Exponent = 1w)` by
        (`q + 1 <= 2 ** dimindex (:'t) ==> e = 1` by
           (strip_tac >> qpat_assum `q < _ ==> e = 1` irule >> decide_tac) >>
         `q + 1 < 2 ** dimindex (:'t) ==> e = 1` by
           (strip_tac >> qpat_assum `q < _ ==> e = 1` irule >> decide_tac) >>
         `q + 1 = 2 ** (dimindex (:'t) + 1) ==> e < dimword (:'w) - 2` by
           asm_rewrite_tac [] >>
         qunabbrev_tac `hi` >> rpt conj_tac
         >- (mp_tac (Q.INST [`exponent` |-> `e`, `rounded` |-> `q + 1`]
               smtfp_circuit_endpoint_ULP) >>
             impl_tac >- simp [] >>
             disch_then SUBST1_TAC >>
             `2 pow e = 2 pow (e - 1) * 2 pow 1` by
               (rewrite_tac [GSYM realTheory.POW_ADD] >> simp []) >>
             asm_rewrite_tac [ulp_def, ULP_def] >>
             simp [realTheory.real_div])
         >- (irule smtfp_circuit_endpoint_even_finite >> simp []) >>
         mp_tac (Q.INST [`r` |-> `q + 1`] smtfp_circuit_endpoint_binade) >>
         impl_tac >- simp [] >>
         simp_tac pure_ss [LET_THM] >> BETA_TAC >>
         disch_then ACCEPT_TAC) >>
      `2 * abs (float_to_real hi - sx) <= cell` by linear_tac >>
      qspecl_then [`hi`, `sx`, `float_to_real hi`]
        mp_tac round_roundTiesToEven >>
      impl_tac
      >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
          >- (strip_tac >> metis_tac [])
          >- linear_tac
          >- (strip_tac >>
              `ODD q` by
                (qpat_x_assum `_ \/ _` strip_assume_tac >> CCONTR_TAC >>
                 linear_tac) >>
              qpat_assum `~word_lsb hi.Significand <=> _`
                (fn th => rewrite_tac [th]) >>
              asm_simp_tac bool_ss [GSYM ADD1, EVEN_ODD, ODD]) >>
          linear_tac) >>
      rewrite_tac []) >>
  `2 * (x - &q * cell) <= cell /\
   (cell = 2 * (x - &q * cell) ==> EVEN q)` by
    (qpat_x_assum `~(_ \/ _)`
       (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
     (conj_tac >- linear_tac) >> metis_tac [EVEN_ODD]) >>
  Cases_on `q = 0`
  >- (`float_is_zero (round roundTiesToEven sx : ('t,'w) float)`
        suffices_by result_tac >>
      `2 * abs sx <= ulp (:'t # 'w)` by
        (qpat_x_assum `q = 0 ==> _` mp_tac >>
         impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
         `&q * cell = 0` by
           (qpat_assum `q = 0` (fn th =>
              rewrite_tac [th, realTheory.REAL_MUL_LZERO])) >>
         linear_tac) >>
      drule round_roundTiesToEven_is_zero >> strip_tac >>
      asm_rewrite_tac [] >> simp [zero_properties]) >>
  `round roundTiesToEven sx = lo` suffices_by
    result_tac >>
  first_x_assum drule >> strip_tac >>
  `(~word_lsb lo.Significand <=> EVEN q)` by
    (qunabbrev_tac `lo` >> irule smtfp_circuit_endpoint_even_finite >>
     simp []) >>
  `float_value lo = Float (float_to_real lo)` by
    (irule smtfp_float_value_finite >> first_assum ACCEPT_TAC) >>
  qspecl_then [`lo`, `sx`, `float_to_real lo`] mp_tac round_roundTiesToEven >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (strip_tac >> linear_tac)
      >- linear_tac
      >- (strip_tac >>
          qpat_assum `~word_lsb lo.Significand <=> _`
            (fn th => rewrite_tac [th]) >>
          qpat_x_assum `_ ==> EVEN q` irule >> linear_tac) >>
      linear_tac) >>
  rewrite_tac []
QED

Finalise smt_float_round_cell

(* The top cell starts at the largest float; the number [e] is its exponent
   and [q] its last quotient.  Above the cell, and in it when rounding goes
   up, the result is the overflow value of the rounding mode. *)
Theorem smt_float_round_cell_overflow:
  !mode (format : ('t,'w) smtfp) sign e q x cell.
    2 <= dimindex (:'w) /\
    e = dimword (:'w) - 2 /\
    q = 2 ** (dimindex (:'t) + 1) - 1 /\
    cell = 2 pow (e - 1) * ulp (:'t # 'w) /\
    &q * cell <= x ==>
    (smt_float_round mode (sign = 1w) (if sign = 0w then x else -x) :
       ('t,'w) float) =
    smtfp_rep
      (if x < &(q + 1) * cell /\
          ~smtfp_real_round_up mode sign q (x - &q * cell) cell
       then smtfp_circuit_endpoint format sign e q
       else smtfp_circuit_overflow mode format sign)
Proof
  rpt strip_tac >>
  assume_tac word1_distinct >>
  `4 <= dimword (:'w)` by
    (`2 ** 2 <= 2 ** dimindex (:'w)` by simp [EXP_BASE_LE_MONO] >>
     fs [wordsTheory.dimword_def]) >>
  `2 ** dimindex (:'t) <= q /\ q < 2 ** (dimindex (:'t) + 1) /\
   q + 1 = 2 ** (dimindex (:'t) + 1) /\ ODD q` by
    (`2 ** (dimindex (:'t) + 1) = 2 * 2 ** dimindex (:'t)` by
       simp [EXP_ADD] >>
     `0 < 2 ** dimindex (:'t)` by simp [] >>
     rpt conj_tac >> TRY (simp [EXP_ADD] >> NO_TAC) >>
     `q = SUC (2 * (2 ** dimindex (:'t) - 1))` by simp [EXP_ADD] >>
     pop_assum SUBST1_TAC >> simp [ODD_DOUBLE]) >>
  `0 < cell` by
    (`0 < ulp (:'t # 'w)` by simp [ulp_def] >>
     asm_rewrite_tac [] >> irule realTheory.REAL_LT_MUL >> simp []) >>
  `largest (:'t # 'w) = &q * cell /\
   threshold (:'t # 'w) = largest (:'t # 'w) + cell / 2` by
    (mp_tac (INST_TYPE [alpha |-> ``:'t``, beta |-> ``:'w``]
       (GEN_ALL smtfp_circuit_largest_threshold_units)) >>
     simp_tac pure_ss [LET_THM] >> BETA_TAC >>
     disch_then drule >> strip_tac >>
     `cell = &(2 ** (dimword (:'w) - 2 - 1)) *
        (2 pow 1 / 2 pow (INT_MAX (:'w) + dimindex (:'t)))` by
       (asm_rewrite_tac [ulp_def, ULP_def] >>
        simp [realTheory.REAL_OF_NUM_POW]) >>
     `&q * cell =
      &(q * 2 ** (dimword (:'w) - 2 - 1)) *
        (2 pow 1 / 2 pow (INT_MAX (:'w) + dimindex (:'t)))` by
       (pop_assum SUBST1_TAC >>
        rewrite_tac [GSYM realTheory.REAL_OF_NUM_MUL,
                     realTheory.REAL_MUL_ASSOC]) >>
     conj_tac
     >- (qpat_x_assum `largest _ = _` SUBST1_TAC >>
         qpat_x_assum `&q * cell = _` SUBST1_TAC >>
         asm_rewrite_tac []) >>
     qpat_x_assum `threshold _ = _` SUBST1_TAC >>
     qpat_x_assum `largest _ = _` SUBST1_TAC >>
     qpat_x_assum `cell = &_ * _` SUBST1_TAC >>
     asm_rewrite_tac [] >> simp [realTheory.real_div]) >>
  `&(q + 1) * cell = largest (:'t # 'w) + cell` by
    (asm_rewrite_tac [GSYM realTheory.REAL_OF_NUM_ADD,
       realTheory.REAL_ADD_RDISTRIB, realTheory.REAL_MUL_LID]) >>
  `smtfp_rep (smtfp_circuit_endpoint format sign e q) =
   if sign = 0w then float_top (:'t # 'w) else float_bottom (:'t # 'w)` by
    (`smtfp_circuit_endpoint format sign e q =
      smtfp_circuit_top format sign` by
       (`~(q < 2 ** dimindex (:'t)) /\ q <> 2 ** (dimindex (:'t) + 1) /\
         q - 2 ** dimindex (:'t) = 2 ** dimindex (:'t) - 1` by
          (simp [EXP_ADD] >> fs [EXP_ADD]) >>
        asm_simp_tac bool_ss
          [smtfp_circuit_endpoint_def, smtfp_circuit_top_def]) >>
     pop_assum SUBST1_TAC >>
     wordsLib.Cases_on_word_value `sign` >>
     asm_simp_tac bool_ss [smtfp_circuit_top_rep]) >>
  `0 < largest (:'t # 'w)` by simp [largest_is_positive] >>
  Cases_on `x = &q * cell`
  >- (`smtfp_real_round_up mode sign q (x - &q * cell) cell = F` by
        simp [smtfp_real_round_up_def, realTheory.REAL_SUB_REFL] >>
      `x < &(q + 1) * cell` by linear_tac >>
      `x < &(q + 1) * cell /\
       ~smtfp_real_round_up mode sign q (x - &q * cell) cell` by
        (qpat_assum `smtfp_real_round_up _ _ _ _ _ = F`
           (fn th => rewrite_tac [th]) >>
         first_assum ACCEPT_TAC) >>
      pop_assum (fn th => rewrite_tac [th]) >>
      qabbrev_tac `lo : ('t,'w) float =
        smtfp_rep (smtfp_circuit_endpoint format sign e q)` >>
      `float_is_finite lo` by
        (qpat_x_assum `lo = _` SUBST1_TAC >>
         wordsLib.Cases_on_word_value `sign` >>
         asm_simp_tac bool_ss [] >>
         simp [float_tests, float_bottom_def, float_is_finite_float_negate]) >>
      `float_to_real lo = (if sign = 0w then &q else -&q) * cell` by
        (`1 <= e /\ e <= dimword (:'w) - 2 /\
          q <= 2 ** (dimindex (:'t) + 1) /\
          ~(q < 2 ** dimindex (:'t)) /\ q <> 2 ** (dimindex (:'t) + 1)` by
           decide_tac >>
         qunabbrev_tac `lo` >> qpat_x_assum `cell = _` SUBST1_TAC >>
         irule smtfp_circuit_endpoint_cell_value >> asm_rewrite_tac []) >>
      `(if sign = 0w then &q * cell else -(&q * cell)) = float_to_real lo` by
        (pop_assum SUBST1_TAC >>
         wordsLib.Cases_on_word_value `sign` >>
         simp_tac bool_ss [word1_distinct, realTheory.REAL_MUL_LNEG]) >>
      qpat_x_assum `x = &q * cell` SUBST1_TAC >>
      pop_assum SUBST1_TAC >>
      `&q * cell < &(q + 1) * cell` by linear_tac >>
      pop_assum (fn th => rewrite_tac [th]) >>
      qpat_assum `Abbrev (lo = _)` (fn th =>
        rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      irule smt_float_round_representable_nonzero >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qpat_x_assum `float_to_real lo = _` SUBST1_TAC >>
      wordsLib.Cases_on_word_value `sign` >>
      simp_tac bool_ss [word1_distinct, realTheory.REAL_MUL_LNEG,
        realTheory.REAL_NEG_EQ0] >>
      linear_tac) >>
  `largest (:'t # 'w) < x /\ x - &q * cell <> 0` by
    (qpat_x_assum `x <> &q * cell` mp_tac >> linear_tac) >>
  `~float_is_zero (float_top (:'t # 'w)) /\
   ~float_is_zero (float_bottom (:'t # 'w)) /\
   ~float_is_zero (float_plus_infinity (:'t # 'w)) /\
   ~float_is_zero (float_minus_infinity (:'t # 'w))` by
    simp [float_top_def, float_bottom_def, float_negate_def,
          float_is_zero_def, float_value_def, float_plus_infinity_def,
          float_minus_infinity_def, wordsTheory.word_T_def,
          wordsTheory.UINT_MAX_def, wordsTheory.dimword_def] >>
  qabbrev_tac `output : ('t,'w) float =
    smtfp_rep
      (if x < &(q + 1) * cell /\
          ~smtfp_real_round_up mode sign q (x - &q * cell) cell
       then smtfp_circuit_endpoint format sign e q
       else smtfp_circuit_overflow mode format sign)` >>
  `smt_round mode (if sign = 0w then x else -x) = output /\
   ~float_is_zero output` suffices_by
    simp [smt_float_round_def] >>
  qunabbrev_tac `output` >>
  `x < &(q + 1) * cell <=> x < largest (:'t # 'w) + cell` by
    asm_rewrite_tac [] >>
  `x - &q * cell = x - largest (:'t # 'w)` by asm_rewrite_tac [] >>
  (* keep [q], [e] and [cell] folded in the mode cases *)
  qpat_x_assum `largest _ = &q * cell` kall_tac >>
  qpat_x_assum `q = 2 ** _ - 1` kall_tac >>
  qpat_x_assum `q + 1 = _` kall_tac >>
  qpat_x_assum `e = dimword _ - 2` kall_tac >>
  qpat_x_assum `cell = 2 pow _ * _` kall_tac >>
  asm_rewrite_tac [COND_RAND] >>
  reverse (wordsLib.Cases_on_word_value `sign`) >>
  Cases_on `mode` >>
  asm_simp_tac bool_ss
    [smtfp_circuit_overflow_rep, smt_round_def, smtfp_real_round_up_def,
     TypeBase.case_def_of ``:smt_rounding``]
  >- suspend "RNE_positive"
  >- suspend "RNA_positive"
  >- suspend "RTP_positive"
  >- suspend "RTN_positive"
  >- suspend "RTZ_positive"
  >- suspend "RNE_negative"
  >- suspend "RNA_negative"
  >- suspend "RTP_negative"
  >- suspend "RTN_negative"
  >- suspend "RTZ_negative"
QED

(* In the top cell the two rounding modes to nearest overflow exactly from
   [threshold] on. *)
val band_tac =
  `x < largest (:'t # 'w) + cell /\
   (x - largest (:'t # 'w) = 0 \/
    ~(cell < 2 * (x - largest (:'t # 'w))) /\
    cell <> 2 * (x - largest (:'t # 'w))) <=>
   x < threshold (:'t # 'w)` by
    (asm_rewrite_tac [] >> linear_tac) >>
  `x < largest (:'t # 'w) + cell /\
   (x - largest (:'t # 'w) = 0 \/
    ~(cell <= 2 * (x - largest (:'t # 'w)))) <=>
   x < threshold (:'t # 'w)` by
    (asm_rewrite_tac [] >> linear_tac) >>
  (* rewrite with the two equivalences without unfolding [threshold] *)
  qpat_x_assum `threshold _ = _` (fn th =>
    asm_simp_tac bool_ss [] >> assume_tac th);

Resume smt_float_round_cell_overflow[RNE_positive]:
  band_tac >>
  Cases_on `x < threshold (:'t # 'w)` >> asm_rewrite_tac []
  >- (irule smtfp_circuit_RNE_positive_overflow_band >> asm_rewrite_tac []) >>
  `x >= threshold (:'t # 'w) /\ ~(x <= -threshold (:'t # 'w))` by
    (mp_tac (INST_TYPE [alpha |-> ``:'t``, beta |-> ``:'w``]
       threshold_is_positive) >>
     linear_tac) >>
  qpat_x_assum `threshold _ = _` kall_tac >> simp [round_def]
QED

Resume smt_float_round_cell_overflow[RNA_positive]:
  band_tac >>
  Cases_on `x < threshold (:'t # 'w)` >> asm_rewrite_tac []
  >- (irule smtfp_circuit_RNA_positive_overflow_band >> asm_rewrite_tac []) >>
  `x >= threshold (:'t # 'w) /\ ~(x <= -threshold (:'t # 'w))` by
    (mp_tac (INST_TYPE [alpha |-> ``:'t``, beta |-> ``:'w``]
       threshold_is_positive) >>
     linear_tac) >>
  qpat_x_assum `threshold _ = _` kall_tac >> simp [round_tiesToAway_def]
QED

(* A directed mode gives the overflow value or the largest float, according to
   its direction and the sign. *)
val directed_tac =
  `~(x < -largest (:'t # 'w)) /\ x > largest (:'t # 'w) /\
   -x < -largest (:'t # 'w) /\
   x - largest (:'t # 'w) <> 0` by (rpt conj_tac >> linear_tac) >>
  qpat_x_assum `threshold _ = _` kall_tac >>
  asm_simp_tac bool_ss [round_def,
    TypeBase.case_def_of ``:rounding``, LET_THM] >>
  BETA_TAC >> simp [];

Resume smt_float_round_cell_overflow[RTP_positive]:
  directed_tac
QED

Resume smt_float_round_cell_overflow[RTN_positive]:
  directed_tac
QED

Resume smt_float_round_cell_overflow[RTZ_positive]:
  directed_tac
QED

Resume smt_float_round_cell_overflow[RNE_negative]:
  band_tac >>
  Cases_on `x < threshold (:'t # 'w)` >> asm_rewrite_tac []
  >- (irule smtfp_circuit_RNE_negative_overflow_band >> asm_rewrite_tac [] >>
      linear_tac) >>
  `-x <= -threshold (:'t # 'w)` by linear_tac >>
  qpat_x_assum `threshold _ = _` kall_tac >> simp [round_def]
QED

Resume smt_float_round_cell_overflow[RNA_negative]:
  band_tac >>
  Cases_on `x < threshold (:'t # 'w)` >> asm_rewrite_tac []
  >- (irule smtfp_circuit_RNA_negative_overflow_band >> asm_rewrite_tac [] >>
      linear_tac) >>
  `-x <= -threshold (:'t # 'w)` by linear_tac >>
  qpat_x_assum `threshold _ = _` kall_tac >> simp [round_tiesToAway_def]
QED

Resume smt_float_round_cell_overflow[RTP_negative]:
  directed_tac
QED

Resume smt_float_round_cell_overflow[RTN_negative]:
  directed_tac
QED

Resume smt_float_round_cell_overflow[RTZ_negative]:
  directed_tac
QED

Finalise smt_float_round_cell_overflow
