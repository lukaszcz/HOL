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
  mp_tac (INST_TYPE [alpha |-> ``:'t``, beta |-> ``:'w``]
    ulp_lt_largest) >> strip_tac >>
  `~(x < -largest (:'t # 'w)) /\ ~(x > largest (:'t # 'w))` by
    (conj_tac >> linear_tac) >>
  asm_simp_tac (srw_ss()) [round_def, closest_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `closest_such (K T) s x` >>
  `float_plus_zero (:'t # 'w) IN s` by
    (simp [Abbr `s`, zero_properties, zero_to_real] >> linear_tac) >>
  `is_closest s x (closest_such (K T) s x)` by
    metis_tac [closest_such_properties, pred_setTheory.NOT_IN_EMPTY] >>
  qabbrev_tac `y = closest_such (K T) s x` >>
  fs [is_closest_def] >>
  first_x_assum (qspec_then `float_plus_zero (:'t # 'w)` mp_tac) >>
  qpat_x_assum `y IN s` mp_tac >>
  simp [Abbr `s`, zero_to_real] >> rpt strip_tac >>
  CCONTR_TAC >> drule nonzero_float_at_least_ulp >> strip_tac >>
  linear_tac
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

Theorem smtfp_circuit_endpoint_cell_ULP[local]:
  2 <= dimindex (:'w) /\ 1 <= e /\ e <= dimword (:'w) - 2 /\
  r <= 2 ** (dimindex (:'t) + 1) /\
  (r < 2 ** dimindex (:'t) ==> e = 1) /\
  (r = 2 ** (dimindex (:'t) + 1) ==> e < dimword (:'w) - 2) ==>
  ULP
    ((smtfp_rep
       (smtfp_circuit_endpoint (format : ('t,'w) smtfp) sign e r)).Exponent,
     (:'t)) =
  (if r = 2 ** (dimindex (:'t) + 1) then 2 else 1) *
  (2 pow (e - 1) * ulp (:'t # 'w))
Proof
  strip_tac >>
  mp_tac (Q.INST [`exponent` |-> `e`, `rounded` |-> `r`]
    smtfp_circuit_endpoint_ULP) >>
  impl_tac >- simp [] >>
  disch_then SUBST1_TAC >>
  `2 pow e = 2 pow (e - 1) * 2 pow 1` by
    (rewrite_tac [GSYM realTheory.POW_ADD] >> simp []) >>
  `2 pow (e + 1) = 2 * 2 pow e` by
    rewrite_tac [GSYM ADD1, realTheory.pow] >>
  Cases_on `r = 2 ** (dimindex (:'t) + 1)` >>
  asm_rewrite_tac [ulp_def, ULP_def] >> simp [realTheory.real_div]
QED

(* The value of an endpoint rounds to the endpoint. *)
Theorem smt_float_round_endpoint[local]:
  2 <= dimindex (:'w) /\ 1 <= e /\ e <= dimword (:'w) - 2 /\
  0 < q /\ q < 2 ** (dimindex (:'t) + 1) /\
  (q < 2 ** dimindex (:'t) ==> e = 1) ==>
  smt_float_round mode to_neg
    (if sign = 0w then &q * (2 pow (e - 1) * ulp (:'t # 'w))
     else -(&q * (2 pow (e - 1) * ulp (:'t # 'w)))) =
  smtfp_rep (smtfp_circuit_endpoint (format : ('t,'w) smtfp) sign e q)
Proof
  strip_tac >>
  mp_tac (Q.INST [`r` |-> `q`] smtfp_circuit_endpoint_cell_value) >>
  impl_tac >- simp [] >>
  `(if sign = 0w then &q * (2 pow (e - 1) * ulp (:'t # 'w))
    else -(&q * (2 pow (e - 1) * ulp (:'t # 'w)))) =
   (if sign = 0w then &q else -&q) * (2 pow (e - 1) * ulp (:'t # 'w))` by
    rw [realTheory.REAL_MUL_LNEG] >>
  pop_assum SUBST1_TAC >> disch_then (SUBST1_TAC o SYM) >>
  irule smt_float_round_representable_nonzero >>
  asm_rewrite_tac [GSYM float_is_zero_to_real] >> conj_tac
  >- (irule smtfp_circuit_endpoint_finite >> simp []) >>
  irule smtfp_circuit_endpoint_nonzero >> simp []
QED

(* [e] is the biased exponent of the cell (1 for the subnormal numbers) and [q]
   the significand, with its leading bit, of the neighbour closer to zero.  A
   positive [x] in the cell rounds to the endpoint of [q] or of [q + 1], and
   similarly for [-x].  The top cell is left to the overflow theorem. *)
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
  Cases_on `x = &q * cell`
  >- (`0 < q` by (Cases_on `q = 0` >> fs []) >>
      qpat_x_assum `x = _` SUBST1_TAC >>
      qpat_x_assum `cell = _` SUBST1_TAC >>
      rewrite_tac [smtfp_real_round_up_def, realTheory.REAL_SUB_REFL] >>
      irule smt_float_round_endpoint >> simp []) >>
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
    (qunabbrev_tac `hi` >> irule smtfp_circuit_endpoint_nonzero >> simp [] >>
     strip_tac >> first_x_assum irule >> decide_tac) >>
  `q <> 0 ==> ~float_is_zero lo /\ ulp (:'t # 'w) <= &q * cell /\
     float_to_real lo <> 0` by
    (strip_tac >>
     `~float_is_zero lo` by
       (qunabbrev_tac `lo` >> irule smtfp_circuit_endpoint_nonzero >>
        simp []) >>
     `cell <= &q * cell` by
       (mp_tac (Q.SPECL [`1`, `&q`, `cell`] realTheory.REAL_LE_RMUL) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        simp_tac bool_ss [realTheory.REAL_MUL_LID] >>
        disch_then SUBST1_TAC >>
        simp_tac bool_ss [realTheory.REAL_OF_NUM_LE] >> decide_tac) >>
     `float_to_real lo <> 0` by
       asm_rewrite_tac [GSYM float_is_zero_to_real] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> linear_tac) >>
  `&q * cell < x /\ x - &q * cell <> 0` by
    (qpat_x_assum `x <> &q * cell` mp_tac >> linear_tac) >>
  `abs (float_to_real lo - sx) = x - &q * cell /\
   abs (float_to_real hi - sx) = &(q + 1) * cell - x` by
    (qpat_x_assum `float_to_real lo = _` SUBST1_TAC >>
     qpat_x_assum `float_to_real hi = _` SUBST1_TAC >>
     qunabbrev_tac `sx` >>
     wordsLib.Cases_on_word_value `sign` >>
     simp_tac bool_ss [word1_distinct, realTheory.REAL_MUL_LNEG] >>
     rpt conj_tac >> linear_tac) >>
  qabbrev_tac
    `r = if smtfp_real_round_up mode sign q (x - &q * cell) cell
         then q + 1 else q` >>
  `r <> 0 ==>
     ~float_is_zero
       (smtfp_rep (smtfp_circuit_endpoint format sign e r) :
          ('t,'w) float)` by
    (`q <= r /\ r <= q + 1` by (qunabbrev_tac `r` >> rw []) >>
     strip_tac >> irule smtfp_circuit_endpoint_nonzero >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac >>
     strip_tac >>
     FIRST [qpat_assum `q < _ ==> e = 1` irule >> decide_tac,
            qpat_assum `q + 1 = _ ==> _` irule >> decide_tac]) >>
  `(r <> 0 ==>
      smt_round mode sx =
      smtfp_rep (smtfp_circuit_endpoint format sign e r)) /\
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
  qpat_x_assum `r <> 0 ==> ~_` kall_tac >>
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

(* [mode] rounds the number [sx] of this sign towards zero: to [lo], by the
   lemma [inward], or to a zero if [q] is 0. *)
fun inward_tac (mode, inward) =
  RULE_ASSUM_TAC (SIMP_RULE bool_ss
    [word1_distinct, realTheory.REAL_MUL_LNEG]) >>
  Cases_on `q = 0`
  >- (`float_is_zero (round ^mode sx : ('t,'w) float)`
        suffices_by result_tac >>
      RULE_ASSUM_TAC (SIMP_RULE bool_ss [markerTheory.Abbrev_def]) >>
      qpat_x_assum `q = 0 ==> _` mp_tac >>
      impl_tac >- first_assum ACCEPT_TAC >>
      strip_tac >> irule round_small_inward_is_zero >>
      qpat_assum `abs sx = x` (fn th => rewrite_tac [th]) >>
      simp_tac (srw_ss()) [] >> qpat_assum `sx = _` SUBST1_TAC >>
      rpt conj_tac >> linear_tac) >>
  `round ^mode sx = lo` suffices_by result_tac >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [markerTheory.Abbrev_def]) >>
  first_x_assum drule >> strip_tac >>
  `0 < ulp (:'t # 'w)` by simp [ulp_def] >>
  irule inward >> neighbour_tac;

Resume smt_float_round_cell[RTP]:
  reverse (wordsLib.Cases_on_word_value `sign`)
  >- (`round roundTowardPositive sx = hi` suffices_by
        result_tac >>
      RULE_ASSUM_TAC (SIMP_RULE bool_ss [markerTheory.Abbrev_def]) >>
      qpat_assum `next_hi lo = hi` (SUBST1_TAC o SYM) >>
      irule round_RTP_positive_next_hi >> neighbour_tac) >>
  inward_tac (``roundTowardPositive``, round_RTP_negative_inward)
QED

Resume smt_float_round_cell[RTN]:
  reverse (wordsLib.Cases_on_word_value `sign`)
  >- inward_tac (``roundTowardNegative``, round_RTN_positive_inward) >>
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
     mp_tac (Q.INST [`r` |-> `q`] smtfp_circuit_endpoint_cell_ULP) >>
     impl_tac >- simp [] >>
     disch_then SUBST1_TAC >>
     asm_simp_tac bool_ss [realTheory.REAL_MUL_LID]) >>
  irule round_roundTowardZero >> rpt conj_tac
  >- (qexists_tac `float_to_real lo` >> rpt conj_tac
      >- (irule smtfp_float_value_finite >> simp []) >>
      linear_tac) >>
  linear_tac
QED

Resume smt_float_round_cell[RNA]:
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
  `0 < ulp (:'t # 'w)` by simp [ulp_def] >>
  `ULP (lo.Exponent, (:'t)) = cell` by
    (qunabbrev_tac `lo` >>
     mp_tac (Q.INST [`r` |-> `q`] smtfp_circuit_endpoint_cell_ULP) >>
     impl_tac >- simp [] >>
     disch_then SUBST1_TAC >>
     asm_simp_tac bool_ss [realTheory.REAL_MUL_LID]) >>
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
             conj_tac >- first_assum ACCEPT_TAC >>
             conj_tac >- simp [wordsTheory.n2w_11, LESS_MOD] >>
             qunabbrev_tac `hi` >>
             mp_tac (Q.INST [`r` |-> `q + 1`]
               smtfp_circuit_endpoint_cell_ULP) >>
             impl_tac
             >- (rpt conj_tac >> TRY (simp [] >> NO_TAC) >>
                 strip_tac >> first_x_assum drule >> decide_tac) >>
             disch_then SUBST1_TAC >> asm_simp_tac bool_ss []) >>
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
         >- (mp_tac (Q.INST [`r` |-> `q + 1`]
               smtfp_circuit_endpoint_cell_ULP) >>
             impl_tac >- simp [] >>
             disch_then SUBST1_TAC >>
             asm_simp_tac bool_ss [realTheory.REAL_MUL_LID])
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

(* The rounding of a number at or beyond the largest float or the threshold,
   and the zero sign that [smt_float_round] adds. *)
val round_thms =
  [smt_float_round_def, smt_round_def, LET_THM, word1_distinct,
   TypeBase.case_def_of ``:smt_rounding``,
   smtfp_circuit_RNE_positive_overflow_band,
   smtfp_circuit_RNE_negative_overflow_band,
   smtfp_circuit_RNA_positive_overflow_band,
   smtfp_circuit_RNA_negative_overflow_band,
   round_tiesToAway_overflow,
   round_roundTiesToEven_plus_infinity, round_roundTiesToEven_minus_infinity,
   round_roundTowardPositive_plus_infinity, round_roundTowardPositive_bottom,
   round_roundTowardNegative_top, round_roundTowardNegative_minus_infinity,
   round_roundTowardZero_top, round_roundTowardZero_bottom];

(* The top cell starts at the largest float; [e] is its biased exponent and
   [q] the largest significand.  Above the cell, and in it when rounding goes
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
  >- (`x < &(q + 1) * cell` by linear_tac >>
      pop_assum (fn th => rewrite_tac [th]) >>
      qpat_x_assum `x = _` SUBST1_TAC >>
      rewrite_tac [smtfp_real_round_up_def, realTheory.REAL_SUB_REFL] >>
      qpat_x_assum `cell = _` SUBST1_TAC >>
      `0 < q` by (Cases_on `q` >> fs []) >>
      irule smt_float_round_endpoint >> asm_rewrite_tac [] >>
      decide_tac) >>
  `largest (:'t # 'w) < x /\ x - &q * cell <> 0` by
    (qpat_x_assum `x <> &q * cell` mp_tac >> linear_tac) >>
  `-x < -largest (:'t # 'w)` by linear_tac >>
  `!m. smtfp_real_round_up m sign q (x - &q * cell) cell <=>
       case m of
         RNE => ~(x < threshold (:'t # 'w))
       | RNA => ~(x < threshold (:'t # 'w))
       | RTP => sign = 0w
       | RTN => sign = 1w
       | RTZ => F` by
    (Cases >> asm_simp_tac (bool_ss ++ boolSimps.LET_ss)
       [smtfp_real_round_up_def, TypeBase.case_def_of ``:smt_rounding``] >>
     linear_tac) >>
  `x < threshold (:'t # 'w) ==> x < &(q + 1) * cell` by linear_tac >>
  (* keep the bounds folded in the mode cases *)
  rpt (qpat_x_assum `largest _ = _` kall_tac) >>
  qpat_x_assum `threshold _ = _` kall_tac >>
  qpat_x_assum `&(q + 1) * cell = _` kall_tac >>
  qpat_x_assum `q = _` kall_tac >> qpat_x_assum `q + 1 = _` kall_tac >>
  qpat_x_assum `cell = _` kall_tac >> qpat_x_assum `e = _` kall_tac >>
  `~(x < threshold (:'t # 'w)) ==> threshold (:'t # 'w) <= x` by
    simp [realTheory.REAL_NOT_LT] >>
  Cases_on `x < threshold (:'t # 'w)` >>
  Cases_on `x < &(q + 1) * cell` >> Cases_on `mode` >>
  wordsLib.Cases_on_word_value `sign` >>
  fs (smtfp_circuit_overflow_rep :: round_thms)
QED

(* A number [r] in units rounds to odd to [n] if [n] is [r], or an odd number
   closer than 1 to [r] that is large enough to decide every rounding. *)
Definition smtfp_round_to_odd_def:
  smtfp_round_to_odd t (n : num) (r : real) <=>
    r = &n \/
    ODD n /\ &n - 1 < r /\ r < &n + 1 /\ 2 ** (t + 2) <= n
End

Theorem smtfp_round_to_odd_floor:
  !t (r : real) n.
    0 <= r /\ n = NUM_FLOOR r /\ (r = &n \/ 2 ** (t + 2) <= n) ==>
    smtfp_round_to_odd t (if r = &n \/ ODD n then n else n + 1) r
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
  `&n <= r /\ r < &n + 1` by
    (asm_rewrite_tac [GSYM realTheory.NUM_FLOOR_LET, LESS_EQ_REFL] >>
     irule realTheory.NUM_FLOOR_LE >> first_assum ACCEPT_TAC) >>
  (* [n = flr r] and [r = &n] would rewrite into each other *)
  qpat_x_assum `n = _` kall_tac >>
  Cases_on `r = &n` >- asm_simp_tac bool_ss [smtfp_round_to_odd_def] >>
  `&n < r` by metis_tac [realTheory.REAL_LE_LT] >>
  `2 ** (t + 2) <= n` by metis_tac [] >>
  Cases_on `ODD n` >>
  asm_simp_tac bool_ss [smtfp_round_to_odd_def, ODD_ADD,
    EVAL ``ODD 1``, GSYM realTheory.REAL_OF_NUM_ADD] >>
  rpt conj_tac >> TRY disj2_tac >> rpt conj_tac >> TRY decide_tac >>
  qpat_x_assum `&n < r` mp_tac >> qpat_x_assum `r < _` mp_tac >>
  realLib.REAL_ARITH_TAC
QED

Theorem smtfp_round_to_odd_jam:
  !t m d (r : real).
    r = &m / 2 pow d /\ (m MOD 2 ** d = 0 \/ 2 ** (t + 2 + d) <= m) ==>
    smtfp_round_to_odd t (smtfp_jam m d) r
Proof
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  `0 < 2 ** d /\ 0 < (2 : real) pow d` by simp [] >>
  `m = m DIV 2 ** d * 2 ** d + m MOD 2 ** d /\ m MOD 2 ** d < 2 ** d` by
    (MATCH_MP_TAC (Q.SPEC `2 ** d` DIVISION) >> simp []) >>
  qabbrev_tac `q = m DIV 2 ** d` >>
  qabbrev_tac `s = m MOD 2 ** d` >>
  `r = &q + &s / 2 pow d` by
    (`(&m : real) = &q * 2 pow d + &s` by
       simp [realTheory.REAL_OF_NUM_POW, realTheory.REAL_OF_NUM_MUL,
             realTheory.REAL_OF_NUM_ADD] >>
     asm_simp_tac bool_ss [realTheory.real_div, realTheory.REAL_ADD_RDISTRIB,
       GSYM realTheory.REAL_MUL_ASSOC] >>
     simp [realTheory.REAL_MUL_RINV, realTheory.REAL_LT_IMP_NE]) >>
  `smtfp_jam m d = if s <> 0 /\ EVEN q then q + 1 else q` by
    (simp [smtfp_jam_def, Abbr `q`, Abbr `s`] >> rw []) >>
  (* [m] and the abbreviations of [q] and [s] would rewrite each other *)
  qpat_x_assum `m = _ + _` kall_tac >>
  Cases_on `s = 0`
  >- (`smtfp_jam m d = q` by
        (qpat_x_assum `smtfp_jam _ _ = _` SUBST1_TAC >> asm_rewrite_tac []) >>
      `r = &q` by
        (qpat_x_assum `r = &q + _` SUBST1_TAC >>
         asm_rewrite_tac [realTheory.real_div, realTheory.REAL_MUL_LZERO,
           realTheory.REAL_ADD_RID]) >>
      asm_rewrite_tac [smtfp_round_to_odd_def]) >>
  `0 < (&s : real) / 2 pow d /\ (&s : real) / 2 pow d < 1` by
    (`(&s : real) < 2 pow d /\ 0 < (&s : real)` by
       (simp [realTheory.REAL_OF_NUM_POW] >> decide_tac) >>
     simp [realTheory.REAL_LT_DIV, realTheory.REAL_LT_LDIV_EQ]) >>
  `ODD (smtfp_jam m d) /\ q <= smtfp_jam m d /\ smtfp_jam m d <= q + 1` by
    (qpat_x_assum `smtfp_jam _ _ = _` SUBST1_TAC >>
     Cases_on `EVEN q` >>
     asm_simp_tac arith_ss [ODD_EVEN, GSYM ADD1, EVEN]) >>
  `&(smtfp_jam m d) = (&q : real) \/
   &(smtfp_jam m d) = (&q : real) + 1` by
    (simp_tac bool_ss [realTheory.REAL_OF_NUM_ADD, realTheory.REAL_OF_NUM_EQ]
     >> decide_tac) >>
  `&(smtfp_jam m d) - 1 < r /\ r < &(smtfp_jam m d) + 1` by
    (qpat_x_assum `r = &q + _` mp_tac >>
     qpat_x_assum `0 < &s / _` mp_tac >>
     qpat_x_assum `&s / _ < 1` mp_tac >>
     pop_assum mp_tac >> realLib.REAL_ARITH_TAC) >>
  `2 ** (t + 2) <= smtfp_jam m d` by
    (`EVEN (2 ** (t + 2))` by simp [EVEN_EXP] >>
     `2 ** (t + 2 + d) <= m` by
       (qpat_x_assum `s = 0 \/ _` mp_tac >> asm_rewrite_tac []) >>
     qpat_x_assum `EVEN (2 ** _)` (fn even =>
       rewrite_tac [GSYM NOT_LESS, MATCH_MP smtfp_jam_even_lt even]) >>
     rewrite_tac [NOT_LESS, GSYM EXP_ADD] >> first_assum ACCEPT_TAC) >>
  simp_tac bool_ss [smtfp_round_to_odd_def] >> disj2_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* [smtfp_mul_encode] for a number given as [n] units of
   [2 pow scale / 2 pow (off + INT_MAX (:'w) + dimindex (:'t))]. *)
Definition smtfp_scaled_encode_def:
  smtfp_scaled_encode mode (format : ('t,'w) smtfp) (sign : word1)
      (off : num) (scale : num) (n : num) =
    if n = 0 then smtfp_bits sign 0w 0w
    else
      let fraction_width = dimindex (:'t) in
      let maximum_exponent = dimword (:'w) - 2 in
      let exponent =
        smtfp_mul_encoded_exponent maximum_exponent fraction_width
          off scale n in
      let divisor = smtfp_mul_divisor off exponent scale in
      let quotient = smtfp_mul_quotient off exponent scale n in
      let remainder = smtfp_mul_remainder off exponent scale n in
      let rounded =
        smtfp_circuit_round mode sign quotient remainder divisor in
        smtfp_circuit_pack mode format sign maximum_exponent fraction_width
          exponent rounded
End

Theorem smtfp_mul_encode_scaled:
  smtfp_mul_encode mode (format : ('t,'w) smtfp) sign scale n =
  smtfp_scaled_encode mode format sign (INT_MAX (:'w) + dimindex (:'t))
    scale n
Proof
  simp [smtfp_mul_encode_def, smtfp_scaled_encode_def]
QED

Theorem smtfp_maximum_exponent_bound[local]:
  2 <= dimindex (:'w) ==> 2 <= dimword (:'w) - 2
Proof
  strip_tac >>
  `2 ** 2 <= 2 ** dimindex (:'w)` by simp [EXP_BASE_LE_MONO] >>
  pop_assum mp_tac >> CONV_TAC (LAND_CONV (LAND_CONV EVAL)) >>
  simp_tac bool_ss [wordsTheory.dimword_def] >> DECIDE_TAC
QED

Theorem smtfp_circuit_encode_scaled:
  2 <= dimindex (:'w) /\ 0 < scale ==>
  smtfp_circuit_encode mode (format : ('t,'w) smtfp) sign scale n =
  smtfp_scaled_encode mode format sign 0 scale n
Proof
  strip_tac >>
  drule smtfp_maximum_exponent_bound >> strip_tac >>
  Cases_on `n = 0` >>
  simp [smtfp_circuit_encode_def, smtfp_scaled_encode_def] >>
  `smtfp_mul_encoded_exponent (dimword (:'w) - 2) (dimindex (:'t)) 0
     scale n =
   smtfp_circuit_encoded_exponent (dimword (:'w) - 2) (dimindex (:'t))
     scale n` by
    simp [smtfp_mul_encoded_exponent_def,
          smtfp_mul_wanted_exponent_def,
          smtfp_circuit_encoded_exponent_def,
          smtfp_circuit_wanted_exponent_def] >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac `e = smtfp_circuit_encoded_exponent (dimword (:'w) - 2)
    (dimindex (:'t)) scale n` >>
  `1 <= e` by
    (simp [Abbr `e`, smtfp_circuit_encoded_exponent_def,
           smtfp_circuit_wanted_exponent_def, MIN_DEF, MAX_DEF] >> rw []) >>
  `MAX 1 e = e` by rw [MAX_DEF] >>
  simp [smtfp_circuit_rounded_def, smtfp_circuit_quotient_def,
        smtfp_circuit_remainder_def, smtfp_circuit_divisor_def,
        smtfp_circuit_shift_def, smtfp_circuit_effective_exponent_def,
        smtfp_mul_quotient_def, smtfp_mul_remainder_def,
        smtfp_mul_divisor_def, smtfp_mul_shift_right_def] >>
  Cases_on `scale <= e` >> Cases_on `e <= scale` >> simp [] >>
  `e = scale` by decide_tac >> simp []
QED
