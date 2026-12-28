(* Copyright (c) 2026 The HOL4 contributors. *)

(* Rounding a real number that lies between two neighbouring floating-point
   values.  A cell is the distance between the two neighbours, and the rest is
   the distance of the number's magnitude from the neighbour closer to zero.
   The number need not be a multiple of the least ULP, so these results apply
   to products, quotients and roots as well as to sums.

   They give the correctness of the encoder for a number held as an integer
   that rounds to odd, and of the multiplication circuit of [smtfloat]. *)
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

Theorem smtfp_four_le_dimword[local]:
  2 <= dimindex (:'w) ==> 4 <= dimword (:'w)
Proof
  strip_tac >>
  `2 ** 2 <= 2 ** dimindex (:'w)` by simp [EXP_BASE_LE_MONO] >>
  fs [wordsTheory.dimword_def]
QED

(* The first subnormal cell includes zero and the nearest-mode half tie. *)
Theorem smt_float_round_initial_cell:
  !mode (format : ('t,'w) smtfp) (x : real).
    2 <= dimindex (:'w) /\ 0 < abs x /\ abs x < ulp (:'t # 'w) ==>
    smt_float_round mode (x < 0) x =
    smtfp_rep (smtfp_circuit_endpoint format (if x < 0 then 1w else 0w) 1
      (if smtfp_real_round_up mode (if x < 0 then 1w else 0w) 0
            (abs x) (ulp (:'t # 'w)) then 1 else 0))
Proof
  rpt strip_tac >>
  `4 <= dimword (:'w)` by metis_tac [smtfp_four_le_dimword] >>
  `1 <= dimword (:'w) - 2` by decide_tac >>
  qabbrev_tac `sign = if x < 0 then (1w : word1) else 0w` >>
  `(sign = 1w <=> x < 0) /\
   (if sign = 0w then abs x else -abs x) = x` by
    (qunabbrev_tac `sign` >> Cases_on `x < 0` >>
     asm_simp_tac (srw_ss()) [word1_distinct, realTheory.abs,
       GSYM realTheory.REAL_NOT_LT, realTheory.REAL_NEG_NEG]) >>
  mp_tac (Q.SPECL [`mode`, `format`, `sign`, `1`, `0`, `abs x`,
    `ulp (:'t # 'w)`] smt_float_round_cell) >>
  impl_tac >- (asm_simp_tac (srw_ss()) [realTheory.POW_0]) >>
  asm_simp_tac (srw_ss()) []
QED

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
  `4 <= dimword (:'w)` by simp [smtfp_four_le_dimword] >>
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
    MATCH_ACCEPT_TAC (Q.INST [`magnitude` |-> `m`, `shift` |-> `d`]
      smtfp_circuit_division) >>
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

(* Jamming keeps a number that is itself only rounded to odd: the sticky bit
   may be set a second time, with fewer bits kept. *)
Theorem smtfp_round_to_odd_jam_odd:
  !t u n d r.
    smtfp_round_to_odd u n r /\ 2 ** (t + 2 + d) <= n ==>
    smtfp_round_to_odd t (smtfp_jam n d) (r / 2 pow d)
Proof
  rpt strip_tac >>
  qpat_x_assum `smtfp_round_to_odd u n r`
    (strip_assume_tac o REWRITE_RULE [smtfp_round_to_odd_def])
  >- (irule smtfp_round_to_odd_jam >> simp []) >>
  Cases_on `d = 0` >- fs [smtfp_round_to_odd_def] >>
  `0 < 2 ** d /\ 0 < (2 : real) pow d` by simp [] >>
  `2 ** (t + 2) <= n DIV 2 ** d` by
    asm_simp_tac bool_ss [X_LE_DIV, GSYM EXP_ADD] >>
  `n = n DIV 2 ** d * 2 ** d + n MOD 2 ** d /\ n MOD 2 ** d < 2 ** d` by
    MATCH_ACCEPT_TAC (Q.INST [`magnitude` |-> `n`, `shift` |-> `d`]
      smtfp_circuit_division) >>
  qabbrev_tac `q = n DIV 2 ** d` >> qabbrev_tac `s = n MOD 2 ** d` >>
  `smtfp_jam n d = if s <> 0 /\ EVEN q then q + 1 else q` by
    (simp [smtfp_jam_def, Abbr `q`, Abbr `s`] >> rw []) >>
  `n = q * 2 ** d + s` by first_assum ACCEPT_TAC >>
  qpat_x_assum `n = _ + _` (fn th => assume_tac (SYM th)) >>
  `EVEN (q * 2 ** d)` by simp [EVEN_MULT, EVEN_EXP] >>
  `s <> 0` by
    (strip_tac >> `n = q * 2 ** d` by decide_tac >> metis_tac [EVEN_ODD]) >>
  `(q + 1) * 2 ** d = q * 2 ** d + 2 ** d` by
    simp_tac bool_ss [RIGHT_ADD_DISTRIB, MULT_CLAUSES] >>
  `q * 2 ** d + 1 <= n /\ n + 1 <= (q + 1) * 2 ** d` by decide_tac >>
  `(&(q * 2 ** d) : real) + 1 <= &n /\
   (&n : real) + 1 <= &((q + 1) * 2 ** d)` by
    (rewrite_tac [realTheory.REAL_OF_NUM_ADD, realTheory.REAL_OF_NUM_LE] >>
     conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `(q + 1) * _ = _` kall_tac >>
  `(&(q * 2 ** d) : real) = &q * 2 pow d /\
   (&((q + 1) * 2 ** d) : real) = (&q + 1) * 2 pow d` by
    simp_tac bool_ss [GSYM realTheory.REAL_OF_NUM_ADD,
      GSYM realTheory.REAL_OF_NUM_MUL, GSYM realTheory.REAL_OF_NUM_POW] >>
  `&q * 2 pow d < r /\ r < (&q + 1) * 2 pow d` by
    (qpat_x_assum `_ + 1 <= &n` mp_tac >>
     qpat_x_assum `&n + 1 <= _` mp_tac >>
     qpat_x_assum `&n - 1 < r` mp_tac >> qpat_x_assum `r < &n + 1` mp_tac >>
     asm_rewrite_tac [] >>
     rpt (pop_assum kall_tac) >> realLib.REAL_ARITH_TAC) >>
  `&q < r / 2 pow d /\ r / 2 pow d < &q + 1` by
    asm_simp_tac bool_ss
      [realTheory.REAL_LT_RDIV_EQ, realTheory.REAL_LT_LDIV_EQ] >>
  `smtfp_jam n d = if EVEN q then q + 1 else q` by
    (qpat_x_assum `smtfp_jam _ _ = _` SUBST1_TAC >> asm_rewrite_tac []) >>
  simp_tac bool_ss [smtfp_round_to_odd_def] >> disj2_tac >>
  Cases_on `EVEN q` >>
  asm_simp_tac bool_ss [GSYM realTheory.REAL_OF_NUM_ADD, ODD_EVEN, EVEN_ADD,
    EVAL ``EVEN 1``] >>
  rpt conj_tac >> TRY (decide_tac >> NO_TAC) >>
  qpat_x_assum `&q < _` mp_tac >> qpat_x_assum `_ < &q + 1` mp_tac >>
  rpt (pop_assum kall_tac) >> realLib.REAL_ARITH_TAC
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

Theorem smtfp_circuit_encode_scaled:
  2 <= dimindex (:'w) /\ 0 < scale ==>
  smtfp_circuit_encode mode (format : ('t,'w) smtfp) sign scale n =
  smtfp_scaled_encode mode format sign 0 scale n
Proof
  strip_tac >>
  `1 <= dimword (:'w) - 2` by
    (drule smtfp_four_le_dimword >> decide_tac) >>
  drule_then (qspecl_then [`scale`, `n`, `dimindex (:'t)`] strip_assume_tac)
    (GEN_ALL smtfp_circuit_effective_encoded) >>
  `smtfp_mul_encoded_exponent (dimword (:'w) - 2) (dimindex (:'t)) 0
     scale n =
   smtfp_circuit_encoded_exponent (dimword (:'w) - 2) (dimindex (:'t))
     scale n` by
    simp [smtfp_mul_encoded_exponent_def, smtfp_mul_wanted_exponent_def,
          smtfp_circuit_encoded_exponent_def,
          smtfp_circuit_wanted_exponent_def] >>
  Cases_on `n = 0` >>
  simp [smtfp_circuit_encode_def, smtfp_scaled_encode_def,
        smtfp_circuit_rounded_def, smtfp_circuit_quotient_def,
        smtfp_circuit_remainder_def, smtfp_circuit_divisor_def,
        smtfp_circuit_shift_def,
        smtfp_mul_quotient_def, smtfp_mul_remainder_def,
        smtfp_mul_divisor_def, smtfp_mul_shift_right_def] >>
  qabbrev_tac `e = smtfp_circuit_encoded_exponent (dimword (:'w) - 2)
    (dimindex (:'t)) scale n` >>
  Cases_on `scale <= e` >> Cases_on `e <= scale` >> simp [] >>
  `e = scale` by decide_tac >> simp []
QED

(* The quotient has at most [m] bits exactly if the value has. *)
Theorem smtfp_mul_quotient_lt:
  0 < n ==>
  (smtfp_mul_quotient off e scale n < 2 ** m <=>
   LOG2 n + scale < m + off + e)
Proof
  strip_tac >>
  `n <> 0` by decide_tac >>
  simp_tac bool_ss [smtfp_mul_quotient_def, smtfp_mul_divisor_def,
    smtfp_mul_shift_right_def] >>
  IF_CASES_TAC
  >- (`n * 2 ** (scale - (off + e)) <> 0` by
        asm_simp_tac arith_ss [MULT_EQ_0, EXP_EQ_0] >>
      `0 < n` by decide_tac >>
      `LOG2 (n * 2 ** (scale - (off + e))) = LOG2 n + (scale - (off + e))` by
        asm_simp_tac bool_ss [bitTheory.LOG2_def,
          logrootTheory.LOG2_MULT_EXP] >>
      asm_simp_tac bool_ss [bitTheory.LT_TWOEXP] >>
      decide_tac) >>
  `0 < 2 ** (off + e - scale)` by simp [] >>
  asm_simp_tac bool_ss [DIV_LT_X, GSYM EXP_ADD, bitTheory.LT_TWOEXP] >>
  decide_tac
QED

(* The quotient and remainder are those of the division of [n], shifted to the
   left, by the divisor. *)
Theorem smtfp_mul_division:
  smtfp_mul_quotient off e scale n * smtfp_mul_divisor off e scale +
    smtfp_mul_remainder off e scale n =
  n * 2 ** (scale - (off + e)) /\
  smtfp_mul_remainder off e scale n < smtfp_mul_divisor off e scale
Proof
  simp_tac bool_ss [smtfp_mul_quotient_def, smtfp_mul_remainder_def,
    smtfp_mul_divisor_def, smtfp_mul_shift_right_def] >>
  IF_CASES_TAC
  >- (`off + e - scale = 0` by decide_tac >>
      asm_simp_tac arith_ss [EXP]) >>
  `scale - (off + e) = 0` by decide_tac >>
  `0 < 2 ** (off + e - scale)` by simp [] >>
  drule DIVISION >> disch_then (qspec_then `n` strip_assume_tac) >>
  asm_simp_tac bool_ss [EXP, MULT_CLAUSES] >>
  qpat_x_assum `n = _` (ACCEPT_TAC o SYM)
QED

(* The encoded exponent is in range, and it is the least one exactly as long
   as the quotient has no hidden bit. *)
Theorem smtfp_mul_encoded_exponent_bounds:
  1 <= maximum_exponent /\ 0 < n /\
  e = smtfp_mul_encoded_exponent maximum_exponent fraction_width off
        scale n ==>
  1 <= e /\ e <= maximum_exponent /\
  (smtfp_mul_quotient off e scale n < 2 ** fraction_width ==> e = 1) /\
  (e < maximum_exponent ==>
   smtfp_mul_quotient off e scale n < 2 ** (fraction_width + 1))
Proof
  strip_tac >>
  asm_simp_tac bool_ss [smtfp_mul_quotient_lt] >>
  simp [smtfp_mul_encoded_exponent_def, smtfp_mul_wanted_exponent_def,
    MIN_DEF, MAX_DEF] >>
  rw []
QED

(* A rest that is the remainder [r], or lies closer than 1 to an odd [r]
   while the borders and the midpoint of the cell are even, rounds as [r]
   does. *)
Theorem smtfp_real_round_up_units[local]:
  0 < k /\ r < d /\
  (s = &r \/ ODD r /\ (?h. d = 4 * h) /\ &r - 1 < s /\ s < &r + 1) ==>
  0 <= s * k /\ s * k < &d * k /\
  (smtfp_real_round_up mode sign q (s * k) (&d * k) <=>
   smtfp_circuit_round_up mode sign q r d)
Proof
  strip_tac >>
  `0 <= s /\ s < &d /\ (s = 0 <=> r = 0) /\ (&d < 2 * s <=> d < 2 * r) /\
   (&d = 2 * s <=> d = 2 * r)`
    suffices_by
    (strip_tac >>
     `&d * k < 2 * (s * k) <=> &d < 2 * s` by
       (rewrite_tac [realTheory.REAL_MUL_ASSOC] >>
        irule realTheory.REAL_LT_RMUL >> first_assum ACCEPT_TAC) >>
     `&d * k = 2 * (s * k) <=> &d = 2 * s` by
       (rewrite_tac [realTheory.REAL_MUL_ASSOC, realTheory.REAL_EQ_RMUL] >>
        metis_tac [realTheory.REAL_LT_IMP_NE]) >>
     `&d * k <= 2 * (s * k) <=> &d <= 2 * s` by
       (rewrite_tac [realTheory.REAL_MUL_ASSOC] >>
        irule realTheory.REAL_LE_RMUL >> first_assum ACCEPT_TAC) >>
     `&d <= 2 * s <=> d <= 2 * r` by
       asm_rewrite_tac [realTheory.REAL_LE_LT, LESS_OR_EQ] >>
     rpt conj_tac
     >- (irule realTheory.REAL_LE_MUL >> simp [realTheory.REAL_LT_IMP_LE])
     >- asm_simp_tac bool_ss [realTheory.REAL_LT_RMUL] >>
     Cases_on `mode` >>
     asm_simp_tac (srw_ss())
       [smtfp_real_round_up_def, smtfp_circuit_round_up_def,
        realTheory.REAL_ENTIRE, realTheory.REAL_LT_IMP_NE])
  >- (`2 * &r = (&(2 * r) : real)` by
        simp [realTheory.REAL_OF_NUM_MUL] >>
      simp []) >>
  `?a. r = 2 * a + 1` by
    (qpat_assum `ODD r` mp_tac >> metis_tac [ODD_EXISTS, ADD1]) >>
  `(&r : real) = 2 * &a + 1 /\ (&d : real) = 4 * &h` by
    simp [realTheory.REAL_OF_NUM_MUL, realTheory.REAL_OF_NUM_ADD] >>
  `0 <= (&a : real)` by simp [] >>
  `a + 1 <= 2 * h` by decide_tac >>
  `(&a : real) + 1 <= 2 * &h` by
    asm_simp_tac bool_ss [realTheory.REAL_OF_NUM_MUL,
      realTheory.REAL_OF_NUM_ADD, realTheory.REAL_OF_NUM_LE] >>
  Cases_on `h <= a`
  >- (`r <> 0 /\ d <> 2 * r /\ d < 2 * r` by decide_tac >>
      `(&h : real) <= &a` by
        asm_simp_tac bool_ss [realTheory.REAL_OF_NUM_LE] >>
      asm_rewrite_tac [] >> RealArith.REAL_ASM_ARITH_TAC) >>
  `r <> 0 /\ d <> 2 * r /\ ~(d < 2 * r)` by decide_tac >>
  `a + 1 <= h` by decide_tac >>
  `(&a : real) + 1 <= &h` by
    asm_simp_tac bool_ss [realTheory.REAL_OF_NUM_ADD,
      realTheory.REAL_OF_NUM_LE] >>
  asm_rewrite_tac [] >> RealArith.REAL_ASM_ARITH_TAC
QED

Theorem smtfp_real_cross_multiply[local]:
  0 < (c : real) /\ 0 < g /\ a * b * g = f * d * c ==>
  a / c * b = f / g * d
Proof
  strip_tac >>
  `a / c * b = a * b / c /\ f / g * d * c = f * d * c / g` by
    simp_tac bool_ss [realTheory.real_div,
      AC realTheory.REAL_MUL_ASSOC realTheory.REAL_MUL_COMM] >>
  asm_simp_tac bool_ss [realTheory.REAL_EQ_LDIV_EQ] >>
  asm_simp_tac bool_ss [realTheory.REAL_EQ_RDIV_EQ]
QED

(* The quotient and remainder of [n] describe the cell of a number [x] that
   rounds to odd to [n] units, unless [x] is beyond the top binade. *)
Theorem smtfp_round_to_odd_cell[local]:
  (x * 2 pow (off + INT_MAX (:'w) + dimindex (:'t)) / 2 pow scale = &n \/
   ODD n /\
   &n - 1 < x * 2 pow (off + INT_MAX (:'w) + dimindex (:'t)) / 2 pow scale /\
   x * 2 pow (off + INT_MAX (:'w) + dimindex (:'t)) / 2 pow scale < &n + 1 /\
   (2 ** (dimindex (:'t) + 2) <= n \/ scale < off)) /\
  0 < n /\ 1 <= e /\
  cell = 2 pow (e - 1) * ulp (:'t # 'w) /\
  q = smtfp_mul_quotient off e scale n /\
  r = smtfp_mul_remainder off e scale n /\
  d = smtfp_mul_divisor off e scale ==>
  (&q * cell <= x /\ x < &(q + 1) * cell /\
   !mode sign. smtfp_real_round_up mode sign q (x - &q * cell) cell <=>
               smtfp_circuit_round_up mode sign q r d) \/
  (2 ** (dimindex (:'t) + 1) <= q /\
   &(2 ** (dimindex (:'t) + 1)) * cell <= x)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `bias = off + INT_MAX (:'w) + t` >>
  qabbrev_tac `unit : real = 2 pow scale / 2 pow bias` >>
  `0 < unit` by simp [Abbr `unit`, realTheory.REAL_LT_DIV] >>
  `x * 2 pow bias / 2 pow scale = x / unit` by
    simp [Abbr `unit`, realTheory.real_div, realTheory.REAL_INV_MUL,
          realTheory.REAL_INV_INV, AC realTheory.REAL_MUL_COMM
          realTheory.REAL_MUL_ASSOC] >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  `0 < cell` by
    simp [ulp_def, realTheory.REAL_LT_MUL] >>
  `0 < d` by simp [smtfp_mul_divisor_def] >>
  (* the unit of [n] and the cell differ by a power of two *)
  `cell * &(2 ** (scale - (off + e))) = unit * &d` by
    (`cell = 2 pow e / 2 pow (INT_MAX (:'w) + t)` by
       (`2 pow e = 2 pow (e - 1) * 2 pow 1` by
          (rewrite_tac [GSYM realTheory.POW_ADD] >> simp []) >>
        asm_simp_tac bool_ss [ulp_def, ULP_def, realTheory.real_div,
          realTheory.REAL_MUL_ASSOC, Abbr `t`]) >>
     `&d = 2 pow (off + e - scale) /\
      &(2 ** (scale - (off + e))) = 2 pow (scale - (off + e))` by
       simp [smtfp_mul_divisor_def, smtfp_mul_shift_right_def,
             realTheory.REAL_OF_NUM_POW] >>
     `2 pow e * 2 pow (scale - (off + e)) * 2 pow bias =
      2 pow scale * 2 pow (off + e - scale) * 2 pow (INT_MAX (:'w) + t)` by
       (rewrite_tac [GSYM realTheory.POW_ADD] >> AP_TERM_TAC >>
        simp [Abbr `bias`]) >>
     qpat_x_assum `cell = _ / _` SUBST1_TAC >>
     asm_rewrite_tac [] >> qunabbrev_tac `unit` >>
     irule smtfp_real_cross_multiply >> asm_rewrite_tac [] >> simp []) >>
  qabbrev_tac `k = cell / &d` >>
  `0 < k` by simp [Abbr `k`, realTheory.REAL_LT_DIV] >>
  `cell = &d * k` by simp [Abbr `k`, realTheory.REAL_DIV_LMUL] >>
  `&(2 ** (scale - (off + e))) * k = unit` by
    (`~(&d = (0 : real))` by simp [] >>
     `&(2 ** (scale - (off + e))) * k * &d = unit * &d` by
       (qpat_x_assum `_ * _ = unit * _` (SUBST1_TAC o SYM) >>
        qpat_x_assum `cell = &d * k` (fn th => once_rewrite_tac [th]) >>
        CONV_TAC (AC_CONV (realTheory.REAL_MUL_ASSOC,
          realTheory.REAL_MUL_COMM))) >>
     metis_tac [realTheory.REAL_EQ_RMUL]) >>
  `r < d` by simp [smtfp_mul_division] >>
  `&n * unit = (&(q * d) + &r) * k` by
    (`q * d + r = n * 2 ** (scale - (off + e))` by
       asm_rewrite_tac [smtfp_mul_division] >>
     `(&(q * d) + &r : real) = &n * &(2 ** (scale - (off + e)))` by
       asm_rewrite_tac [realTheory.REAL_OF_NUM_ADD,
         realTheory.REAL_OF_NUM_MUL] >>
     asm_simp_tac bool_ss [GSYM realTheory.REAL_MUL_ASSOC]) >>
  `!s : real. x = (&(q * d) + s) * k /\
     (s = &r \/
      ODD r /\ (?h. d = 4 * h) /\ &r - 1 < s /\ s < &r + 1) ==>
     &q * cell <= x /\ x < &(q + 1) * cell /\
     (!mode sign. smtfp_real_round_up mode sign q (x - &q * cell) cell <=>
                  smtfp_circuit_round_up mode sign q r d)` by
    (gen_tac >> disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
     `x = &q * cell + s * k` by
       asm_simp_tac bool_ss [GSYM realTheory.REAL_OF_NUM_MUL,
         realTheory.REAL_ADD_RDISTRIB, realTheory.REAL_MUL_ASSOC] >>
     `&(q + 1) * cell = &q * cell + &d * k` by
       asm_simp_tac bool_ss [GSYM realTheory.REAL_OF_NUM_ADD,
         realTheory.REAL_ADD_RDISTRIB, realTheory.REAL_MUL_LID] >>
     `!mode sign. 0 <= s * k /\ s * k < &d * k /\
        (smtfp_real_round_up mode sign q (s * k) (&d * k) <=>
         smtfp_circuit_round_up mode sign q r d)` by
       (rpt gen_tac >> match_mp_tac smtfp_real_round_up_units >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `x - &q * cell = s * k` by
       asm_simp_tac bool_ss [realTheory.REAL_ADD_SUB] >>
     qpat_x_assum `x - _ = _` SUBST1_TAC >>
     qpat_x_assum `&(q + 1) * cell = _` SUBST1_TAC >>
     qpat_x_assum `x = &q * cell + _` SUBST1_TAC >>
     qpat_x_assum `cell = &d * k` SUBST1_TAC >>
     simp_tac bool_ss [realTheory.REAL_LE_ADDR, realTheory.REAL_LT_LADD] >>
     rpt conj_tac >> rpt gen_tac >>
     first_x_assum (qspecl_then [`mode`, `sign`] strip_assume_tac) >>
     first_assum ACCEPT_TAC) >>
  Cases_on `x / unit = &n`
  >- (disj1_tac >> first_x_assum (qspec_then `&r` irule) >>
      reverse conj_tac >- (disj1_tac >> REFL_TAC) >>
      `x = &n * unit` by
        (`~(unit = 0)` by simp [realTheory.REAL_LT_IMP_NE] >>
         metis_tac [realTheory.REAL_DIV_RMUL]) >>
      pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  `ODD n /\ &n - 1 < x / unit /\ x / unit < &n + 1 /\
   (~(scale + 2 <= off + e) ==> 2 ** (t + 2) <= n)` by
    (fs [] >> decide_tac) >>
  `x = x / unit * unit` by
    (`~(unit = 0)` by simp [realTheory.REAL_LT_IMP_NE] >>
     simp [realTheory.REAL_DIV_RMUL]) >>
  qabbrev_tac `v = x / unit` >>
  Cases_on `scale + 2 <= off + e`
  >- (`?h. d = 4 * h` by
        (qexists_tac `2 ** (off + e - (scale + 2))` >>
         `off + e - scale = SUC (SUC (off + e - (scale + 2)))` by
           decide_tac >>
         qpat_x_assum `d = _` SUBST1_TAC >>
         simp_tac bool_ss [smtfp_mul_divisor_def,
           smtfp_mul_shift_right_def] >>
         pop_assum SUBST1_TAC >> simp_tac bool_ss [EXP] >> decide_tac) >>
      `scale - (off + e) = 0` by
        (qpat_x_assum `scale + 2 <= off + e` mp_tac >>
         simp_tac arith_ss []) >>
      `k = unit` by
        (qpat_x_assum `&(2 ** (scale - (off + e))) * k = unit` mp_tac >>
         asm_simp_tac bool_ss [EXP, realTheory.REAL_MUL_LID]) >>
      `q * d + r = n` by
        (`q * d + r = n * 2 ** (scale - (off + e))` by
           (qpat_x_assum `q = _` SUBST1_TAC >>
            qpat_x_assum `r = _` SUBST1_TAC >>
            qpat_x_assum `d = smtfp_mul_divisor _ _ _` SUBST1_TAC >>
            MATCH_ACCEPT_TAC (CONJUNCT1 smtfp_mul_division)) >>
         pop_assum mp_tac >>
         asm_rewrite_tac [EXP, MULT_CLAUSES]) >>
      `ODD r` by
        (`~ODD (q * d)` by
           (qpat_x_assum `d = 4 * h` SUBST1_TAC >>
            simp_tac (srw_ss()) [ODD_MULT]) >>
         `ODD (q * d + r)` by
           (qpat_assum `q * d + r = n` (fn th => rewrite_tac [th]) >>
            first_assum ACCEPT_TAC) >>
         pop_assum mp_tac >> simp_tac bool_ss [ODD_ADD] >>
         qpat_x_assum `~ODD (q * d)` (fn th => rewrite_tac [th])) >>
      disj1_tac >> first_x_assum (mp_tac o Q.SPEC `&r + (v - &n)`) >>
      impl_tac >- (
        `(&n : real) = &(q * d) + &r` by
          asm_simp_tac bool_ss [realTheory.REAL_OF_NUM_ADD] >>
        conj_tac
        >- (`&(q * d) + (&r + (v - &n)) = (v : real)` by
              (qpat_x_assum `&n = _` SUBST1_TAC >> realLib.REAL_ARITH_TAC) >>
            pop_assum SUBST1_TAC >>
            qpat_x_assum `k = unit` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
        disj2_tac >>
        `&r - 1 < &r + (v - &n) /\ &r + (v - &n) < &r + (1 : real)` by
          (qpat_x_assum `&n - 1 < v` mp_tac >>
           qpat_x_assum `v < &n + 1` mp_tac >> realLib.REAL_ARITH_TAC) >>
        rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        qexists_tac `h` >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC) >>
  disj2_tac >>
  `2 ** (t + 2) <= n` by
    (first_x_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
  `~(n < 2 ** (t + 2))` by decide_tac >>
  `t + 2 <= LOG2 n` by
    (pop_assum mp_tac >> simp [bitTheory.LT_TWOEXP]) >>
  conj_tac
  >- (`~(q < 2 ** (t + 1))` by
        (asm_simp_tac bool_ss [smtfp_mul_quotient_lt] >> decide_tac) >>
      decide_tac) >>
  `cell <= 2 * unit` by
    (`1 <= (&(2 ** (scale - (off + e))) : real)` by simp [] >>
     `(&d : real) <= 2` by
       (simp [smtfp_mul_divisor_def, smtfp_mul_shift_right_def] >>
        `off + e - scale <= 1` by decide_tac >>
        `2 ** (off + e - scale) <= 2 ** 1` by
          asm_simp_tac arith_ss [EXP_BASE_LE_MONO] >>
        fs []) >>
     irule realTheory.REAL_LE_TRANS >>
     qexists_tac `cell * &(2 ** (scale - (off + e)))` >> conj_tac
     >- (mp_tac (Q.SPECL [`cell`, `1`, `&(2 ** (scale - (off + e)))`]
           realTheory.REAL_LE_LMUL) >>
         asm_simp_tac bool_ss [realTheory.REAL_MUL_RID]) >>
     asm_rewrite_tac [] >>
     mp_tac (Q.SPECL [`unit`, `&d`, `2`] realTheory.REAL_LE_LMUL) >>
     asm_simp_tac bool_ss [realTheory.REAL_MUL_COMM]) >>
  `2 ** (t + 2) + 1 <= n` by
    (`EVEN (2 ** (t + 2))` by simp [EVEN_EXP] >>
     `n <> 2 ** (t + 2)` by metis_tac [EVEN_ODD] >>
     decide_tac) >>
  `&(2 ** (t + 2)) <= v` by
    (`(&(2 ** (t + 2)) : real) + 1 <= &n` by
       asm_simp_tac bool_ss [realTheory.REAL_OF_NUM_ADD,
         realTheory.REAL_OF_NUM_LE] >>
     qpat_x_assum `&n - 1 < v` mp_tac >> pop_assum mp_tac >>
     realLib.REAL_ARITH_TAC) >>
  irule realTheory.REAL_LE_TRANS >>
  qexists_tac `&(2 ** (t + 1)) * (2 * unit)` >> conj_tac
  >- (mp_tac (Q.SPECL [`&(2 ** (t + 1))`, `cell`, `2 * unit`]
        realTheory.REAL_LE_LMUL) >>
      impl_tac >- simp [] >> strip_tac >> asm_rewrite_tac []) >>
  `&(2 ** (t + 1)) * (2 : real) = &(2 ** (t + 2))` by
    (`t + 2 = SUC (t + 1)` by decide_tac >>
     asm_simp_tac bool_ss [EXP, realTheory.REAL_OF_NUM_MUL, MULT_COMM]) >>
  asm_rewrite_tac [realTheory.REAL_MUL_ASSOC] >>
  qpat_x_assum `x = v * unit` (fn th => once_rewrite_tac [th]) >>
  mp_tac (Q.SPECL [`&(2 ** (t + 2))`, `v`, `unit`]
    realTheory.REAL_LE_RMUL) >>
  asm_simp_tac bool_ss []
QED

(* If [n] is a rounding to odd of the positive [x] expressed in units of
   [2 pow scale / 2 pow (off + INT_MAX (:'w) + dimindex (:'t))], the encoder
   returns the rounding of [x] with the sign [sign].  If the unit is at most a
   quarter of the least subnormal number, which is [scale < off], then [n] may
   be small. *)
Theorem smtfp_scaled_encode_correct_near:
  2 <= dimindex (:'w) /\ 0 < x /\
  (x * 2 pow (off + INT_MAX (:'w) + dimindex (:'t)) / 2 pow scale = &n \/
   ODD n /\
   &n - 1 < x * 2 pow (off + INT_MAX (:'w) + dimindex (:'t)) / 2 pow scale /\
   x * 2 pow (off + INT_MAX (:'w) + dimindex (:'t)) / 2 pow scale < &n + 1 /\
   (2 ** (dimindex (:'t) + 2) <= n \/ scale < off)) ==>
  (smt_float_round mode (sign = 1w) (if sign = 0w then x else -x) :
     ('t,'w) float) =
  smtfp_rep
    (smtfp_scaled_encode mode (format : ('t,'w) smtfp) sign off scale n)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `2 <= dimword (:'w) - 2` by
    (drule smtfp_four_le_dimword >> decide_tac) >>
  `0 < n` by
    (CCONTR_TAC >>
     `n = 0` by (qpat_x_assum `~(0 < n)` mp_tac >> decide_tac) >>
     `0 < x * 2 pow (off + INT_MAX (:'w) + dimindex (:'t)) / 2 pow scale` by
       (MATCH_MP_TAC realTheory.REAL_LT_DIV >> conj_tac
        >- (MATCH_MP_TAC realTheory.REAL_LT_MUL >> asm_rewrite_tac [] >>
            simp_tac (srw_ss()) []) >>
        simp_tac (srw_ss()) []) >>
     qpat_x_assum `_ \/ _` strip_assume_tac >>
     gvs [realTheory.REAL_LT_IMP_NE]) >>
  qabbrev_tac `m = dimword (:'w) - 2` >>
  qabbrev_tac `e = smtfp_mul_encoded_exponent m (dimindex (:'t))
    off scale n` >>
  qabbrev_tac `q = smtfp_mul_quotient off e scale n` >>
  qabbrev_tac `r = smtfp_mul_remainder off e scale n` >>
  qabbrev_tac `d = smtfp_mul_divisor off e scale` >>
  qabbrev_tac `rounded = smtfp_circuit_round mode sign q r d` >>
  `smtfp_scaled_encode mode (format : ('t,'w) smtfp) sign off scale n =
   smtfp_circuit_pack mode format sign m (dimindex (:'t)) e rounded` by
    (`n <> 0` by decide_tac >>
     asm_simp_tac bool_ss [smtfp_scaled_encode_def, LET_THM] >>
     simp [Abbr `rounded`, Abbr `q`, Abbr `r`, Abbr `d`, Abbr `e`,
       Abbr `m`]) >>
  pop_assum SUBST1_TAC >>
  `1 <= e /\ e <= m /\ (q < 2 ** dimindex (:'t) ==> e = 1) /\
   (e < m ==> q < 2 ** (dimindex (:'t) + 1))` by
    (qunabbrev_tac `q` >>
     match_mp_tac smtfp_mul_encoded_exponent_bounds >>
     asm_simp_tac arith_ss [Abbr `e`]) >>
  `q <= rounded /\ rounded <= q + 1` by
    simp [Abbr `rounded`, smtfp_circuit_round_bounds] >>
  qabbrev_tac `cell : real = 2 pow (e - 1) * ulp (:'t # 'w)` >>
  `0 < cell` by simp [Abbr `cell`, ulp_def, realTheory.REAL_LT_MUL] >>
  Q.SUBGOAL_THEN `&q * cell <= x /\ x < &(q + 1) * cell /\
   (!mode sign. smtfp_real_round_up mode sign q (x - &q * cell) cell <=>
                smtfp_circuit_round_up mode sign q r d) \/
   2 ** (dimindex (:'t) + 1) <= q /\
   &(2 ** (dimindex (:'t) + 1)) * cell <= x` assume_tac
  >- (irule smtfp_round_to_odd_cell >>
     qexistsl_tac [`e`, `n`, `off`, `scale`] >>
     simp [Abbr `cell`, Abbr `q`, Abbr `r`, Abbr `d`]) >>
  `2 ** (dimindex (:'t) + 1) - 1 + 1 = 2 ** (dimindex (:'t) + 1) /\
   2 ** dimindex (:'t) <= 2 ** (dimindex (:'t) + 1) - 1` by
    (`0 < 2 ** dimindex (:'t)` by simp [] >>
     simp [EXP_ADD]) >>
  Cases_on `e = m /\ 2 ** (dimindex (:'t) + 1) - 1 <= q`
  >- (qabbrev_tac `top = 2 ** (dimindex (:'t) + 1) - 1` >>
      `&top * cell <= x /\
       (x < &(top + 1) * cell /\
        ~smtfp_real_round_up mode sign top (x - &top * cell) cell <=>
        rounded = top)` by
        (qpat_x_assum `_ \/ _` strip_assume_tac
         >- (Cases_on `q = top`
             >- (gvs [Abbr `rounded`, smtfp_circuit_round_def] >>
                 rw []) >>
             `&(top + 1) * cell <= &q * cell /\ &top * cell <= &q * cell` by
               (conj_tac >> irule realTheory.REAL_LE_RMUL_IMP >>
                simp [realTheory.REAL_LT_IMP_LE]) >>
             conj_tac
             >- metis_tac [realTheory.REAL_LE_TRANS] >>
             `~(x < &(top + 1) * cell)` by
               metis_tac [realTheory.REAL_NOT_LT,
                          realTheory.REAL_LE_TRANS] >>
             `rounded <> top` by decide_tac >>
             asm_rewrite_tac []) >>
         `&top * cell <= &(2 ** (dimindex (:'t) + 1)) * cell` by
           (irule realTheory.REAL_LE_RMUL_IMP >>
            simp [realTheory.REAL_LT_IMP_LE, Abbr `top`]) >>
         conj_tac >- metis_tac [realTheory.REAL_LE_TRANS] >>
         `~(x < &(top + 1) * cell)` by
           asm_simp_tac bool_ss [realTheory.REAL_NOT_LT] >>
         `rounded <> top` by (qunabbrev_tac `top` >> decide_tac) >>
         asm_rewrite_tac []) >>
      mp_tac (Q.SPECL [`mode`, `format`, `sign`, `e`, `top`, `x`, `cell`]
        smt_float_round_cell_overflow) >>
      impl_tac >- simp [Abbr `top`, Abbr `cell`, Abbr `m`] >>
      disch_then SUBST1_TAC >> asm_rewrite_tac [] >> AP_TERM_TAC >>
      Cases_on `rounded = top`
      >- (`m <> 0 /\ rounded <= 2 ** (dimindex (:'t) + 1) /\
           rounded <> 2 ** (dimindex (:'t) + 1)` by
            (qunabbrev_tac `top` >> simp []) >>
          simp [smtfp_circuit_pack_endpoint, smtfp_circuit_endpoint_def] >>
          gvs []) >>
      asm_rewrite_tac [] >> CONV_TAC SYM_CONV >>
      irule smtfp_circuit_pack_overflow >>
      qunabbrev_tac `top` >> simp []) >>
  `q < 2 ** (dimindex (:'t) + 1)` by
    (Cases_on `e < m` >- metis_tac [] >>
     `e = m` by decide_tac >> gvs [] >> decide_tac) >>
  `q + 1 = 2 ** (dimindex (:'t) + 1) ==> e < m` by
    (strip_tac >> CCONTR_TAC >> `e = m` by decide_tac >> gvs []) >>
  `&q * cell <= x /\ x < &(q + 1) * cell /\
   (!mode sign. smtfp_real_round_up mode sign q (x - &q * cell) cell <=>
                smtfp_circuit_round_up mode sign q r d)` by
    (qpat_x_assum `_ \/ _` strip_assume_tac
     >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     `F` by decide_tac) >>
  mp_tac (Q.SPECL [`mode`, `format`, `sign`, `e`, `q`, `x`, `cell`]
    smt_float_round_cell) >>
  impl_tac
  >- (qpat_x_assum `~(e = m /\ _)` kall_tac >> asm_simp_tac bool_ss [] >>
      simp [Abbr `cell`, Abbr `m`]) >>
  disch_then SUBST1_TAC >> AP_TERM_TAC >>
  `(if smtfp_real_round_up mode sign q (x - &q * cell) cell
    then q + 1 else q) = rounded` by
    (asm_simp_tac bool_ss [Abbr `rounded`, smtfp_circuit_round_def] >>
     rw []) >>
  pop_assum SUBST1_TAC >>
  `m <> 0 /\ rounded <= 2 ** (dimindex (:'t) + 1) /\
   (rounded = 2 ** (dimindex (:'t) + 1) ==> e < m)` by
    (rpt conj_tac >> decide_tac) >>
  asm_simp_tac bool_ss [smtfp_circuit_pack_endpoint,
    smtfp_circuit_endpoint_def]
QED

Theorem smtfp_scaled_encode_correct:
  2 <= dimindex (:'w) /\ 0 < x /\
  smtfp_round_to_odd (dimindex (:'t)) n
    (x * 2 pow (off + INT_MAX (:'w) + dimindex (:'t)) / 2 pow scale) ==>
  (smt_float_round mode (sign = 1w) (if sign = 0w then x else -x) :
     ('t,'w) float) =
  smtfp_rep
    (smtfp_scaled_encode mode (format : ('t,'w) smtfp) sign off scale n)
Proof
  rewrite_tac [smtfp_round_to_odd_def] >> strip_tac >>
  MATCH_MP_TAC smtfp_scaled_encode_correct_near >> asm_rewrite_tac []
QED

(* Numbers that round alike in every mode: [x] and [&n] units of
   [2 pow a / 2 pow b]. *)

Theorem smtfp_real_shift_units[local]:
  (x : real) * 2 pow (b + k) / 2 pow (a + k) = x * 2 pow b / 2 pow a
Proof
  `(2 : real) pow k <> 0` by simp [] >>
  asm_simp_tac bool_ss [realTheory.REAL_POW_ADD, realTheory.REAL_MUL_ASSOC,
    realTheory.REAL_DIV_RMUL_CANCEL]
QED

Theorem smtfp_real_units_cancel[local]:
  (y : real) * 2 pow a / 2 pow b * 2 pow b / 2 pow a = y
Proof
  `(2 : real) pow a <> 0 /\ (2 : real) pow b <> 0` by simp [] >>
  asm_simp_tac bool_ss [realTheory.REAL_DIV_RMUL] >>
  asm_simp_tac bool_ss [realTheory.real_div, GSYM realTheory.REAL_MUL_ASSOC,
    realTheory.REAL_MUL_RINV, realTheory.REAL_MUL_RID]
QED

Theorem smtfp_round_alike_near[local]:
  2 <= dimindex (:'w) /\ 0 <= x /\
  (x * 2 pow b / 2 pow a = &n \/
   ODD n /\ &n - 1 < x * 2 pow b / 2 pow a /\
   x * 2 pow b / 2 pow a < &n + 1 /\
   (2 ** (dimindex (:'t) + 2) <= n \/
    a + INT_MAX (:'w) + dimindex (:'t) < b)) ==>
  (smt_float_round mode (sign = (1w : word1)) (if sign = 0w then x else -x) :
     ('t,'w) float) =
  smt_float_round mode (sign = 1w)
    (if sign = 0w then &n * 2 pow a / 2 pow b
     else -(&n * 2 pow a / 2 pow b))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `v : real = &n * 2 pow a / 2 pow b` >>
  Cases_on `x = 0`
  >- (`n = 0` by
        (qpat_x_assum `_ \/ _` strip_assume_tac
         >- gvs [] >>
         `(&n : real) < 1` by
           (qpat_x_assum `&n - 1 < _` mp_tac >>
            asm_rewrite_tac [realTheory.real_div, realTheory.REAL_MUL_LZERO] >>
            realLib.REAL_ARITH_TAC) >>
         fs []) >>
      `v = 0` by simp [Abbr `v`] >>
      asm_rewrite_tac []) >>
  `0 < x` by simp [realTheory.REAL_LT_LE] >>
  `0 < n` by
    (Cases_on `n = 0` >- (qpat_x_assum `_ \/ _` mp_tac >> gvs []) >>
     simp []) >>
  `0 < v` by simp [Abbr `v`, realTheory.REAL_LT_DIV, realTheory.REAL_LT_MUL] >>
  qabbrev_tac `scale = a + INT_MAX (:'w) + dimindex (:'t)` >>
  `!y : real.
     y * 2 pow (b + INT_MAX (:'w) + dimindex (:'t)) / 2 pow scale =
     y * 2 pow b / 2 pow a` by
    (gen_tac >> qunabbrev_tac `scale` >>
     rewrite_tac [GSYM ADD_ASSOC, smtfp_real_shift_units]) >>
  `v * 2 pow b / 2 pow a = &n` by
    simp_tac bool_ss [Abbr `v`, smtfp_real_units_cancel] >>
  `(smt_float_round mode (sign = 1w) (if sign = 0w then x else -x) :
      ('t,'w) float) =
   smtfp_rep
     (smtfp_scaled_encode mode (ARB : ('t,'w) smtfp) sign b scale n)` by
    (MATCH_MP_TAC smtfp_scaled_encode_correct_near >> asm_rewrite_tac []) >>
  `(smt_float_round mode (sign = 1w) (if sign = 0w then v else -v) :
      ('t,'w) float) =
   smtfp_rep
     (smtfp_scaled_encode mode (ARB : ('t,'w) smtfp) sign b scale n)` by
    (MATCH_MP_TAC smtfp_scaled_encode_correct_near >> asm_rewrite_tac []) >>
  asm_rewrite_tac []
QED

(* [n] is [x] rounded to odd in these units. *)
Theorem smtfp_round_alike:
  2 <= dimindex (:'w) /\ 0 <= x /\
  smtfp_round_to_odd (dimindex (:'t)) n (x * 2 pow b / 2 pow a) ==>
  (smt_float_round mode (sign = (1w : word1)) (if sign = 0w then x else -x) :
     ('t,'w) float) =
  smt_float_round mode (sign = 1w)
    (if sign = 0w then &n * 2 pow a / 2 pow b
     else -(&n * 2 pow a / 2 pow b))
Proof
  rewrite_tac [smtfp_round_to_odd_def] >> strip_tac >>
  MATCH_MP_TAC smtfp_round_alike_near >> asm_rewrite_tac []
QED

(* [n] is [x] rounded to odd in units that are [2 ** k] times larger. *)
Theorem smtfp_round_alike_scaled:
  2 <= dimindex (:'w) /\ 0 <= x /\
  smtfp_round_to_odd (dimindex (:'t)) n (x * 2 pow b / 2 pow (a + k)) ==>
  (smt_float_round mode (sign = (1w : word1)) (if sign = 0w then x else -x) :
     ('t,'w) float) =
  smt_float_round mode (sign = 1w)
    (if sign = 0w then &(n * 2 ** k) * 2 pow a / 2 pow b
     else -(&(n * 2 ** k) * 2 pow a / 2 pow b))
Proof
  strip_tac >>
  `(&(n * 2 ** k) : real) * 2 pow a = &n * 2 pow (a + k)` by
    (rewrite_tac [GSYM realTheory.REAL_OF_NUM_MUL,
       GSYM realTheory.REAL_OF_NUM_POW, realTheory.REAL_POW_ADD] >>
     CONV_TAC (AC_CONV (realTheory.REAL_MUL_ASSOC,
       realTheory.REAL_MUL_COMM))) >>
  pop_assum (fn th => rewrite_tac [th]) >>
  MATCH_MP_TAC smtfp_round_alike >> asm_rewrite_tac []
QED

(* The units are at most a quarter of the least subnormal number, so [n] may be
   small. *)
Theorem smtfp_round_alike_fine:
  2 <= dimindex (:'w) /\ 0 <= x /\
  a + INT_MAX (:'w) + dimindex (:'t) + 1 <= b /\
  (x * 2 pow b / 2 pow a = &n \/
   ODD n /\ &n - 1 < x * 2 pow b / 2 pow a /\
   x * 2 pow b / 2 pow a < &n + 1) ==>
  (smt_float_round mode (sign = (1w : word1)) (if sign = 0w then x else -x) :
     ('t,'w) float) =
  smt_float_round mode (sign = 1w)
    (if sign = 0w then &n * 2 pow a / 2 pow b
     else -(&n * 2 pow a / 2 pow b))
Proof
  strip_tac >> MATCH_MP_TAC smtfp_round_alike_near >>
  `a + INT_MAX (:'w) + dimindex (:'t) < b` by decide_tac >>
  asm_rewrite_tac []
QED

(* A number of at least [2 pow (INT_MAX (:'w) + 1)] overflows. *)
Theorem smtfp_round_overflow:
  2 <= dimindex (:'w) /\ 2 pow (INT_MAX (:'w) + 1) <= x ==>
  (smt_float_round mode (sign = 1w) (if sign = 0w then x else -x) :
     ('t,'w) float) =
  smtfp_rep (smtfp_circuit_overflow mode (format : ('t,'w) smtfp) sign)
Proof
  strip_tac >>
  qabbrev_tac `e = dimword (:'w) - 2` >>
  qabbrev_tac `q = 2 ** (dimindex (:'t) + 1) - 1` >>
  qabbrev_tac `cell : real = 2 pow (e - 1) * ulp (:'t # 'w)` >>
  `4 <= dimword (:'w)` by
    (MATCH_MP_TAC smtfp_four_le_dimword >> first_assum ACCEPT_TAC) >>
  `e = 2 * INT_MAX (:'w) /\ 1 <= INT_MAX (:'w)` by
    (`dimword (:'w) = 2 * words$INT_MIN (:'w) /\
      words$INT_MAX (:'w) = words$INT_MIN (:'w) - 1` by
       rewrite_tac [wordsTheory.dimword_IS_TWICE_INT_MIN,
         wordsTheory.INT_MAX_def] >>
     simp [Abbr `e`]) >>
  `q + 1 = 2 ** (dimindex (:'t) + 1)` by
    (`0 < 2 ** (dimindex (:'t) + 1)` by simp [] >>
     simp [Abbr `q`]) >>
  `&(q + 1) * cell = 2 pow (INT_MAX (:'w) + 1)` by
    (`(&(q + 1) : real) = 2 pow (dimindex (:'t) + 1)` by
       asm_rewrite_tac [realTheory.REAL_OF_NUM_POW] >>
     `cell = 2 pow e / 2 pow (INT_MAX (:'w) + dimindex (:'t))` by
       (`2 pow e = 2 pow (e - 1) * 2 pow 1` by
          (rewrite_tac [GSYM realTheory.POW_ADD] >> simp []) >>
        asm_simp_tac bool_ss [Abbr `cell`, ulp_def, ULP_def,
          realTheory.real_div, realTheory.REAL_MUL_ASSOC]) >>
     `2 pow (dimindex (:'t) + 1) * 2 pow e =
      2 pow (INT_MAX (:'w) + 1) *
      2 pow (INT_MAX (:'w) + dimindex (:'t))` by
       (rewrite_tac [GSYM realTheory.POW_ADD] >> AP_TERM_TAC >> simp []) >>
     `0 < (2 : real) pow (INT_MAX (:'w) + dimindex (:'t))` by simp [] >>
     qpat_x_assum `&(q + 1) = _` (fn th => rewrite_tac [th]) >>
     qpat_x_assum `cell = _ / _` (fn th => rewrite_tac [th]) >>
     rewrite_tac [realTheory.real_div, realTheory.REAL_MUL_ASSOC] >>
     rewrite_tac [GSYM realTheory.real_div] >>
     asm_simp_tac bool_ss [realTheory.REAL_EQ_LDIV_EQ] >>
     qpat_x_assum `e = _` (fn th => rewrite_tac [GSYM th]) >>
     first_assum ACCEPT_TAC) >>
  `&q * cell <= x` by
    (`0 < cell` by
       simp [Abbr `cell`, ulp_def, realTheory.REAL_LT_MUL] >>
     `&q * cell <= &(q + 1) * cell` by
       (irule realTheory.REAL_LE_RMUL_IMP >>
        simp [realTheory.REAL_LT_IMP_LE]) >>
     metis_tac [realTheory.REAL_LE_TRANS]) >>
  `~(x < &(q + 1) * cell)` by
    asm_simp_tac bool_ss [realTheory.REAL_NOT_LT] >>
  mp_tac (Q.SPECL [`mode`, `format`, `sign`, `e`, `q`, `x`, `cell`]
    smt_float_round_cell_overflow) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
    simp [Abbr `e`, Abbr `q`, Abbr `cell`]) >>
  disch_then SUBST1_TAC >> asm_rewrite_tac []
QED

val special_rws =
  [smtfp_mul_def, smtfp_mul_circuit_def, smtfp_circuit_infinity_def,
   smt_float_mul_def, to_binary_rounding_def, float_mul_def, float_value_def,
   LET_THM, smtfp_nan_def, smtfp_bits_def, GSYM float_is_zero_to_real,
   float_is_zero];

(* NaN and infinity operands *)
Theorem smtfp_mul_special[local]:
  (smtfp_rep x).Exponent = UINT_MAXw \/
  (smtfp_rep y).Exponent = UINT_MAXw ==>
  smtfp_mul mode x y = SND (smtfp_mul_circuit mode x (y : ('t,'w) smtfp))
Proof
  strip_tac >>
  Cases_on `(smtfp_rep x).Exponent = UINT_MAXw` >>
  Cases_on `(smtfp_rep y).Exponent = UINT_MAXw` >> fs [] >>
  Cases_on `(smtfp_rep x).Significand = 0w` >>
  Cases_on `(smtfp_rep y).Significand = 0w` >>
  (* unfold once before the split over the rounding modes *)
  asm_simp_tac (srw_ss()) special_rws >>
  Cases_on `mode` >>
  asm_simp_tac (srw_ss()) special_rws >>
  rw [canon_def, smtfp_nan_pattern_def, float_is_nan_def, float_value_def,
    some_nan_properties, float_canon_qnan_def, float_plus_infinity_def,
    float_minus_infinity_def, float_negate_def, float_component_equality] >>
  fs [] >> rewrite_tac [wordsLib.WORD_DECIDE ``-1w = 1w : word1``]
QED

Theorem smtfp_mul_circuit_correspondence:
  2 <= dimindex (:'w) ==>
  smtfp_mul mode x y = SND (smtfp_mul_circuit mode x (y : ('t,'w) smtfp))
Proof
  strip_tac >>
  Cases_on `(smtfp_rep x).Exponent = UINT_MAXw \/
            (smtfp_rep y).Exponent = UINT_MAXw`
  >- metis_tac [smtfp_mul_special] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
  `SND (smtfp_mul_circuit mode x y) =
   smtfp_mul_encode mode x (smtfp_mul_sign x y)
     (smtfp_mul_exponent_sum x y) (smtfp_mul_product x y)` by
    simp [smtfp_mul_circuit_def, smtfp_mul_trace_components, LET_THM] >>
  `((smtfp_rep x).Sign <> (smtfp_rep y).Sign) =
   ((smtfp_mul_sign x y : word1) = 1w)` by
    (simp [smtfp_mul_trace_components] >> rw [] >>
     wordsLib.WORD_DECIDE_TAC) >>
  asm_simp_tac bool_ss [smtfp_mul_def, smt_float_mul_finite_round,
    INST_TYPE [alpha |-> ``:unit``] smtfp_mul_exact_value] >>
  Cases_on `smtfp_mul_product x y = 0`
  >- (asm_rewrite_tac [smtfp_mul_encode_def, realTheory.REAL_NEG_0,
        COND_ID, realTheory.REAL_MUL_LZERO, smtfp_SmtFp_round_zero] >>
      rewrite_tac [smtfp_mul_trace_components] >>
      Cases_on `(smtfp_rep x).Sign = (smtfp_rep y).Sign` >>
      asm_simp_tac (srw_ss()) []) >>
  qabbrev_tac `p = smtfp_mul_product x y` >>
  qabbrev_tac `s = smtfp_mul_exponent_sum x y` >>
  qabbrev_tac `sign : word1 = smtfp_mul_sign x y` >>
  qabbrev_tac `bias = INT_MAX (:'w) + dimindex (:'t)` >>
  qabbrev_tac `v : real = &p * (2 pow s / 2 pow (2 * bias))` >>
  `0 < v` by
    simp [Abbr `v`, realTheory.REAL_LT_MUL, realTheory.REAL_LT_DIV] >>
  `(if sign = 0w then &p else -&p) * (2 pow s / 2 pow (2 * bias)) =
   (if sign = 0w then v else -v)` by
    (rw [Abbr `v`, realTheory.REAL_MUL_LNEG]) >>
  pop_assum SUBST1_TAC >>
  `v * 2 pow (bias + INT_MAX (:'w) + dimindex (:'t)) / 2 pow s = &p` by
    (`bias + INT_MAX (:'w) + dimindex (:'t) = 2 * bias` by
       simp [Abbr `bias`] >>
     pop_assum SUBST1_TAC >> qunabbrev_tac `v` >>
     `~((2 : real) pow s = 0) /\ ~((2 : real) pow (2 * bias) = 0)` by
       simp [] >>
     simp [realTheory.real_div, AC realTheory.REAL_MUL_COMM
       realTheory.REAL_MUL_ASSOC, realTheory.REAL_MUL_LINV,
       realTheory.REAL_MUL_RINV]) >>
  `smt_float_round mode (sign = 1w) (if sign = 0w then v else -v) =
   smtfp_rep
     (smtfp_scaled_encode mode x sign bias s p)` by
    (irule smtfp_scaled_encode_correct >>
     asm_simp_tac bool_ss [smtfp_round_to_odd_def]) >>
  asm_rewrite_tac [smtfp_mul_encode_scaled] >>
  qunabbrev_tac `bias` >> simp []
QED
