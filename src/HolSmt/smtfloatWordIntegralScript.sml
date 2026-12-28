(* Copyright (c) 2026 The HOL4 contributors. *)

Theory smtfloatWordIntegral
Ancestors
  smtfloatWordMul smtfloatIntegralRound
Libs
  wordsLib intLib realLib

Definition smtfp_word_integral_small_def:
  smtfp_word_integral_small mode (s : word1) (e : 'w word) (f : 't word) :
      word1 # 'w word # 't word =
    let bias = INT_MAX (:'w) in
    let (tie, above) =
      if bias = 1 then
        let half = (1w : 't word) << (dimindex (:'t) - 1) in
          (f = half, half <+ f)
      else
        (e = n2w (bias - 1) /\ f = 0w,
         e = n2w (bias - 1) /\ f <> 0w)
    in
      if smtfp_word_round_increment mode s F (tie \/ above) (~tie)
      then (s, n2w bias, 0w)
      else (s, 0w, 0w)
End

(* Split the significand at the unit position and increment the retained
   bits. The increment can cross a binade boundary, in which case the
   fraction is zero and the exponent advances by one. *)
Definition smtfp_word_integral_middle_def:
  smtfp_word_integral_middle mode (s : word1) (e : 'w word)
      (significand : 'm word) (u : 'c word) : word1 # 'w word # 't word =
    let d = n2w (dimindex (:'t)) - u in
    let q = smtfp_word_lsr_bv significand d in
    let mask = smtfp_word_lsl_bv 1w d - 1w in
    let r = significand && mask in
    let half = smtfp_word_lsl_bv 1w (d - 1w) in
    let n =
      if smtfp_word_round_increment mode s (word_lsb q)
           (half <=+ r) (r <> 0w /\ r <> half)
      then q + 1w else q in
    let carry = (n = smtfp_word_lsl_bv 1w (u + 1w)) in
      if carry then (s, e + 1w, 0w)
      else (s, e, w2w (smtfp_word_lsl_bv n d))
End

Definition smtfp_word_round_to_integral_fields_def:
  smtfp_word_round_to_integral_fields mode (s : word1) (e : 'w word)
      (f : 't word) (widths : ('m # 'c) itself) =
    let bias = n2w (INT_MAX (:'w)) in
      if e = UINT_MAXw \/ e = 0w /\ f = 0w then (s, e, f)
      else if e <+ bias then smtfp_word_integral_small mode s e f
      else
        let u = w2w (e - bias) : 'c word in
          if n2w (dimindex (:'t)) <=+ u then (s, e, f)
          else
            let significand =
              (w2w f : 'm word) + (1w << dimindex (:'t))
            in smtfp_word_integral_middle mode s e significand u
End

Definition smtfp_word_round_to_integral_def:
  smtfp_word_round_to_integral mode (s : word1) (e : 'w word)
      (f : 't word) (widths : ('m # 'c) itself) =
    let (s', e', f') =
      smtfp_word_round_to_integral_fields mode s e f widths in
      smtfp_bits s' e' f'
End

val _ = intLib.deprecate_int ();

open arithmeticTheory bitTheory wordsTheory realTheory intrealTheory;
open binary_ieeeTheory binary_ieeePropsTheory lift_ieeeTheory;
open smtfloatTheory smtfloatReplayWordTheory smtfloatWordRoundTheory;

(* Read the input value using a power of two as the divisor. *)
Theorem ratio_cancel[local] = RealField.REAL_FIELD
  ``(p:real) <> 0 /\ q <> 0 ==> p / (p*q) = 1/q``;

Theorem scale_cancel[local] = RealField.REAL_FIELD
  ``(p:real) <> 0 ==> (p*q)/p = q``;

Theorem ratio[local]:
  a <= b ==> ((2 pow a) / (2 pow b) : real) = 1 / &(2 ** (b-a))
Proof
  strip_tac >>
  drule LESS_EQUAL_ADD >> disch_then (CHOOSE_THEN SUBST_ALL_TAC) >>
  simp[REAL_POW_ADD, GSYM REAL_OF_NUM_POW, ratio_cancel]
QED

Theorem scale[local]:
  b <= a ==> ((2 pow a) / (2 pow b) : real) = &(2 ** (a-b))
Proof
  strip_tac >>
  drule LESS_EQUAL_ADD >> disch_then (CHOOSE_THEN SUBST_ALL_TAC) >>
  simp[REAL_POW_ADD, GSYM REAL_OF_NUM_POW, scale_cancel]
QED

Theorem rational_value[local]:
  smtfp_circuit_exp e <= INT_MAX (:'w) + dimindex (:'t) ==>
   let p = INT_MAX (:'w) + dimindex (:'t) - smtfp_circuit_exp e in
   let x = &(smtfp_circuit_sig e f) / &(2 ** p) in
   float_to_real (<| Sign := s; Exponent := e; Significand := f |> :
      ('t,'w) float) = if s = 0w then x else -x
Proof
  strip_tac >>
  once_rewrite_tac [float_to_real_bits_sign] >>
  asm_simp_tac std_ss [LET_THM, smtfp_circuit_positive_value, ratio,
                       real_div, REAL_MUL_LID]
QED

Theorem scaled_value[local]:
  INT_MAX (:'w) + dimindex (:'t) <= smtfp_circuit_exp e ==>
   let p = smtfp_circuit_exp e - (INT_MAX (:'w) + dimindex (:'t)) in
   let x = &(smtfp_circuit_sig e f * 2 ** p) in
   float_to_real (<| Sign := s; Exponent := e; Significand := f |> :
      ('t,'w) float) = if s = 0w then x else -x
Proof
  strip_tac >>
  once_rewrite_tac [float_to_real_bits_sign] >>
  asm_simp_tac std_ss [LET_THM, smtfp_circuit_positive_value, scale,
                       REAL_OF_NUM_MUL]
QED

Theorem read_unbiased[local]:
  INT_MAX (:'w) <= w2n e ==>
   (w2w (e - n2w (INT_MAX (:'w)) : 'w word) : 'c word) =
     n2w (w2n e - INT_MAX (:'w))
Proof
  strip_tac >>
  `e - n2w (INT_MAX (:'w)) = n2w (w2n e - INT_MAX (:'w))` by
    (mp_tac (Q.SPECL [`w2n (e : 'w word)`, `INT_MAX (:'w)`]
       (INST_TYPE [alpha |-> ``:'w``] n2w_sub)) >>
     asm_simp_tac std_ss [n2w_w2n]) >>
  `w2n e < dimword (:'w)` by simp[w2n_lt] >>
  `w2n e - INT_MAX (:'w) < dimword (:'w)` by decide_tac >>
  asm_simp_tac std_ss [w2w_def, w2n_n2w, LESS_MOD]
QED

Theorem input_significand[local]:
  ((w2w f : 'm word) + (1w << dimindex (:'t))) =
     n2w (2 ** dimindex (:'t) + w2n (f : 't word))
Proof
  simp[w2w_def, word_1_lsl, word_add_n2w, ADD_COMM]
QED

Theorem normalize_payload[local]:
  2 ** t <= p /\ p < 2 ** (t + 1) ==>
   2 ** t + p MOD (2 ** t) = p
Proof
  strip_tac >>
  `2 ** (t+1) = 2 ** t + 2 ** t` by
    (rewrite_tac[EXP_ADD,EVAL ``(2:num)**1``] >> decide_tac) >>
  `0 < 2 ** t` by simp[] >>
  `p MOD (2 ** t) = p - 2 ** t` by
    (irule MOD_UNIQUE >> qexists_tac `1` >>
     simp[] >> decide_tac) >>
  decide_tac
QED

Theorem normalize_bounds[local]:
  d + u = t /\ 2 ** u <= n /\ n < 2 ** (u+1) ==>
   2 ** t <= n * 2 ** d /\ n * 2 ** d < 2 ** (t+1)
Proof
  strip_tac >>
  `u + d = t /\ (u+1) + d = t+1` by decide_tac >>
  `2 ** u * 2 ** d = 2 ** t /\ 2 ** (u+1) * 2 ** d = 2 ** (t+1)` by
    asm_simp_tac std_ss [GSYM EXP_ADD] >>
  metis_tac [LE_MULT_RCANCEL, LT_MULT_RCANCEL, ZERO_LT_TWOEXP]
QED

(* Identify the unsigned quotient, residue and carry from the word fields. *)
Theorem increment_exact[local]:
  0 < h ==>
   (smtfp_word_round_increment mode s (ODD q)
      (h <= r) (r <> 0 /\ r <> h) <=>
    smtfp_circuit_round_up mode s q r (2 * h))
Proof
  strip_tac >>
  `2 * h < 2 * r <=> h < r` by decide_tac >>
  `2 * h = 2 * r <=> h = r` by decide_tac >>
  `2 * h <= 2 * r <=> h <= r` by decide_tac >>
  Cases_on `r = 0` >> Cases_on `r = h` >> Cases_on `h < r` >>
  Cases_on `mode` >>
  fs[smtfp_word_round_increment_def, smtfp_circuit_round_up_def] >>
  decide_tac
QED

Theorem right_split[local]:
  a < dimword (:'m) /\ d < dimword (:'c) ==>
   smtfp_word_lsr_bv (n2w a : 'm word) (n2w d : 'c word) =
   n2w (a DIV 2 ** d)
Proof
  strip_tac >>
  asm_simp_tac std_ss [smtfp_word_lsr_bv_exact, w2n_n2w,
                       LESS_MOD, GSYM n2w_DIV]
QED

Theorem left_one[local]:
  d < dimword (:'c) ==>
   smtfp_word_lsl_bv (1w : 'm word) (n2w d : 'c word) = n2w (2 ** d)
Proof
  simp[smtfp_word_lsl_bv_exact, w2n_n2w, LESS_MOD, word_1_lsl]
QED

Theorem round_bounds[local]:
  d + u = t /\ 2 ** t <= m /\ m < 2 ** (t+1) ==>
   2 ** u <= smtfp_circuit_round mode s (m DIV 2 ** d) (m MOD 2 ** d)
               (2 ** d) /\
   smtfp_circuit_round mode s (m DIV 2 ** d) (m MOD 2 ** d) (2 ** d)
               <= 2 ** (u+1)
Proof
  strip_tac >>
  `u + d = t /\ u + 1 + d = t + 1` by decide_tac >>
  `2 ** u * 2 ** d = 2 ** t` by asm_simp_tac std_ss [GSYM EXP_ADD] >>
  `2 ** (u+1) * 2 ** d = 2 ** (t+1)` by
    asm_simp_tac std_ss [GSYM EXP_ADD] >>
  `2 ** u <= m DIV 2 ** d /\ m DIV 2 ** d < 2 ** (u+1)` by
    asm_simp_tac std_ss [X_LE_DIV, DIV_LT_X, ZERO_LT_TWOEXP] >>
  rewrite_tac[smtfp_circuit_round_def] >> BasicProvers.EVERY_CASE_TAC >>
  decide_tac
QED

Theorem residue_mask[local]:
  0 < d /\ d <= dimindex (:'a) ==>
   w2n ((v : 'a word) && ((1w << d) - 1w)) = w2n v MOD 2 ** d
Proof
  strip_tac >>
  `1 + (d - 1) = d /\ SUC (d - 1) = d` by decide_tac >>
  `MIN (d-1) (dimindex (:'a)-1) = d-1` by
    (simp[MIN_DEF] >> decide_tac) >>
  `(2w : 'a word) = 1w << 1` by simp[word_1_lsl] >>
  `(((d - 1) -- 0) v) = v && ((1w << d) - 1w)` by
    asm_simp_tac std_ss [word_bits_mask, SHIFT_ZERO, LSL_ADD,
                        ZERO_LESS_EQ, SUB_0] >>
  pop_assum (rewrite_tac o single o GSYM) >>
  `2 ** d <= dimword (:'a)` by simp[dimword_def, EXP_BASE_LE_MONO] >>
  `dimword (:'a) = 2 ** d * 2 ** (dimindex (:'a) - d)` by
    (rewrite_tac[dimword_def, GSYM EXP_ADD] >>
     `d + (dimindex (:'a) - d) = dimindex (:'a)` by decide_tac >> simp[]) >>
  Cases_on `v` >>
  simp[word_bits_n2w, w2n_n2w, BITS_ZERO3, MOD_MOD_LESS_EQ] >>
  metis_tac[MOD_MULT_MOD, ZERO_LT_TWOEXP]
QED

Theorem middle_fields[local]:
  dimindex (:'m) = dimindex (:'t) + 1 /\
   dimindex (:'t) < dimword (:'c) /\
   u < dimindex (:'t) /\
   2 ** dimindex (:'t) <= m /\ m < dimword (:'m) ==>
   let d = dimindex (:'t) - u in
   let D = 2 ** d in
   let n = smtfp_circuit_round mode s (m DIV D) (m MOD D) D in
   smtfp_word_integral_middle mode s (e : 'w word)
       (n2w m : 'm word) (n2w u : 'c word) =
     (if n = 2 ** (u+1) then (s, e + 1w, 0w)
      else (s, e, n2w (n * D)) : word1 # 'w word # 't word)
Proof
  simp_tac pure_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `d = t - u` >>
  qabbrev_tac `D = (2:num) ** d` >>
  qabbrev_tac `q = m DIV D` >>
  qabbrev_tac `r = m MOD D` >>
  qabbrev_tac `n = smtfp_circuit_round mode s q r D` >>
  qabbrev_tac `h = (2:num) ** (d - 1)` >>
  `0 < d /\ d <= t /\ u+1 <= t /\ d + u = t` by
    (simp[Abbr `d`] >> decide_tac) >>
  `d < dimword (:'c) /\ d-1 < dimword (:'c) /\
    u+1 < dimword (:'c)` by decide_tac >>
  `d <= dimindex (:'m) /\ t < dimindex (:'m)` by decide_tac >>
  `(n2w t - n2w u :'c word) = n2w d` by
    (`u <= t` by decide_tac >>
     asm_simp_tac std_ss [Abbr `d`, n2w_sub]) >>
  `(n2w d - 1w :'c word) = n2w (d - 1)` by
    (`1 <= d` by decide_tac >> asm_simp_tac std_ss [n2w_sub]) >>
  `smtfp_word_lsr_bv (n2w m:'m word) (n2w d:'c word) = n2w q` by
    (simp[Abbr `q`, Abbr `D`] >> irule right_split >> simp[]) >>
  `smtfp_word_lsl_bv (1w:'m word) (n2w d:'c word) = n2w D` by
    (simp[Abbr `D`] >> irule left_one >> simp[]) >>
  `smtfp_word_lsl_bv (1w:'m word) (n2w (d-1):'c word) = n2w h` by
    (simp[Abbr `h`] >> irule left_one >> simp[]) >>
  `smtfp_word_lsl_bv (1w:'m word) (n2w (u+1):'c word) =
    n2w (2 ** (u+1))` by (irule left_one >> simp[]) >>
  `0 < h /\ D = 2 * h` by
    (simp[Abbr `h`, Abbr `D`] >>
     Cases_on `d` >> fs[EXP]) >>
  `0 < D /\ r < D` by simp[Abbr `D`, Abbr `r`, MOD_LESS] >>
  `D < dimword (:'m) /\ h < dimword (:'m) /\ r < dimword (:'m)` by
    (`D < dimword (:'m)` by
       (qunabbrev_tac `D` >> rewrite_tac [dimword_def] >>
        irule TWOEXP_MONO >> decide_tac) >>
     decide_tac) >>
  `(n2w D : 'm word) = 1w << d` by
    simp_tac std_ss [Abbr `D`, word_1_lsl] >>
  `w2n ((n2w m : 'm word) && ((1w << d) - 1w)) = r` by
    (mp_tac (Q.INST [`v` |-> `(n2w m : 'm word)`, `d` |-> `d:num`]
        (INST_TYPE [alpha |-> ``:'m``] residue_mask)) >>
     asm_simp_tac std_ss [w2n_n2w, LESS_MOD, Abbr `r`, Abbr `D`]) >>
  `((n2w m : 'm word) && ((1w << d) - 1w)) = n2w r` by
    metis_tac[n2w_w2n] >>
  `(smtfp_word_round_increment mode s (word_lsb (n2w q:'m word))
      ((n2w h:'m word) <=+ n2w r)
      ((n2w r:'m word) <> 0w /\ (n2w r:'m word) <> n2w h) <=>
    smtfp_circuit_round_up mode s q r D)` by
    (simp[word_lsb_n2w, word_ls_n2w, n2w_11, LESS_MOD] >>
     irule increment_exact >> simp[]) >>
  `(if smtfp_circuit_round_up mode s q r D then n2w q + 1w
     else n2w q : 'm word) = n2w n` by
    (simp[Abbr `n`, smtfp_circuit_round_def] >> BasicProvers.EVERY_CASE_TAC >>
     simp[word_add_n2w]) >>
  `m < 2 ** (t+1)` by fs[dimword_def] >>
  `2 ** u <= n /\ n <= 2 ** (u+1)` by
    (mp_tac (Q.INST [`t` |-> `t:num`] round_bounds) >>
     asm_simp_tac std_ss [Abbr `n`, Abbr `q`, Abbr `r`, Abbr `D`]) >>
  `2 ** (u+1) < dimword (:'m)` by
    (rewrite_tac [dimword_def] >> irule TWOEXP_MONO >> decide_tac) >>
  `n < dimword (:'m)` by decide_tac >>
  `((n2w n:'m word) = n2w (2 ** (u+1)) <=> n = 2 ** (u+1))` by
    simp[n2w_11, LESS_MOD] >>
  `((n2w u : 'c word) + 1w) = n2w (u+1)` by
    simp_tac std_ss [word_add_n2w] >>
  `dimindex (:'t) = t` by simp[Abbr `t`] >>
  `((n2w m : 'm word) && (n2w D - 1w)) = n2w r` by
    metis_tac[] >>
  simp_tac pure_ss [smtfp_word_integral_middle_def, LET_THM] >>
  MAP_EVERY (fn p => qpat_x_assum p (rewrite_tac o single))
    [`dimindex (:'t) = t`,
     `(n2w t - n2w u : 'c word) = n2w d`,
     `(n2w d - 1w : 'c word) = n2w (d-1)`,
     `smtfp_word_lsr_bv (n2w m : 'm word) (n2w d : 'c word) = n2w q`,
     `smtfp_word_lsl_bv (1w : 'm word) (n2w d : 'c word) = n2w D`,
     `smtfp_word_lsl_bv (1w : 'm word) (n2w (d-1) : 'c word) = n2w h`,
     `((n2w m : 'm word) && (n2w D - 1w)) = n2w r`,
     `smtfp_word_round_increment mode s
        (word_lsb (n2w q : 'm word)) _ _ <=> _`,
     `(if smtfp_circuit_round_up mode s q r D then n2w q + 1w
       else n2w q : 'm word) = n2w n`,
     `((n2w u : 'c word) + 1w) = n2w (u+1)`,
     `smtfp_word_lsl_bv (1w : 'm word) (n2w (u+1) : 'c word) =
       n2w (2 ** (u+1))`,
     `(n2w n:'m word) = n2w (2 ** (u+1)) <=> n = 2 ** (u+1)`] >>
  Cases_on `n = 2 ** (u+1)`
  >- qpat_assum `n = 2 ** (u+1)` (simp_tac std_ss o single) >>
  qpat_assum `n <> 2 ** (u+1)` (simp_tac std_ss o single) >>
  `n < 2 ** (u+1)` by decide_tac >>
  `2 ** t <= n * 2 ** d /\ n * 2 ** d < 2 ** (t+1)` by
    (irule normalize_bounds >> qexists_tac `u` >> simp[]) >>
  `n * 2 ** d < dimword (:'m)` by
    (qpat_assum `dimindex (:'m) = t + 1` (fn th =>
       PURE_REWRITE_TAC [dimword_def, th]) >>
     first_assum ACCEPT_TAC) >>
  `~(dimindex (:'m) - 1 < d) /\ ~(t < d)` by decide_tac >>
  asm_simp_tac std_ss [smtfp_word_lsl_bv_exact, w2n_n2w, LESS_MOD,
       word_lsl_n2w, w2w_n2w, Abbr `D`]
QED

Theorem normal_zero_value[local]:
  e <> 0w /\ INT_MAX (:'w) <= w2n e ==>
   let p = w2n e - INT_MAX (:'w) in
   float_to_real (<| Sign := s; Exponent := e; Significand := 0w |> :
       ('t,'w) float) =
     (if s = 0w then &(2 ** p) else -&(2 ** p))
Proof
  strip_tac >>
  `(&(2 ** w2n (e : 'w word)) / &(2 ** INT_MAX (:'w)):real) =
    &(2 ** (w2n e - INT_MAX (:'w)))` by
    (mp_tac (Q.INST [`a` |-> `w2n (e : 'w word)`,
                     `b` |-> `INT_MAX (:'w)`] scale) >>
     asm_simp_tac std_ss [REAL_OF_NUM_POW]) >>
  once_rewrite_tac [float_to_real_bits_sign] >>
  asm_simp_tac std_ss [float_to_real, LET_THM, w2n_n2w, ZERO_MOD,
      REAL_DIV_LZERO, REAL_ADD_RID, REAL_MUL_RID,
      wordsLib.WORD_DECIDE ``(0w:word1) <> 1w``]
QED

Theorem normalized_value[local]:
  e <> 0w /\ w2n e = INT_MAX (:'w) + u /\
   u < dimindex (:'t) /\
   2 ** u <= n /\ n < 2 ** (u+1) ==>
   let d = dimindex (:'t) - u in
   let f = n2w (n * 2 ** d) : 't word in
   float_to_real (<| Sign := s; Exponent := e; Significand := f |> :
       ('t,'w) float) = if s = 0w then &n else -&n
Proof
  simp_tac pure_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `d = t - u` >>
  qabbrev_tac `p = n * 2 ** d` >>
  `d + u = t` by simp[Abbr `d`] >>
  `2 ** t <= p /\ p < 2 ** (t+1)` by
    (qunabbrev_tac `p` >> irule normalize_bounds >> qexists_tac `u` >>
     simp[]) >>
  `2 ** t + p MOD (2 ** t) = p` by (irule normalize_payload >> simp[]) >>
  `smtfp_circuit_sig e (n2w p : 't word) = p` by
    asm_simp_tac std_ss [smtfp_circuit_sig_def, w2n_n2w, dimword_def] >>
  `smtfp_circuit_exp e <= INT_MAX (:'w) + t /\
    INT_MAX (:'w) + t - smtfp_circuit_exp e = d` by
    (asm_simp_tac std_ss [smtfp_circuit_exp_def, Abbr `d`] >> decide_tac) >>
  `0 < (&(2 ** d) : real)` by
    simp_tac std_ss [REAL_LT, ZERO_LT_TWOEXP] >>
  `(&p / &(2 ** d) : real) = &n` by
    asm_simp_tac std_ss [REAL_EQ_LDIV_EQ, Abbr `p`, REAL_OF_NUM_MUL] >>
  `dimindex (:'t) = t` by simp_tac std_ss [Abbr `t`] >>
  `smtfp_circuit_exp e <= INT_MAX (:'w) + dimindex (:'t)` by
    asm_rewrite_tac[] >>
  mp_tac (Q.INST [`s` |-> `s:word1`, `e` |-> `e:'w word`,
                  `f` |-> `n2w p:'t word`] rational_value) >>
  asm_simp_tac std_ss [LET_THM]
QED

(* Compare magnitudes below one with the exact half-way value. *)
Theorem small_magnitude[local]:
  0 < b /\ 0 < t /\ e < b /\ f < 2 ** t /\ ~(e = 0 /\ f = 0) ==>
   let p = b + t - (if e = 0 then 1 else e) in
   let D = 2 ** p in
   let m = if e = 0 then f else 2 ** t + f in
   let h = 2 ** (t-1) in
   0 < m /\ m < D /\
   (2 * m = D <=> if b = 1 then f = h else e = b-1 /\ f = 0) /\
   (D < 2 * m <=> if b = 1 then h < f else e = b-1 /\ f <> 0)
Proof
  simp_tac pure_ss [LET_THM] >> strip_tac >>
  `(2:num) ** (t + 1) = 2 * 2 ** t` by
    (rewrite_tac[EXP_ADD, EVAL ``(2:num) ** 1``] >> irule MULT_COMM) >>
  `(2:num) ** (t + 2) = 4 * 2 ** t` by
    (rewrite_tac[EXP_ADD, EVAL ``(2:num) ** 2``] >> irule MULT_COMM) >>
  Cases_on `e = 0` >> fs[]
  >- (Cases_on `b = 1` >> fs[]
      >- (`2 ** t = 2 * 2 ** (t-1)` by
            (Cases_on `t` >> fs[EXP]) >>
          decide_tac) >>
  `t+1 <= b+t-1` by decide_tac >>
      `2 ** (t+1) <= 2 ** (b+t-1)` by simp[EXP_BASE_LE_MONO] >>
      decide_tac) >>
  `e <> b /\ 1 < b` by decide_tac >>
  Cases_on `e = b-1`
  >- (`b + t - e = t+1` by decide_tac >>
      asm_rewrite_tac[] >> decide_tac) >>
  `t+2 <= b+t-e` by decide_tac >>
  fs[] >>
  `2 ** (t+2) <= 2 ** (b+t-e)` by
    (irule bitTheory.TWOEXP_MONO2 >> decide_tac) >>
  decide_tac
QED

Theorem small_increment[local]:
  0 < m ==>
   (smtfp_word_round_increment mode s F (2*m = D \/ D < 2*m) (2*m <> D) <=>
    smtfp_circuit_round_up mode s 0 m D)
Proof
  strip_tac >>
  Cases_on `mode` >>
  simp[smtfp_word_round_increment_def, smtfp_circuit_round_up_def] >>
  decide_tac
QED

Theorem small_fields[local]:
  2 <= dimindex (:'w) /\ w2n e < INT_MAX (:'w) /\ ~(e = 0w /\ f = 0w) ==>
   let p = INT_MAX (:'w) + dimindex (:'t) - smtfp_circuit_exp e in
   let D = 2 ** p in
   let m = smtfp_circuit_sig e f in
   0 < m /\ m < D /\
   smtfp_word_integral_small mode s (e : 'w word) (f : 't word) =
     (s, if smtfp_circuit_round_up mode s 0 m D
         then n2w (INT_MAX (:'w)) else 0w, 0w)
Proof
  simp_tac pure_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `t = dimindex (:'t)` >>
  qabbrev_tac `a = w2n (e : 'w word)` >>
  qabbrev_tac `j = w2n (f : 't word)` >>
  qabbrev_tac `m = smtfp_circuit_sig e f` >>
  qabbrev_tac `D = (2:num) **
    (INT_MAX (:'w) + t - smtfp_circuit_exp (e : 'w word))` >>
  qabbrev_tac `h = (2:num) ** (t-1)` >>
  `1 < dimindex (:'w)` by decide_tac >>
  `0 < INT_MAX (:'w)` by metis_tac[ZERO_LT_INT_MAX] >>
  `0 < t` by simp[Abbr `t`] >>
  `INT_MAX (:'w) - 1 < dimword (:'w)` by
    (mp_tac (INST_TYPE [alpha |-> ``:'w``] BOUND_ORDER) >> decide_tac) >>
  `j < 2 ** t` by simp[Abbr `j`, Abbr `t`, GSYM dimword_def, w2n_lt] >>
  `~(a = 0 /\ j = 0)` by fs[Abbr `a`, Abbr `j`, w2n_eq_0] >>
  `(2*m = D <=> if words$INT_MAX (:'w) = 1 then j = h
     else a = INT_MAX (:'w) - 1 /\ j = 0) /\
   (D < 2*m <=> if words$INT_MAX (:'w) = 1 then h < j
     else a = INT_MAX (:'w) - 1 /\ j <> 0) /\
   0 < m /\ m < D` by
    (`smtfp_circuit_exp e = if a = 0 then 1 else a` by
       simp[Abbr `a`, smtfp_circuit_exp_def] >>
     `m = if a = 0 then j else 2 ** t + j` by
       simp[Abbr `m`, Abbr `a`, Abbr `j`, Abbr `t`,
            smtfp_circuit_sig_def] >>
     `D = 2 ** (INT_MAX (:'w) + t - (if a = 0 then 1 else a))` by
       (qpat_assum `Abbrev (D = _)` (fn th =>
          SUBST1_TAC (REWRITE_RULE [markerTheory.Abbrev_def] th)) >>
        qpat_assum `smtfp_circuit_exp e = _` SUBST1_TAC >> REFL_TAC) >>
     mp_tac (Q.INST [`e` |-> `a:num`, `f` |-> `j:num`,
                     `b` |-> `INT_MAX (:'w)`] small_magnitude) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp_tac pure_ss [LET_THM] >>
     qpat_assum `m = if a = 0 then _ else _`
       (SUBST1_TAC o GSYM) >>
     qpat_assum `D = 2 ** _` (SUBST1_TAC o GSYM) >>
     qpat_assum `Abbrev (h = _)` (fn th =>
       PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     disch_then (fn th =>
       case CONJUNCTS th of
         [positive, below, tie, above] =>
           ACCEPT_TAC (LIST_CONJ [tie, above, positive, below])
       | _ => NO_TAC)) >>
  `h < dimword (:'t)` by
    (mp_tac (INST_TYPE [alpha |-> ``:'t``] INT_MIN_LT_DIMWORD) >>
     simp_tac std_ss [Abbr `h`, Abbr `t`, INT_MIN_def]) >>
  `w2n ((1w : 't word) << (t-1)) = h` by
    (rewrite_tac [word_1_lsl, w2n_n2w] >>
     qpat_assum `Abbrev (h = _)` (fn th =>
       rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     asm_simp_tac std_ss [LESS_MOD]) >>
  `(f = (1w << (t-1)) <=> j = h)` by
    (once_rewrite_tac [GSYM w2n_11] >>
     asm_simp_tac std_ss [Abbr `j`]) >>
  `((1w << (t-1)) <+ f <=> h < j)` by
    asm_simp_tac std_ss [WORD_LO, Abbr `j`] >>
  `(e = n2w (INT_MAX (:'w) - 1) <=> a = INT_MAX (:'w) - 1) /\
    (f = 0w <=> j = 0)` by
    (conj_tac
     >- (once_rewrite_tac [GSYM w2n_11] >>
         asm_simp_tac std_ss [w2n_n2w, LESS_MOD, Abbr `a`]) >>
     simp[Abbr `j`, w2n_eq_0]) >>
  `(if words$INT_MAX (:'w) = 1 then
      (f = (1w : 't word) << (dimindex (:'t)-1),
       (1w : 't word) << (dimindex (:'t)-1) <+ f)
    else
      (e = n2w (INT_MAX (:'w) - 1) /\ f = 0w,
       e = n2w (INT_MAX (:'w) - 1) /\ f <> 0w)) =
    (2*m = D,D < 2*m)` by
    (qpat_assum `Abbrev (t = dimindex (:'t))` (fn th =>
       rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     Cases_on `words$INT_MAX (:'w) = 1` >> asm_simp_tac std_ss []) >>
  `smtfp_word_round_increment mode s F (2*m = D \/ D < 2*m) (2*m <> D) =
    smtfp_circuit_round_up mode s 0 m D` by
    (irule small_increment >> simp[]) >>
  simp_tac pure_ss [smtfp_word_integral_small_def, LET_THM,
                    pairTheory.pair_CASE_def, pairTheory.ELIM_UNCURRY] >>
  TRY BETA_TAC >>
  qpat_assum `(if words$INT_MAX (:'w) = 1 then _ else _) = (2*m = D,D < 2*m)`
      (PURE_REWRITE_TAC o single) >>
  simp_tac pure_ss [pairTheory.FST, pairTheory.SND] >>
  qpat_assum `smtfp_word_round_increment _ _ F _ _ = _`
      (rewrite_tac o single) >>
  Cases_on `smtfp_circuit_round_up mode s 0 m D` >> simp[]
QED

Theorem bias_range[local]:
  2 <= dimindex (:'w) ==> 0 < INT_MAX (:'w) /\
   INT_MAX (:'w) < dimword (:'w) /\
   (n2w (INT_MAX (:'w)) : 'w word) <> 0w /\
   (n2w (INT_MAX (:'w)) : 'w word) <> UINT_MAXw
Proof
  strip_tac >>
  `1 < dimindex (:'w)` by decide_tac >>
  `0 < INT_MAX (:'w)` by metis_tac[ZERO_LT_INT_MAX] >>
  `INT_MAX (:'w) < UINT_MAX (:'w) /\ UINT_MAX (:'w) < dimword (:'w)` by
    (mp_tac (INST_TYPE [alpha |-> ``:'w``] BOUND_ORDER) >> decide_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `INT_MAX (:'w) < dimword (:'w)` by decide_tac >>
  CONJ_TAC >- first_assum ACCEPT_TAC >>
  once_rewrite_tac [GSYM w2n_11] >>
  asm_simp_tac std_ss [w2n_n2w, GSYM WORD_NEG_1, w2n_minus1,
                      GSYM UINT_MAX_def, ZERO_MOD, LESS_MOD] >>
  decide_tac
QED

Theorem no_wrap_succ[local]:
  e <> (UINT_MAXw : 'w word) ==>
   w2n (e + 1w) = w2n e + 1 /\ e + 1w <> 0w /\
   (e + 1w = UINT_MAXw <=> e = UINT_MAXw - 1w)
Proof
  strip_tac >>
  `w2n (e + 1w) = w2n e + 1` by
    (mp_tac (Q.SPEC `e:'w word` (INST_TYPE [alpha |-> ``:'w``] w2n_plus1)) >>
     asm_simp_tac std_ss []) >>
  `w2n (e + 1w) <> 0` by decide_tac >>
  asm_simp_tac std_ss [WORD_ADD_EQ_SUB, WORD_NEG_1, WORD_SUB_LZERO,
                       GSYM w2n_eq_0]
QED

Theorem below_bias_word[local]:
  (e : 'w word) <+ n2w (INT_MAX (:'w)) <=> w2n e < INT_MAX (:'w)
Proof
  `INT_MAX (:'w) < dimword (:'w)` suffices_by
    (strip_tac >> asm_simp_tac std_ss [WORD_LO, w2n_n2w, LESS_MOD]) >>
  mp_tac (INST_TYPE [alpha |-> ``:'w``] BOUND_ORDER) >> decide_tac
QED

Theorem unbiased_large_word[local]:
  dimindex (:'w) <= dimindex (:'c) /\
   dimindex (:'t) < dimword (:'c) /\ INT_MAX (:'w) <= w2n (e : 'w word) ==>
   let u = w2n e - INT_MAX (:'w) in
   n2w (dimindex (:'t)) <=+ (n2w u : 'c word) <=> dimindex (:'t) <= u
Proof
  simp_tac std_ss [LET_THM] >> strip_tac >>
  `dimword (:'w) <= dimword (:'c)` by
    asm_simp_tac std_ss [dimword_def, TWOEXP_MONO2] >>
  `w2n e < dimword (:'w)` by simp_tac std_ss [w2n_lt] >>
  `w2n e - INT_MAX (:'w) < dimword (:'c)` by decide_tac >>
  asm_simp_tac std_ss [word_ls_n2w, LESS_MOD]
QED

Theorem finite_bits[local]:
  e <> UINT_MAXw ==>
   float_value (<|Sign := s; Exponent := e; Significand := f|> :
      ('t,'w) float) =
     Float (float_to_real <|Sign := s; Exponent := e; Significand := f|>) /\
   float_is_finite (<|Sign := s; Exponent := e; Significand := f|> :
      ('t,'w) float) /\
   canon <|Sign := s; Exponent := e; Significand := f|> =
     <|Sign := s; Exponent := e; Significand := f|>
Proof
  simp_tac pure_ss [GSYM WORD_NEG_1] >> strip_tac >>
  asm_simp_tac (srw_ss()) [GSYM WORD_NEG_1, float_value_def,
    float_is_finite_def, canon_def, smtfp_nan_pattern_def, float_bits_is_nan]
QED

Theorem round_nonfinite_bits[local]:
  smtfp_round_to_integral mode
    (smtfp_bits s (UINT_MAXw : 'w word) (f : 't word)) =
  smtfp_bits s UINT_MAXw f
Proof
  `float_value (smtfp_rep (smtfp_bits s (UINT_MAXw : 'w word) (f : 't word))) =
    if f = 0w then Infinity else NaN` by
    (simp_tac pure_ss [smtfp_rep_bits] >>
     Cases_on `f = 0w` >>
     asm_simp_tac (srw_ss()) [canon_def, float_bits_is_nan,
                             smtfp_nan_pattern_def,
                             float_canon_qnan_value] >>
     simp[float_value_def]) >>
  simp_tac pure_ss [smtfp_round_to_integral_def,
                    smt_float_round_to_integral_def] >>
  qpat_assum `float_value _ = _` (rewrite_tac o single) >>
  Cases_on `f = 0w` >>
  asm_simp_tac (srw_ss()) [smtfp_rep_bits, canon_idem, smtfp_bits_def]
QED

(* The virtual infinity values bound every finite rounding candidate. *)
Theorem max_biased_exponent[local]:
  (UINT_MAX (:'w) :num) = 2 * INT_MAX (:'w) + 1
Proof
  simp[UINT_MAX_def, INT_MAX_def, dimword_IS_TWICE_INT_MIN,
       DECIDE ``0 < (n:num) ==> 2*n - 1 = 2*(n-1)+1``]
QED

Theorem positive_infinity_value[local]:
  float_to_real (float_plus_infinity (:'t # 'w)) =
   &(2 ** (INT_MAX (:'w) + 1))
Proof
  `w2n (UINT_MAXw : 'w word) = UINT_MAX (:'w)` by
    simp[GSYM WORD_NEG_1, w2n_minus1, UINT_MAX_def] >>
  `(UINT_MAXw : 'w word) <> 0w` by
    simp_tac std_ss [GSYM WORD_NEG_1, word_T_not_zero] >>
  `(UINT_MAX (:'w) : num) = INT_MAX (:'w) + (INT_MAX (:'w) + 1)` by
    (rewrite_tac[max_biased_exponent] >> decide_tac) >>
  simp_tac std_ss [float_plus_infinity_def, float_to_real] >>
  `(&(2 ** INT_MAX (:'w)) : real) <> 0` by simp [] >>
  asm_simp_tac std_ss [LET_THM, w2n_n2w, ZERO_MOD, REAL_DIV_LZERO,
    REAL_ADD_RID, REAL_MUL_RID, EXP_ADD, GSYM REAL_OF_NUM_MUL,
    ZERO_LT_TWOEXP, scale_cancel, wordsLib.WORD_DECIDE ``(0w:word1) <> 1w``]
QED

Theorem last_biased_exp[local]:
  2 <= dimindex (:'w) ==>
   w2n (UINT_MAXw - 1w : 'w word) = 2 * INT_MAX (:'w)
Proof
  strip_tac >>
  `1 < dimword (:'w)` by simp[] >>
  `1 <= UINT_MAX (:'w)` by (rewrite_tac[UINT_MAX_def] >> decide_tac) >>
  `UINT_MAX (:'w) - 1 < dimword (:'w)` by simp[UINT_MAX_def] >>
  `(UINT_MAXw - 1w : 'w word) = n2w (UINT_MAX (:'w) - 1)` by
    (mp_tac (Q.SPECL [`UINT_MAX(:'w)`, `1:num`]
         (INST_TYPE [alpha |-> ``:'w``] n2w_sub)) >>
     asm_simp_tac std_ss [WORD_NEG_1, word_T_def]) >>
  asm_simp_tac std_ss [w2n_n2w, LESS_MOD] >>
  `0 < INT_MIN (:'w)` by simp[ZERO_LT_INT_MIN] >>
  fs[UINT_MAX_def, INT_MAX_def, dimword_IS_TWICE_INT_MIN] >>
  decide_tac
QED

Theorem largest_lt_positive_infinity[local]:
  2 <= dimindex (:'w) ==>
   largest (:'t # 'w) < float_to_real (float_plus_infinity (:'t # 'w))
Proof
  strip_tac >>
  `w2n (UINT_MAXw - 1w : 'w word) = 2 * INT_MAX (:'w)` by
    metis_tac[last_biased_exp] >>
  `w2n (UINT_MAXw : 'w word) = UINT_MAX (:'w)` by
    simp[GSYM WORD_NEG_1, w2n_minus1, UINT_MAX_def] >>
  `1 < dimindex (:'w)` by decide_tac >>
  asm_simp_tac std_ss [largest_is_top, float_top_def, float_plus_infinity_def,
     float_to_real_bits_lt, smtfp_mag_lt_def] >>
  disj1_tac >>
  asm_simp_tac std_ss [WORD_LO, max_biased_exponent]
QED

Theorem ghost_distance[local]:
  EVEN H /\ x < &H /\ 0 <= x /\ n < H /\
   2 * abs (&n - x) <= 1 /\
   ((2 * abs (&n - x) = 1) ==>
    (mode = RNE /\ EVEN n \/ mode = RNA /\ x <= &n)) ==>
    abs (&n - x) < &H - x /\ abs (&n - x) < &H + x
Proof
  strip_tac >>
  `n + 1 <= H` by decide_tac >>
  `(&n:real) + 1 <= &H` by simp[REAL_OF_NUM_ADD] >>
  Cases_on `2 * abs (&n - x) < 1`
  >- realLib.REAL_ASM_ARITH_TAC >>
  `2 * abs (&n - x) = 1` by realLib.REAL_ASM_ARITH_TAC >>
  Cases_on `x <= &n` >- realLib.REAL_ASM_ARITH_TAC >>
  `EVEN n` by metis_tac[] >>
  `n + 2 <= H` by
    (Cases_on `H = n + 1` >> fs[EVEN_ADD] >> decide_tac) >>
  `(&n:real) + 2 <= &H` by simp[REAL_OF_NUM_ADD] >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem minus_infinity_value[local]:
  float_to_real (float_minus_infinity (:'t # 'w)) =
   -float_to_real (float_plus_infinity (:'t # 'w))
Proof
  simp_tac std_ss [float_minus_infinity_def, float_to_real_negate]
QED

Theorem nearest_choice_bounds[local]:
  (mode = RNE \/ mode = RNA) /\
   integral_choice_bounds mode vx vy /\
   abs vx = a /\ abs vy = &n /\ abs (vy - vx) = abs (&n - a) ==>
   2 * abs (&n - a) <= 1 /\
   (2 * abs (&n - a) = 1 ==>
    (mode = RNE /\ EVEN n \/ mode = RNA /\ a <= &n))
Proof
  strip_tac >>
  qpat_x_assum `integral_choice_bounds _ _ _` mp_tac >>
  asm_simp_tac (srw_ss()) [integral_choice_bounds_def, REAL_INJ]
QED

Theorem signed_endpoints[local] = realLib.REAL_ARITH
 ``0 <= (a:real) /\ a < h /\ d < h - a /\ d < h + a ==>
   d < abs (h - a) /\ d < abs (-h - a) /\
   d < abs (h - (-a)) /\ d < abs (-h - (-a))``;

Theorem finite_distance[local]:
  2 <= dimindex (:'w) /\ float_is_finite (x : ('t,'w) float) /\
   float_is_finite (y : ('t,'w) float) /\
   float_to_real x = (if s = (0w:word1) then a else -a) /\ 0 <= a /\
   float_to_real y = (if s = 0w then &n else -&(n:num)) /\
   integral_choice_bounds mode (float_to_real x) (float_to_real y) /\
   (mode = RNE \/ mode = RNA) ==>
   abs (float_to_real y - float_to_real x) <
     abs (float_to_real (float_plus_infinity (:'t # 'w)) - float_to_real x) /\
   abs (float_to_real y - float_to_real x) <
     abs (float_to_real (float_minus_infinity (:'t # 'w)) - float_to_real x)
Proof
  strip_tac >>
  qabbrev_tac `H = (2:num) ** (INT_MAX (:'w) + 1)` >>
  `EVEN H` by
    simp_tac std_ss [Abbr `H`, EXP_ADD, EVEN_MULT, EVAL ``EVEN (2 ** 1)``] >>
  `float_to_real (float_plus_infinity (:'t # 'w)) = &H` by
    simp_tac std_ss [Abbr `H`, positive_infinity_value] >>
  `largest (:'t # 'w) < &H` by
    (mp_tac (INST_TYPE [alpha |-> ``:'t``, beta |-> ``:'w``]
       largest_lt_positive_infinity) >> asm_rewrite_tac[]) >>
  `abs (float_to_real x) = a /\ abs (float_to_real y) = &(n:num) /\
    abs (float_to_real y - float_to_real x) = abs (&n - a)` by
    (`0 <= (&n:real)` by simp[] >>
     qpat_assum `float_to_real x = if s = 0w then _ else _`
       (once_rewrite_tac o single) >>
     qpat_assum `float_to_real y = if s = 0w then _ else _`
       (once_rewrite_tac o single) >>
     Cases_on `s = 0w` >>
     asm_simp_tac std_ss [ABS_REFL, ABS_NEG, ABS_N, REAL_SUB_NEG2] >>
     irule ABS_SUB) >>
  `a <= largest (:'t # 'w)` by
    (qpat_assum `abs (float_to_real x) = a` (fn th =>
      qpat_assum `float_is_finite (x : ('t,'w) float)`
        (ACCEPT_TAC o PURE_ONCE_REWRITE_RULE [th] o
         MATCH_MP float_to_real_finite))) >>
  `(&(n:num):real) <= largest (:'t # 'w)` by
    (qpat_assum `abs (float_to_real y) = &(n:num)` (fn th =>
      qpat_assum `float_is_finite (y : ('t,'w) float)`
        (ACCEPT_TAC o PURE_ONCE_REWRITE_RULE [th] o
         MATCH_MP float_to_real_finite))) >>
  `a < &H /\ n < H` by
    (rewrite_tac [GSYM REAL_LT] >> conj_tac >> irule REAL_LET_TRANS >>
     qexists_tac `largest (:'t # 'w)` >> simp[]) >>
  `2 * abs (&n - a) <= 1 /\
    (2 * abs (&n - a) = 1 ==>
     (mode = RNE /\ EVEN n \/ mode = RNA /\ a <= &n))` by
    (mp_tac (Q.INST [`vx` |-> `float_to_real (x : ('t,'w) float)`,
                     `vy` |-> `float_to_real (y : ('t,'w) float)`]
        nearest_choice_bounds) >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  `abs (&n - a) < &H - a /\ abs (&n - a) < &H + a` by
    (mp_tac (Q.INST [`x` |-> `a:real`] ghost_distance) >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  mp_tac (Q.INST [`h` |-> `&H:real`, `d` |-> `abs (&n - a)`]
    signed_endpoints) >>
  Cases_on `s = 0w` >> asm_simp_tac std_ss [minus_infinity_value]
QED

Theorem overflow_result[local]:
  2 <= dimindex (:'w) /\ INT_MAX (:'w) < dimindex (:'t) /\
   mode <> RTZ /\ (x : ('t,'w) float).Exponent = UINT_MAXw - 1w /\
   float_value x = Float r /\
   real_of_int (smt_real_to_int mode r) =
     (if x.Sign = 0w then &(2 ** (INT_MAX (:'w) + 1))
      else -&(2 ** (INT_MAX (:'w) + 1))) ==>
   smt_float_round_to_integral mode x =
     <|Sign := x.Sign; Exponent := UINT_MAXw; Significand := 0w|>
Proof
  strip_tac >>
  `float_to_real x = r` by metis_tac[float_value_float_to_real] >>
  `largest (:'t # 'w) < &(2 ** (INT_MAX (:'w) + 1))` by
    metis_tac[largest_lt_positive_infinity, positive_infinity_value] >>
  `(0:real) <= &(2 ** (INT_MAX (:'w) + 1))` by simp[] >>
  `abs (real_of_int (smt_real_to_int mode r)) = &(2 ** (INT_MAX (:'w) + 1))` by
    (Cases_on `x.Sign = 0w` >> asm_simp_tac std_ss [ABS_REFL, ABS_NEG]) >>
  `smt_float_integral_overflow mode x` by
    (simp_tac std_ss [smt_float_integral_overflow_def] >>
     qpat_assum `float_to_real x = r` (rewrite_tac o single) >>
     qpat_assum `abs (real_of_int (smt_real_to_int mode r)) = _`
       (rewrite_tac o single) >> asm_rewrite_tac[]) >>
  wordsLib.Cases_on_word_value `x.Sign` >>
  asm_simp_tac (srw_ss()) [smt_float_round_to_integral_def,
    float_plus_infinity_def, float_minus_infinity_def, float_negate_def,
    float_accfupds, float_accessors,
    wordsLib.WORD_DECIDE ``(0w:word1) <> 1w``,
    wordsLib.WORD_DECIDE ``~(0w:word1) = 1w``]
QED

(* Convert the circuit increment to the rounding intervals for the result. *)
Theorem nearest_even_distance[local]:
    0 <= (f:real) /\ f < 1 /\
   (inc <=> 1 < 2 * f \/ 2 * f = 1 /\ ODD q) ==>
   let delta = if inc then 1 - f else f in
   let n = q + if inc then 1 else 0 in
   2 * delta <= 1 /\ (2 * delta = 1 ==> EVEN n)
Proof
  simp_tac std_ss [LET_THM] >> strip_tac >>
  conj_tac >- (Cases_on `inc` >> fs[] >> realLib.REAL_ASM_ARITH_TAC) >>
  strip_tac >>
  `2 * f = 1` by (Cases_on `inc` >> fs[] >> realLib.REAL_ASM_ARITH_TAC) >>
  `~(1 < 2 * f)` by asm_rewrite_tac[REAL_LT_REFL] >>
  `inc <=> ODD q` by metis_tac[] >>
  Cases_on `inc` >> fs[EVEN_ADD, EVEN_ODD]
QED

Theorem nearest_away_distance[local]:
    0 <= (f:real) /\ f < 1 /\ (inc <=> 1 <= 2 * f) ==>
   let delta = if inc then 1 - f else f in
   2 * delta <= 1 /\ (2 * delta = 1 ==> inc)
Proof
  strip_tac >>
  Cases_on `inc` >> fs[LET_THM] >> realLib.REAL_ASM_ARITH_TAC
QED

Theorem unsigned_delta[local]:
    0 <= (f:real) /\ f < 1 ==>
   abs (q - (q + f)) = f /\ abs ((q + 1) - (q + f)) = 1 - f
Proof
  realLib.REAL_ARITH_TAC
QED

Theorem unsigned_round_distance[local]:
    0 <= f /\ f < 1 ==>
  abs (&(q + if inc then 1 else 0) - (&q + f)) =
  if inc then 1 - f else f
Proof
  Cases_on `inc` >>
  asm_simp_tac std_ss [ADD_CLAUSES, GSYM REAL_OF_NUM_ADD, REAL_ADD_RID] >>
  metis_tac [unsigned_delta]
QED

Theorem directed_arith[local]:
    0 <= (z:real) /\ 0 <= f /\ f < 1 ==>
   z - 1 < z + f /\ z <= z + f /\ z + f < z + 1 /\
   -(z + f) <= -z /\ -z - 1 < -(z + f) /\ -(z + f) < -z + 1 /\
   (f = 0 ==> z + f <= z /\ -z <= -(z + f)) /\
   (f <> 0 ==> (z+1) - 1 < z + f /\ z + f <= z+1 /\
               -(z+1) <= -(z+f) /\ -(z+f) < -(z+1) + 1)
Proof
  realLib.REAL_ARITH_TAC
QED

Theorem quotient_bounds[local]:
    0 <= (f:real) /\ f < 1 /\
   (f = 0 <=> r = 0) /\
   (2 * f = 1 <=> 2 * r = d) /\
   (1 < 2 * f <=> d < 2 * r) /\
   n = smtfp_circuit_round mode s q r d /\
   x = (if s = 0w then &q + f else -(&q + f)) /\
   y = (if s = 0w then &n else -&n) ==>
   integral_choice_bounds mode x y
Proof
  let
     val directed =
       wordsLib.Cases_on_word_value `s` >> Cases_on `f = 0` >>
       fs [Abbr `inc`, smtfp_circuit_round_up_def, GSYM REAL_OF_NUM_ADD,
           Excl "REAL_ADD"]
   in
   strip_tac >>
  qabbrev_tac `inc = smtfp_circuit_round_up mode s q r d` >>
  `n = q + if inc then 1 else 0` by
    asm_simp_tac std_ss [smtfp_circuit_round_def, Abbr `inc`] >>
  `0 <= (&q + f : real)` by (irule REAL_LE_ADD >> simp[]) >>
  `0 <= (&q : real) /\ 0 <= (&n : real)` by simp[] >>
  `abs x = &q + f /\ abs y = &n` by
    (qpat_assum `x = if s = 0w then _ else _` (once_rewrite_tac o single) >>
     qpat_assum `y = if s = 0w then _ else _` (once_rewrite_tac o single) >>
     Cases_on `s = 0w` >> asm_simp_tac std_ss [ABS_REFL, ABS_NEG, ABS_N]) >>
  `abs (y - x) = abs (&n - (&q + f))` by
    (qpat_assum `x = if s = 0w then _ else _` (once_rewrite_tac o single) >>
     qpat_assum `y = if s = 0w then _ else _` (once_rewrite_tac o single) >>
     Cases_on `s = 0w` >> asm_simp_tac std_ss [REAL_SUB_NEG2] >>
     metis_tac [ABS_SUB]) >>
  `abs (y - x) = if inc then 1 - f else f` by
    (qpat_assum `abs (y - x) = abs _` (once_rewrite_tac o single) >>
     qpat_assum `n:num = q + _` (once_rewrite_tac o single) >>
     irule unsigned_round_distance >> simp []) >>
  mp_tac (Q.INST [`z` |-> `&q:real`] directed_arith) >>
   impl_tac >- simp [] >> strip_tac >>
  Cases_on `mode` >>
  simp_tac std_ss [integral_choice_bounds_def,
                   TypeBase.case_def_of ``:smt_rounding``]
   >- (`inc <=> 1 < 2 * f \/ 2 * f = 1 /\ ODD q` by
        (Cases_on `r = 0`
         >- (`f = 0` by metis_tac [] >>
             fs [Abbr `inc`, smtfp_circuit_round_up_def]) >>
         simp [Abbr `inc`, smtfp_circuit_round_up_def] >> metis_tac []) >>
       `2 * abs (y - x) <= 1 /\ (2 * abs (y - x) = 1 ==> EVEN n)` by
        (qpat_assum `abs (y - x) = if inc then 1 - f else f`
           (once_rewrite_tac o single) >>
         qpat_assum `n:num = q + _` (once_rewrite_tac o single) >>
         mp_tac (Q.INST [`f` |-> `f:real`, `q` |-> `q:num`,
                        `inc` |-> `inc:bool`] nearest_even_distance) >>
         asm_simp_tac std_ss [LET_THM] >> metis_tac []) >>
       conj_tac >- metis_tac [] >> strip_tac >>
       qexists_tac `n` >> metis_tac [])
   >- (`inc <=> 1 <= 2 * f` by
        (Cases_on `r = 0`
         >- (`f = 0` by metis_tac [] >>
             fs [Abbr `inc`, smtfp_circuit_round_up_def]) >>
         simp [Abbr `inc`, smtfp_circuit_round_up_def, REAL_LE_LT] >>
         metis_tac [LESS_OR_EQ]) >>
       `2 * abs (y - x) <= 1 /\ (2 * abs (y - x) = 1 ==> inc)` by
        (qpat_assum `abs (y - x) = if inc then 1 - f else f`
           (once_rewrite_tac o single) >>
         mp_tac (Q.INST [`f` |-> `f:real`, `inc` |-> `inc:bool`]
           nearest_away_distance) >>
         asm_simp_tac std_ss [LET_THM] >> metis_tac []) >>
       conj_tac >- metis_tac [] >> strip_tac >>
       `inc` by metis_tac [] >>
       `n = q + 1` by (qpat_assum `n:num = q + _` mp_tac >> simp []) >>
       `(&q + f : real) <= &(q + 1)` by
         (qpat_assum `f < 1` mp_tac >>
          rewrite_tac [GSYM REAL_OF_NUM_ADD] >> realLib.REAL_ARITH_TAC) >>
       qpat_assum `abs x = &q + f` (once_rewrite_tac o single) >>
       qpat_assum `abs y = &n` (once_rewrite_tac o single) >>
       qpat_assum `n:num = q + 1` (once_rewrite_tac o single) >>
       first_assum ACCEPT_TAC)
   >- directed
   >- directed
   >- (Cases_on `s = 0w` >>
       fs [Abbr `inc`, smtfp_circuit_round_up_def, REAL_NEG_LE0,
           GSYM REAL_OF_NUM_ADD, Excl "REAL_ADD"])
   end
QED

Theorem quotient_fractions[local]:
  0 < d /\ r < d ==>
   let f = (&r / &d : real) in
   0 <= f /\ f < 1 /\
   (f = 0 <=> r = 0) /\
   (2 * f = 1 <=> 2 * r = d) /\
   (1 < 2 * f <=> d < 2 * r)
Proof
  simp_tac std_ss [LET_THM] >> strip_tac >>
  `0 < (&d:real)` by simp[] >>
  `(2 * (&r / &d) : real) = &(2 * r) / &d` by
    simp_tac std_ss [real_div, REAL_MUL_ASSOC, REAL_OF_NUM_MUL] >>
  asm_simp_tac std_ss [REAL_LE_DIV, REAL_POS, REAL_EQ_LDIV_EQ, REAL_LT_LDIV_EQ,
    REAL_LT_RDIV_EQ, REAL_INJ, REAL_LT, REAL_MUL_LZERO, REAL_MUL_LID]
QED

Theorem signed_quotient_candidate[local]:
  2 <= dimindex (:'w) /\ 0 < d /\
   float_is_finite (x : ('t,'w) float) /\ float_is_finite y /\
   x.Sign = y.Sign /\
   float_to_real x = (if s = 0w then (&m / &d : real) else -(&m / &d)) /\
   n = smtfp_circuit_round mode s (m DIV d) (m MOD d) d /\
   float_to_real y = (if s = 0w then &n else -&n) ==>
   smt_float_round_to_integral mode x = y
Proof
  strip_tac >>
  `float_value x = Float (float_to_real x)` by
    metis_tac [float_value_eq_float_to_real] >>
  `real_of_int (smt_real_to_int mode (float_to_real x)) = float_to_real y` by
    (mp_tac (Q.INST [`m` |-> `m:num`, `d` |-> `d:num`,
                    `mode` |-> `mode`, `s` |-> `s:word1`]
        smt_real_to_int_quotient) >>
     Cases_on `s = 0w` >>
     asm_simp_tac std_ss [LET_THM, real_of_int_neg, real_of_int_num]) >>
  `m MOD d < d` by asm_simp_tac std_ss [MOD_LESS] >>
  `(&m / &d : real) = &(m DIV d) + &(m MOD d) / &d` by
    metis_tac[integral_quotient_value] >>
  `0 <= (&(m MOD d) / &d : real) /\ (&(m MOD d) / &d : real) < 1 /\
    ((&(m MOD d) / &d : real) = 0 <=> m MOD d = 0) /\
    (2 * (&(m MOD d) / &d : real) = 1 <=> 2 * (m MOD d) = d) /\
    (1 < 2 * (&(m MOD d) / &d : real) <=> d < 2 * (m MOD d))` by
    (mp_tac (Q.INST [`r` |-> `m MOD d`, `d` |-> `d:num`] quotient_fractions) >>
     asm_simp_tac std_ss [LET_THM]) >>
  `integral_choice_bounds mode (float_to_real x) (float_to_real y)` by
    (mp_tac (Q.INST [`q` |-> `m DIV d`, `r` |-> `m MOD d`,
                     `f` |-> `&(m MOD d) / &d : real`]
        (INST [mk_var ("x", realSyntax.real_ty) |->
                  ``float_to_real (x : ('t,'w) float)``,
               mk_var ("y", realSyntax.real_ty) |->
                  ``float_to_real (y : ('t,'w) float)``] quotient_bounds)) >>
     impl_tac >- asm_rewrite_tac[] >> disch_then ACCEPT_TAC) >>
  `0 <= (&m / &d : real)` by simp[REAL_LE_DIV] >>
  `float_to_real y = real_of_int (smt_real_to_int mode (float_to_real x))` by
    (sym_tac >> first_assum ACCEPT_TAC) >>
  match_mp_tac (Q.INST [`r` |-> `float_to_real (x : ('t,'w) float)`]
    smt_float_round_to_integral_candidate) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  strip_tac >>
  match_mp_tac (Q.INST [`x` |-> `x:('t,'w) float`, `y` |-> `y:('t,'w) float`,
                        `mode` |-> `mode`, `a` |-> `&m / &d : real`,
                        `s` |-> `s:word1`, `n` |-> `n:num`] finite_distance) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[]
QED

Theorem fixed_integral[local]:
  2 <= dimindex (:'w) /\ float_is_finite (x : ('t,'w) float) /\
   float_to_real x = (if s = (0w:word1) then &n else -&(n:num)) ==>
   smt_float_round_to_integral mode x = x
Proof
  strip_tac >>
  match_mp_tac (Q.INST [`x` |-> `x:('t,'w) float`, `y` |-> `x:('t,'w) float`,
                        `d` |-> `1:num`, `m` |-> `n:num`, `n` |-> `n:num`,
                        `s` |-> `s:word1`] signed_quotient_candidate) >>
  asm_simp_tac (srw_ss()) [DIV_1, MOD_1, smtfp_circuit_round_exact, REAL_OVER1]
QED

Theorem zero_bits_value[local]:
  float_to_real (<|Sign := s; Exponent := 0w; Significand := 0w|> :
      ('t,'w) float) = 0
Proof
  once_rewrite_tac[float_to_real_bits_sign] >>
  simp_tac std_ss [float_to_real, LET_THM, w2n_n2w, ZERO_MOD,
    REAL_DIV_LZERO, REAL_MUL_RZERO, REAL_NEG_0]
QED

Theorem small_result[local]:
  2 <= dimindex (:'w) /\ w2n e < INT_MAX (:'w) /\
   ~(e = 0w /\ f = 0w) ==>
   let x = <|Sign := s; Exponent := e; Significand := f|> : ('t,'w) float in
   let (s', e', f') = smtfp_word_integral_small mode s e f in
   smt_float_round_to_integral mode x =
     <|Sign := s'; Exponent := e'; Significand := f'|>
Proof
  simp_tac std_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `x = <|Sign := s; Exponent := e; Significand := f|> :
    ('t,'w) float` >>
  qabbrev_tac `D = (2:num) ** (INT_MAX (:'w) + dimindex (:'t) -
                           smtfp_circuit_exp e)` >>
  qabbrev_tac `m = smtfp_circuit_sig (e:'w word) (f:'t word)` >>
  qabbrev_tac `up = smtfp_circuit_round_up mode s 0 m D` >>
  qabbrev_tac `bias_word = n2w (INT_MAX (:'w)) : 'w word` >>
  `0 < INT_MAX (:'w) /\ INT_MAX (:'w) < dimword (:'w) /\
    bias_word <> 0w /\ bias_word <> UINT_MAXw` by
    simp[Abbr `bias_word`, bias_range] >>
  `e <> UINT_MAXw` by
    (strip_tac >> fs[GSYM WORD_NEG_1, w2n_minus1, GSYM UINT_MAX_def] >>
     mp_tac (INST_TYPE [alpha |-> ``:'w``] BOUND_ORDER) >>
     decide_tac) >>
  `float_is_finite x` by simp[Abbr `x`, finite_bits, LET_THM] >>
  `smtfp_circuit_exp e <= INT_MAX (:'w) + dimindex (:'t)` by
    (Cases_on `e = 0w` >> fs[smtfp_circuit_exp_def] >> decide_tac) >>
  `float_to_real x = if s = 0w then (&m / &D : real) else -(&m / &D)` by
    (mp_tac (Q.INST [`e` |-> `e:'w word`, `f` |-> `f:'t word`,
                     `s` |-> `s:word1`] rational_value) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     simp_tac std_ss [Abbr `x`, Abbr `m`, Abbr `D`, LET_THM]) >>
  `0 < m /\ m < D /\
    smtfp_word_integral_small mode s e f =
    (s, if up then bias_word else 0w, 0w)` by
    (mp_tac (Q.INST [`e` |-> `e:'w word`, `f` |-> `f:'t word`,
                     `s` |-> `s:word1`, `mode` |-> `mode`] small_fields) >>
     impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
     simp_tac std_ss [LET_THM, Abbr `m`, Abbr `D`,
                      Abbr `up`, Abbr `bias_word`]) >>
  `0 < D` by decide_tac >>
  qabbrev_tac `y = <|Sign := s;
                       Exponent := if up then bias_word else 0w;
                       Significand := 0w|> : ('t,'w) float` >>
  `float_is_finite y` by
    (Cases_on `up` >> simp[Abbr `y`, finite_bits, LET_THM, GSYM WORD_NEG_1]) >>
  `w2n bias_word = INT_MAX (:'w)` by
    asm_simp_tac std_ss [Abbr `bias_word`, w2n_n2w, LESS_MOD] >>
  `float_to_real (<|Sign := s; Exponent := bias_word; Significand := 0w|> :
       ('t,'w) float) = if s = 0w then 1 else -1` by
    (mp_tac (Q.INST [`e` |-> `bias_word:'w word`,
                     `s` |-> `s:word1`] normal_zero_value) >>
     impl_tac >- asm_rewrite_tac[LESS_EQ_REFL] >>
     qpat_assum `w2n bias_word = INT_MAX (:'w)` (rewrite_tac o single) >>
     simp_tac std_ss [LET_THM, SUB_EQUAL_0, EXP_0]) >>
  `float_to_real y = if s = 0w then &(if up then 1n else 0)
                    else -&(if up then 1n else 0)` by
    (Cases_on `up` >>
     asm_simp_tac std_ss [Abbr `y`, zero_bits_value, REAL_NEG_0, COND_ID]) >>
  `x.Sign = y.Sign` by simp[Abbr `x`, Abbr `y`] >>
  `m DIV D = 0 /\ m MOD D = m` by simp[LESS_DIV_EQ_ZERO, LESS_MOD] >>
  `(if up then 1n else 0) =
    smtfp_circuit_round mode s (m DIV D) (m MOD D) D` by
    asm_simp_tac std_ss [Abbr `up`, smtfp_circuit_round_def, ADD_CLAUSES] >>
  `smt_float_round_to_integral mode x = y` by
    (mp_tac (Q.INST [`x` |-> `x:('t,'w) float`, `y` |-> `y:('t,'w) float`,
                     `mode` |-> `mode`, `d` |-> `D:num`, `m` |-> `m:num`,
                     `n` |-> `if up then 1n else 0`, `s` |-> `s:word1`]
        signed_quotient_candidate) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  asm_simp_tac std_ss [pairTheory.pair_CASE_def, pairTheory.UNCURRY_DEF,
                       Abbr `y`]
QED

Theorem middle_result[local]:
  2 <= dimindex (:'w) /\ dimindex (:'m) = dimindex (:'t) + 1 /\
   dimindex (:'t) < dimword (:'c) /\ e <> (UINT_MAXw : 'w word) /\
   INT_MAX (:'w) <= w2n e /\ w2n e - INT_MAX (:'w) < dimindex (:'t) ==>
   let x = <|Sign := s; Exponent := e; Significand := f|> : ('t,'w) float in
   let (s', e', f') = smtfp_word_integral_middle mode s e
      ((w2w f : 'm word) + (1w << dimindex (:'t)))
      (n2w (w2n e - INT_MAX (:'w)) : 'c word) in
   smt_float_round_to_integral mode x =
     <|Sign := s'; Exponent := e'; Significand := f'|>
Proof
  let
    val apply_candidate =
      match_mp_tac (Q.INST [`mode` |-> `mode`, `d` |-> `D:num`,
                            `m` |-> `m:num`, `n` |-> `n:num`,
                            `s` |-> `s:word1`] signed_quotient_candidate) >>
      rpt conj_tac >>
      (first_assum ACCEPT_TAC ORELSE simp_tac std_ss [Abbr `n`])
  in
  simp_tac std_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `x = <|Sign := s; Exponent := e; Significand := f|> :
    ('t,'w) float` >>
  qabbrev_tac `u = w2n e - INT_MAX (:'w)` >>
  `u < dimindex (:'t)` by (qunabbrev_tac `u` >> decide_tac) >>
  qabbrev_tac `d = dimindex (:'t) - u` >>
  qabbrev_tac `D = (2:num) ** d` >>
  qabbrev_tac `m = 2 ** dimindex (:'t) + w2n (f : 't word)` >>
  qabbrev_tac `n = smtfp_circuit_round mode s (m DIV D) (m MOD D) D` >>
  `0 < INT_MAX (:'w)` by simp[bias_range] >>
  `e <> 0w` by
    (once_rewrite_tac [GSYM w2n_eq_0] >> decide_tac) >>
  `w2n e = INT_MAX (:'w) + u` by
    (qunabbrev_tac `u` >> decide_tac) >>
  `smtfp_circuit_sig e f = m /\ smtfp_circuit_exp e = w2n e` by
    simp[Abbr `m`, smtfp_circuit_sig_def, smtfp_circuit_exp_def] >>
  `smtfp_circuit_exp e <= INT_MAX (:'w) + dimindex (:'t) /\
    INT_MAX (:'w) + dimindex (:'t) - smtfp_circuit_exp e = d` by
    (asm_simp_tac std_ss [Abbr `d`] >> decide_tac) >>
  `float_to_real x = if s = 0w then (&m / &D : real) else -(&m / &D)` by
    (mp_tac (Q.INST [`e` |-> `e:'w word`, `f` |-> `f:'t word`,
                     `s` |-> `s:word1`] rational_value) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     simp_tac pure_ss [LET_THM] >>
     qpat_assum `smtfp_circuit_sig e f = m` (rewrite_tac o single) >>
     qpat_assum `INT_MAX (:'w) + dimindex (:'t) - smtfp_circuit_exp e = d`
       (rewrite_tac o single) >>
     simp_tac std_ss [Abbr `x`, Abbr `D`]) >>
  `float_is_finite x /\ float_value x = Float (float_to_real x)` by
    simp[Abbr `x`, finite_bits, LET_THM] >>
  `2 ** dimindex (:'t) <= m /\ m < dimword (:'m)` by
    (`w2n f < 2 ** dimindex (:'t)` by simp[GSYM dimword_def, w2n_lt] >>
     simp_tac std_ss [Abbr `m`, dimword_def] >>
     `2 ** (dimindex (:'t) + 1) = 2 ** dimindex (:'t) * 2` by
       simp_tac std_ss [EXP_ADD, EVAL ``2n ** 1``] >>
     asm_rewrite_tac[] >> decide_tac) >>
  `(smtfp_word_integral_middle mode s e
       ((w2w f : 'm word) + (1w << dimindex (:'t))) (n2w u : 'c word) :
       word1 # 'w word # 't word) =
    if n = 2 ** (u+1) then (s, e + 1w, 0w) else (s, e, n2w (n * D))` by
    (rewrite_tac [input_significand] >>
     qpat_assum `Abbrev (m = _)` (fn th =>
       rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     mp_tac (Q.INST [`m` |-> `m:num`, `u` |-> `u:num`,
                     `e` |-> `e:'w word`, `s` |-> `s:word1`,
                     `mode` |-> `mode`] middle_fields) >>
     impl_tac >- (rpt conj_tac >>
       (first_assum ACCEPT_TAC)) >>
     simp_tac std_ss [LET_THM, Abbr `d`, Abbr `D`, Abbr `n`]) >>
  `0 < D` by simp[Abbr `D`] >>
  `d + u = dimindex (:'t)` by (qunabbrev_tac `d` >> decide_tac) >>
  `m < 2 ** (dimindex (:'t) + 1)` by
    (qpat_assum `dimindex (:'m) = dimindex (:'t) + 1` (fn th =>
      qpat_assum `m < dimword (:'m)`
        (ACCEPT_TAC o REWRITE_RULE [dimword_def, th]))) >>
  `2 ** u <= n /\ n <= 2 ** (u+1)` by
    (mp_tac (Q.INST [`t` |-> `dimindex (:'t)`] round_bounds) >>
     asm_simp_tac std_ss [Abbr `n`, Abbr `D`]) >>
  `w2n (e + 1w) = w2n e + 1 /\ e + 1w <> 0w /\
    (e + 1w = UINT_MAXw <=> e = UINT_MAXw - 1w)` by metis_tac[no_wrap_succ] >>
  `INT_MAX (:'w) <= w2n (e + 1w) /\
    w2n (e + 1w) - INT_MAX (:'w) = u + 1` by decide_tac >>
  qpat_assum `smtfp_word_integral_middle _ _ _ _ _ = _`
    (PURE_REWRITE_TAC o single) >>
  Cases_on `n = 2 ** (u+1)` >>
  (let
     fun select th =
       simp_tac std_ss [th, pairTheory.pair_CASE_def, pairTheory.UNCURRY_DEF,
                         pairTheory.FST, pairTheory.SND]
   in
     qpat_assum `n = 2 ** (u+1)` select ORELSE
     qpat_assum `n <> 2 ** (u+1)` select
   end)
  >- (Cases_on `e + 1w = UINT_MAXw`
      >- (`e = UINT_MAXw - 1w` by metis_tac[] >>
          `w2n e = 2 * INT_MAX (:'w)` by metis_tac[last_biased_exp] >>
          `u = INT_MAX (:'w)` by decide_tac >>
          `m DIV D < 2 ** (u+1)` by
            (`2 ** (u + 1) * D = 2 ** (dimindex (:'t) + 1)` by
                (`u + 1 + d = dimindex (:'t) + 1` by decide_tac >>
                 asm_simp_tac std_ss [Abbr `D`, GSYM EXP_ADD]) >>
             asm_simp_tac std_ss [DIV_LT_X]) >>
          `mode = RTZ ==> n = m DIV D` by
            (simp_tac std_ss [Abbr `n`] >> strip_tac >>
             asm_simp_tac (srw_ss()) [smtfp_circuit_round_def,
                                     smtfp_circuit_round_up_def]) >>
          `mode <> RTZ` by metis_tac[DECIDE ``~((k:num) < k)``] >>
          `real_of_int (smt_real_to_int mode (float_to_real x)) =
            (if s = 0w then &n else -&(n:num))` by
            (mp_tac (Q.INST [`m` |-> `m:num`, `d` |-> `D:num`,
                            `mode` |-> `mode`, `s` |-> `s:word1`]
                smt_real_to_int_quotient) >>
             Cases_on `s = 0w` >>
             asm_simp_tac std_ss [LET_THM, real_of_int_neg, real_of_int_num,
                                     Abbr `n`]) >>
          `x.Sign = s /\ x.Exponent = e` by simp[Abbr `x`] >>
          `INT_MAX (:'w) < dimindex (:'t)` by decide_tac >>
          `x.Exponent = UINT_MAXw - 1w` by metis_tac[] >>
          `real_of_int (smt_real_to_int mode (float_to_real x)) =
            (if x.Sign = 0w then &(2 ** (INT_MAX (:'w) + 1))
             else -&(2 ** (INT_MAX (:'w) + 1)))` by asm_rewrite_tac[] >>
          `smt_float_round_to_integral mode x =
            <|Sign := x.Sign; Exponent := UINT_MAXw; Significand := 0w|>` by
            (match_mp_tac (Q.INST
              [`r` |-> `float_to_real (x : ('t,'w) float)`] overflow_result) >>
             rpt conj_tac >> first_assum ACCEPT_TAC) >>
          asm_simp_tac std_ss [GSYM WORD_NEG_1]) >>
      qabbrev_tac `y = <|Sign := s; Exponent := e + 1w; Significand := 0w|> :
                          ('t,'w) float` >>
      `float_is_finite y` by simp[Abbr `y`, finite_bits] >>
      `x.Sign = y.Sign` by simp[Abbr `x`, Abbr `y`] >>
      `float_to_real y = if s = 0w then &n else -&(n:num)` by
        (mp_tac (Q.INST [`e` |-> `e + 1w : 'w word`,
                         `s` |-> `s:word1`] normal_zero_value) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         asm_simp_tac std_ss [Abbr `y`, LET_THM]) >>
      apply_candidate) >>
  `n < 2 ** (u+1)` by decide_tac >>
  qabbrev_tac `y = <|Sign := s; Exponent := e; Significand := n2w (n * D)|> :
                      ('t,'w) float` >>
  `float_is_finite y` by simp[Abbr `y`, finite_bits] >>
  `x.Sign = y.Sign` by simp[Abbr `x`, Abbr `y`] >>
  `float_to_real y = if s = 0w then &n else -&(n:num)` by
    (mp_tac (Q.INST [`e` |-> `e:'w word`, `s` |-> `s:word1`,
                     `u` |-> `u:num`, `n` |-> `n:num`] normalized_value) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp_tac std_ss [Abbr `y`, Abbr `D`, Abbr `d`, LET_THM]) >>
  apply_candidate
  end
QED

Theorem smtfp_word_round_to_integral_exact:
  2 <= dimindex (:'w) /\ dimindex (:'m) = dimindex (:'t) + 1 /\
   dimindex (:'w) <= dimindex (:'c) /\ dimindex (:'t) < dimword (:'c) ==>
   smtfp_word_round_to_integral mode s (e : 'w word) (f : 't word)
     (:'m # 'c) = smtfp_round_to_integral mode (smtfp_bits s e f)
Proof
  strip_tac >>
  Cases_on `e = UINT_MAXw`
  >- (simp[smtfp_word_round_to_integral_def,
            smtfp_word_round_to_integral_fields_def,
            REWRITE_RULE [GSYM WORD_NEG_1] round_nonfinite_bits]) >>
  qabbrev_tac `x = <|Sign := s; Exponent := e; Significand := f|> :
    ('t,'w) float` >>
  `float_is_finite x /\ smtfp_rep (smtfp_bits s e f) = x` by
    simp[Abbr `x`, finite_bits, LET_THM] >>
  `0 < INT_MAX (:'w)` by simp[bias_range] >>
  asm_simp_tac std_ss [smtfp_word_round_to_integral_def,
    smtfp_word_round_to_integral_fields_def, LET_THM,
    smtfp_round_to_integral_def] >>
  Cases_on `e = 0w /\ f = 0w`
  >- (`smt_float_round_to_integral mode x = x` by
        (mp_tac (Q.INST [`x` |-> `x : ('t,'w) float`,
                         `n` |-> `0:num`, `s` |-> `s:word1`,
                         `mode` |-> `mode`] fixed_integral) >>
         impl_tac
         >- (conj_tac >- first_assum ACCEPT_TAC >>
             conj_tac >- first_assum ACCEPT_TAC >>
             simp[Abbr `x`, zero_bits_value]) >>
         disch_then ACCEPT_TAC) >>
      asm_simp_tac std_ss [pairTheory.UNCURRY, smtfp_bits_def, Abbr `x`]) >>
  asm_simp_tac std_ss [below_bias_word] >>
  Cases_on `w2n e < INT_MAX (:'w)`
  >- (qabbrev_tac `out = smtfp_word_integral_small mode s e f` >>
      `(let (s',e',f') = out in
        smt_float_round_to_integral mode x =
          <|Sign := s'; Exponent := e'; Significand := f'|>)` by
        (mp_tac (Q.INST [`e` |-> `e:'w word`, `f` |-> `f:'t word`,
                         `s` |-> `s:word1`, `mode` |-> `mode`] small_result) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
         simp_tac std_ss [Abbr `out`, Abbr `x`, LET_THM]) >>
      PairCases_on `out` >>
      fs[LET_THM, pairTheory.pair_CASE_def, pairTheory.UNCURRY_DEF,
         smtfp_bits_def]) >>
  `INT_MAX (:'w) <= w2n e` by decide_tac >>
  `e <> 0w` by (strip_tac >> fs[w2n_eq_0] >> decide_tac) >>
  qabbrev_tac `u = w2n e - INT_MAX (:'w)` >>
  `(w2w (e - n2w (INT_MAX (:'w))) : 'c word) = n2w u` by
    asm_simp_tac std_ss [Abbr `u`, read_unbiased] >>
  `(n2w (dimindex (:'t)) <=+ (n2w u : 'c word) <=>
    dimindex (:'t) <= u)` by
    (mp_tac (Q.INST [`e` |-> `e:'w word`] unbiased_large_word) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp_tac std_ss [Abbr `u`, LET_THM]) >>
  asm_simp_tac std_ss [] >>
  Cases_on `dimindex (:'t) <= u`
  >- (`INT_MAX (:'w) + dimindex (:'t) <= smtfp_circuit_exp e` by
       (asm_simp_tac std_ss [smtfp_circuit_exp_def, Abbr `u`] >>
        decide_tac) >>
      qabbrev_tac `n = smtfp_circuit_sig e f *
              2 ** (smtfp_circuit_exp e - (INT_MAX (:'w) + dimindex (:'t)))` >>
      `float_to_real x = if s = 0w then &n else -&(n:num)` by
        (mp_tac (Q.INST [`e` |-> `e:'w word`, `f` |-> `f:'t word`,
                         `s` |-> `s:word1`] scaled_value) >>
         impl_tac >- first_assum ACCEPT_TAC >>
         simp_tac std_ss [Abbr `x`, Abbr `n`, LET_THM]) >>
      `smt_float_round_to_integral mode x = x` by
        (mp_tac (Q.INST [`x` |-> `x:('t,'w) float`,
                         `n` |-> `n:num`, `s` |-> `s:word1`,
                         `mode` |-> `mode`] fixed_integral) >>
         impl_tac >- (rpt conj_tac >>
           first_assum ACCEPT_TAC) >>
         disch_then ACCEPT_TAC) >>
      asm_simp_tac std_ss [pairTheory.UNCURRY, smtfp_bits_def, Abbr `x`]) >>
  `u < dimindex (:'t)` by decide_tac >>
  `w2n e - INT_MAX (:'w) < dimindex (:'t)` by
    (qunabbrev_tac `u` >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `out = (smtfp_word_integral_middle mode s e
       ((w2w f : 'm word) + (1w << dimindex (:'t))) (n2w u : 'c word) :
       word1 # 'w word # 't word)` >>
  `(let (s',e',f') = out in
    smt_float_round_to_integral mode x =
      <|Sign := s'; Exponent := e'; Significand := f'|>)` by
    (mp_tac (Q.INST [`e` |-> `e:'w word`, `f` |-> `f:'t word`,
                     `s` |-> `s:word1`, `mode` |-> `mode`] middle_result) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     simp_tac std_ss [Abbr `out`, Abbr `x`, Abbr `u`, LET_THM]) >>
  PairCases_on `out` >>
  qpat_x_assum `$LET _ _` mp_tac >>
  simp_tac pure_ss [LET_THM, pairTheory.pair_CASE_def,
                     pairTheory.ELIM_UNCURRY, smtfp_bits_def] >>
  TRY BETA_TAC >>
  disch_then (rewrite_tac o single) >>
  asm_simp_tac std_ss [pairTheory.FST, pairTheory.SND]
QED
