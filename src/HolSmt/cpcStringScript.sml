(* Copyright (c) 2026 The HOL4 contributors. *)

Theory cpcString
Ancestors
  cpcCore HolSmt smtstring
Libs
  intLib

open listTheory rich_listTheory integerTheory arithmeticTheory

Definition cpc_seq_deq_diff_def:
  cpc_seq_deq_diff (s : 'a list) t =
    &(LEAST i. LENGTH s <= i \/ LENGTH t <= i \/ EL i s <> EL i t) : int
End

Definition cpc_str_deq_diff_def:
  cpc_str_deq_diff s t =
    cpc_seq_deq_diff (smtstr_rep s) (smtstr_rep t)
End

Definition cpc_seq_witness_length_def:
  cpc_seq_witness_length (n : int) (id : int) : 'a list =
    REPLICATE (Num n) ARB
End

Definition cpc_str_witness_length_def:
  cpc_str_witness_length (n : int) (id : int) =
    SmtStr (REPLICATE (Num n) 0)
End

Theorem seq_witness_length:
  !n id. 0 <= n ==> (&(LENGTH (cpc_seq_witness_length n id)) : int) = n
Proof
  simp [cpc_seq_witness_length_def, INT_OF_NUM]
QED

Theorem str_witness_length:
  !n id. 0 <= n ==> smtstr_len (cpc_str_witness_length n id) = n
Proof
  simp [cpc_str_witness_length_def, smtstr_len_def, smtstr_rep_def,
        EVERY_REPLICATE, INT_OF_NUM]
QED

Theorem seq_length_non_empty:
  (s : 'a list) <> [] ==> (&(LENGTH s) : int) <> 0
Proof
  simp []
QED

Theorem str_length_non_empty:
  s <> SmtStr [] ==> smtstr_len s <> 0
Proof
  metis_tac [smtstr_len_def, seq_length_non_empty, smtstr_rep_eq_nil]
QED

Theorem seq_unit_inj:
  [a] = [b] ==> a = b
Proof
  simp []
QED

Theorem list_code_inj[local]:
  let code = \s. case s of [c] => (&c : int) | _ => -1 in
    code t = -1 \/ code t <> code s \/ t = s
Proof
  simp [] >>
  Cases_on `t` >> simp [] >>
  Cases_on `t'` >> simp [] >>
  Cases_on `s` >> simp [] >>
  Cases_on `t` >> simp []
QED

Theorem str_code_inj:
  !t s. smtstr_to_code t = -1 \/
     smtstr_to_code t <> smtstr_to_code s \/ t = s
Proof
  rpt gen_tac >>
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_to_code_def, Excl "smtstr_rep_11"] >>
  metis_tac [SIMP_RULE (srw_ss()) [] list_code_inj]
QED

Theorem seq_deq_diff_index[local]:
  (s : 'a list) <> t /\ LENGTH s = LENGTH t ==>
    Num (cpc_seq_deq_diff s t) < LENGTH s /\
    EL (Num (cpc_seq_deq_diff s t)) s <>
    EL (Num (cpc_seq_deq_diff s t)) t
Proof
  strip_tac >>
  `?i. i < LENGTH s /\ EL i s <> EL i t`
    by metis_tac [LIST_EQ_REWRITE] >>
  mp_tac (BETA_RULE (Q.SPEC `i` (Q.INST
    [`P` |-> `\j. LENGTH (s : 'a list) <= j \/ LENGTH t <= j \/
                         EL j s <> EL j t`] WhileTheory.FULL_LEAST_INTRO))) >>
  simp [cpc_seq_deq_diff_def] >> strip_tac >>
  metis_tac [LESS_LESS_EQ_TRANS, NOT_LESS_EQUAL]
QED

Theorem seq_deq_diff_nonneg[local]:
  0 <= cpc_seq_deq_diff s t
Proof
  simp [cpc_seq_deq_diff_def]
QED

Theorem seq_ext:
  (s : 'a list) <> t ==>
    let k = cpc_seq_deq_diff s t in
      (&(LENGTH s) : int) <> &(LENGTH t) \/
      (smt_seq_nth s k <> smt_seq_nth t k /\
       0 <= k /\ k < &(LENGTH s))
Proof
  Cases_on `LENGTH (s : 'a list) = LENGTH t` >> simp [] >>
  strip_tac >>
  drule_all seq_deq_diff_index >> strip_tac >>
  `cpc_seq_deq_diff s t < &(LENGTH s)` by
    (qpat_x_assum `Num _ < _` mp_tac >>
     simp [cpc_seq_deq_diff_def]) >>
  gs [smt_seq_nth_def, seq_deq_diff_nonneg]
QED

Theorem str_ext:
  s <> t ==>
    let k = cpc_str_deq_diff s t in
      smtstr_len s <> smtstr_len t \/
      (smtstr_substr s k 1 <> smtstr_substr t k 1 /\
       0 <= k /\ k < smtstr_len s)
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [cpc_str_deq_diff_def, smtstr_len_def, Excl "smtstr_rep_11"] >>
  Cases_on `LENGTH (smtstr_rep s) = LENGTH (smtstr_rep t)` >>
  simp [Excl "smtstr_rep_11"] >>
  strip_tac >>
  drule_all seq_deq_diff_index >> strip_tac >>
  qabbrev_tac `k = cpc_seq_deq_diff (smtstr_rep s) (smtstr_rep t)` >>
  `0 <= k` by simp [Abbr `k`, seq_deq_diff_nonneg] >>
  `k < &(LENGTH (smtstr_rep s))` by
    (qpat_x_assum `Num _ < _` mp_tac >>
     simp [Abbr `k`, cpc_seq_deq_diff_def]) >>
  `smtstr_rep (smtstr_substr s k 1) = [EL (Num k) (smtstr_rep s)]`
    by simp [smtstr_rep_substr_positive] >>
  `smtstr_rep (smtstr_substr t k 1) = [EL (Num k) (smtstr_rep t)]`
    by gs [smtstr_rep_substr_positive] >>
  gs [Excl "smtstr_rep_11"]
QED

Theorem rep_extract[local]:
  smtstr_rep (smtstr_substr s i n) = smt_seq_extract (smtstr_rep s) i n
Proof
  simp [smtstr_rep_substr, smt_seq_extract_def]
QED

Theorem seq_extract_cut[local]:
  !n (s : 'a list). 0 <= n /\ n <= (&(LENGTH s) : int) ==>
    smt_seq_extract s 0 n = TAKE (Num n) s /\
    smt_seq_extract s n (&(LENGTH s) - n) = DROP (Num n) s
Proof
  rpt strip_tac >>
  `&(Num n) = n` by simp [INT_OF_NUM] >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  simp [smt_seq_extract_def, INT_SUB] >>
  rw [] >>
  gs [DROP_EQ_NIL, TAKE_LENGTH_TOO_LONG, LENGTH_DROP] >>
  intLib.ARITH_TAC
QED

Theorem seq_decompose:
  0 <= n /\ (&(LENGTH (s : 'a list)) : int) >= n ==>
    let p = smt_seq_extract s 0 n in
    let q = smt_seq_extract s n (&(LENGTH s) - n) in
      s = p ++ q /\ (&(LENGTH p) : int) = n
Proof
  simp [int_ge] >> strip_tac >>
  drule_all seq_extract_cut >>
  `&(Num n) = n` by simp [INT_OF_NUM] >>
  `Num n <= LENGTH s` by intLib.ARITH_TAC >>
  simp []
QED

Theorem seq_decompose_rev:
  0 <= n /\ (&(LENGTH (s : 'a list)) : int) >= n ==>
    let m = &(LENGTH s) - n in
    let p = smt_seq_extract s 0 m in
    let q = smt_seq_extract s m n in
      s = p ++ q /\ (&(LENGTH q) : int) = n
Proof
  simp [int_ge] >> strip_tac >>
  qabbrev_tac `m = &(LENGTH s) - n` >>
  `0 <= m /\ m <= &(LENGTH s) /\ &(LENGTH s) - m = n`
    by (simp [Abbr `m`] >> intLib.ARITH_TAC) >>
  drule_all seq_extract_cut >> simp [] >> strip_tac >>
  `&(Num n) = n /\ &(Num m) = m` by simp [INT_OF_NUM] >>
  `LENGTH s - Num m = Num n` by intLib.ARITH_TAC >>
  simp [LENGTH_DROP]
QED

Theorem str_decompose:
  0 <= n /\ smtstr_len s >= n ==>
    let p = smtstr_substr s 0 n in
    let q = smtstr_substr s n (smtstr_len s - n) in
      s = smtstr_concat p q /\ smtstr_len p = n
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract] >>
  metis_tac [SIMP_RULE bool_ss [LET_THM] seq_decompose]
QED

Theorem str_decompose_rev:
  0 <= n /\ smtstr_len s >= n ==>
    let m = smtstr_len s - n in
    let p = smtstr_substr s 0 m in
    let q = smtstr_substr s m n in
      s = smtstr_concat p q /\ smtstr_len q = n
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract] >>
  metis_tac [SIMP_RULE bool_ss [LET_THM] seq_decompose_rev]
QED

Theorem seq_prefix_cut[local]:
  (t : 'a list) ++ tx = s ++ sx /\ LENGTH s <= LENGTH t ==>
    t = s ++ DROP (LENGTH s) t
Proof
  strip_tac >>
  `TAKE (LENGTH s) (t ++ tx) = TAKE (LENGTH s) t`
    by simp [listTheory.TAKE_APPEND1] >>
  `TAKE (LENGTH s) (s ++ sx) = s` by simp [TAKE_LENGTH_APPEND] >>
  metis_tac [TAKE_DROP]
QED

Theorem seq_suffix_cut[local]:
  tx ++ (t : 'a list) = sx ++ s /\ LENGTH s <= LENGTH t ==>
    t = TAKE (LENGTH t - LENGTH s) t ++ s
Proof
  strip_tac >>
  `REVERSE t ++ REVERSE tx = REVERSE s ++ REVERSE sx`
    by metis_tac [REVERSE_APPEND] >>
  `REVERSE t = REVERSE s ++ DROP (LENGTH s) (REVERSE t)`
    by metis_tac [seq_prefix_cut, LENGTH_REVERSE] >>
  pop_assum (mp_tac o AP_TERM ``REVERSE : 'a list -> 'a list``) >>
  simp [REVERSE_APPEND, DROP_REVERSE, BUTLASTN_TAKE_UNCOND] >>
  metis_tac [REVERSE_APPEND, REVERSE_REVERSE]
QED

Theorem seq_front_remainder[local]:
  LENGTH (s : 'a list) <= LENGTH (t : 'a list) ==>
    smt_seq_extract t (&(LENGTH s)) (&(LENGTH t) - &(LENGTH s)) =
    DROP (LENGTH s) t
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`&(LENGTH (s : 'a list))`,
                    `t : 'a list`] seq_extract_cut) >>
  simp [] >> metis_tac []
QED

Theorem seq_back_remainder[local]:
  LENGTH (s : 'a list) <= LENGTH (t : 'a list) ==>
    smt_seq_extract t 0 (&(LENGTH t) - &(LENGTH s)) =
    TAKE (LENGTH t - LENGTH s) t
Proof
  strip_tac >>
  `(&(LENGTH t) : int) - &(LENGTH s) = &(LENGTH t - LENGTH s)`
    by simp [INT_SUB] >>
  simp [] >>
  mp_tac (Q.SPECL [`&(LENGTH (t : 'a list) - LENGTH (s : 'a list))`,
                    `t : 'a list`] seq_extract_cut) >>
  simp [SUB_LESS_EQ]
QED

Theorem seq_prefix_remainder[local]:
  (t : 'a list) ++ tx = s ++ sx /\ LENGTH s < LENGTH t ==>
    let k = smt_seq_extract t (&(LENGTH s))
              (&(LENGTH t) - &(LENGTH s)) in
      t = s ++ k /\ k <> [] /\ (0 : int) < &(LENGTH k)
Proof
  simp [] >> strip_tac >>
  `LENGTH (s : 'a list) <= LENGTH (t : 'a list)` by decide_tac >>
  simp [seq_front_remainder, DROP_EQ_NIL] >>
  metis_tac [seq_prefix_cut]
QED

Theorem seq_suffix_remainder[local]:
  tx ++ (t : 'a list) = sx ++ s /\ LENGTH s < LENGTH t ==>
    let k = smt_seq_extract t 0 (&(LENGTH t) - &(LENGTH s)) in
      t = k ++ s /\ k <> [] /\ (0 : int) < &(LENGTH k)
Proof
  simp [] >> strip_tac >>
  `LENGTH s <= LENGTH t /\ 0 < LENGTH t - LENGTH s /\
   LENGTH t - LENGTH s <= LENGTH t` by decide_tac >>
  `LENGTH (TAKE (LENGTH t - LENGTH s) t) = LENGTH t - LENGTH s`
    by simp [] >>
  `0 < LENGTH (TAKE (LENGTH t - LENGTH s) t)` by simp [] >>
  `TAKE (LENGTH t - LENGTH s) t <> []` by
    metis_tac [LENGTH_EQ_0, NOT_ZERO] >>
  simp [seq_back_remainder] >>
  metis_tac [seq_suffix_cut]
QED

Theorem seq_cprop:
  (t : 'a list) ++ tx = s ++ sx /\ (&(LENGTH t) : int) >= &(LENGTH s) ==>
    t = s ++ (smt_seq_extract t (&(LENGTH s)) (&(LENGTH t) - (&(LENGTH s))))
Proof
  simp [int_ge] >> metis_tac [seq_prefix_cut, seq_front_remainder]
QED

Theorem seq_cprop_rev:
  tx ++ (t : 'a list) = sx ++ s /\ (&(LENGTH t) : int) >= &(LENGTH s) ==>
    t = (smt_seq_extract t 0 (&(LENGTH t) - (&(LENGTH s)))) ++ s
Proof
  simp [int_ge] >> metis_tac [seq_suffix_cut, seq_back_remainder]
QED

Theorem singleton_length_bound[local]:
  0 <= (x : int) /\ x <> 0 /\ y = 1 ==> x >= y
Proof
  simp [int_ge] >> intLib.ARITH_TAC
QED

Theorem seq_csplit:
  (t : 'a list) ++ tx = s ++ sx /\
  (&(LENGTH t) : int) <> 0 /\ (&(LENGTH s) : int) = 1 ==>
    t = s ++ (smt_seq_extract t 1 (&(LENGTH t) - 1))
Proof
  metis_tac [INT_POS, singleton_length_bound, seq_cprop]
QED

Theorem seq_csplit_rev:
  tx ++ (t : 'a list) = sx ++ s /\
  (&(LENGTH t) : int) <> 0 /\ (&(LENGTH s) : int) = 1 ==>
    t = (smt_seq_extract t 0 (&(LENGTH t) - 1)) ++ s
Proof
  metis_tac [INT_POS, singleton_length_bound, seq_cprop_rev]
QED

Theorem str_csplit:
  smtstr_concat t tx = smtstr_concat s sx /\
  smtstr_len t <> 0 /\ smtstr_len s = 1 ==>
    t = smtstr_concat s (smtstr_substr t 1 (smtstr_len t - 1))
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract, smtstr_rep_def] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_csplit]
QED

Theorem str_csplit_rev:
  smtstr_concat tx t = smtstr_concat sx s /\
  smtstr_len t <> 0 /\ smtstr_len s = 1 ==>
    t = smtstr_concat (smtstr_substr t 0 (smtstr_len t - 1)) s
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract, smtstr_rep_def] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_csplit_rev]
QED

Theorem seq_split:
  (t : 'a list) ++ tx = s ++ sx /\ (&(LENGTH t) : int) <> &(LENGTH s) ==>
    let k = if (&(LENGTH t) : int) >= &(LENGTH s) then
            smt_seq_extract t (&(LENGTH s)) (&(LENGTH t) - &(LENGTH s))
          else smt_seq_extract s (&(LENGTH t)) (&(LENGTH s) - &(LENGTH t)) in
      (t = s ++ k \/ s = t ++ k) /\ k <> [] /\ (&(LENGTH k) : int) > 0
Proof
  simp [int_ge, int_gt] >> strip_tac >>
  Cases_on `LENGTH (s : 'a list) <= LENGTH (t : 'a list)` >> simp []
  >- (`LENGTH (s : 'a list) < LENGTH (t : 'a list)` by decide_tac >>
      metis_tac [SIMP_RULE (srw_ss()) [] seq_prefix_remainder])
  >> `LENGTH (t : 'a list) < LENGTH (s : 'a list)` by decide_tac >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_prefix_remainder]
QED

Theorem seq_split_rev:
  tx ++ (t : 'a list) = sx ++ s /\ (&(LENGTH t) : int) <> &(LENGTH s) ==>
    let k = if (&(LENGTH t) : int) >= &(LENGTH s) then
            smt_seq_extract t 0 (&(LENGTH t) - &(LENGTH s))
          else smt_seq_extract s 0 (&(LENGTH s) - &(LENGTH t)) in
      (t = k ++ s \/ s = k ++ t) /\ k <> [] /\ (&(LENGTH k) : int) > 0
Proof
  simp [int_ge, int_gt] >> strip_tac >>
  Cases_on `LENGTH (s : 'a list) <= LENGTH (t : 'a list)` >> simp []
  >- (`LENGTH (s : 'a list) < LENGTH (t : 'a list)` by decide_tac >>
      metis_tac [SIMP_RULE (srw_ss()) [] seq_suffix_remainder])
  >> `LENGTH (t : 'a list) < LENGTH (s : 'a list)` by decide_tac >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_suffix_remainder]
QED

Theorem rep_cond[local]:
  smtstr_rep (if b then s else t) =
    if b then smtstr_rep s else smtstr_rep t
Proof
  Cases_on `b` >> simp []
QED

Theorem str_split:
  smtstr_concat t tx = smtstr_concat s sx /\ (smtstr_len t) <> smtstr_len s ==>
    let k = if smtstr_len t >= smtstr_len s then
            smtstr_substr t (smtstr_len s) (smtstr_len t - smtstr_len s)
          else smtstr_substr s (smtstr_len t) (smtstr_len s - smtstr_len t) in
      (t = smtstr_concat s k \/ s = smtstr_concat t k) /\
      k <> SmtStr [] /\ smtstr_len k > 0
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_cond, rep_extract, smtstr_rep_def, int_gt] >>
  metis_tac [SIMP_RULE (srw_ss()) [int_gt] seq_split]
QED

Theorem str_split_rev:
  smtstr_concat tx t = smtstr_concat sx s /\ (smtstr_len t) <> smtstr_len s ==>
    let k = if smtstr_len t >= smtstr_len s then
            smtstr_substr t 0 (smtstr_len t - smtstr_len s)
          else smtstr_substr s 0 (smtstr_len s - smtstr_len t) in
      (t = smtstr_concat k s \/ s = smtstr_concat k t) /\
      k <> SmtStr [] /\ smtstr_len k > 0
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_cond, rep_extract, smtstr_rep_def, int_gt] >>
  metis_tac [SIMP_RULE (srw_ss()) [int_gt] seq_split_rev]
QED

Theorem seq_lprop:
  (t : 'a list) ++ tx = s ++ sx /\ (&(LENGTH t) : int) > &(LENGTH s) ==>
    let k = if (&(LENGTH t) : int) >= &(LENGTH s) then
            smt_seq_extract t (&(LENGTH s)) (&(LENGTH t) - &(LENGTH s))
          else smt_seq_extract s (&(LENGTH t)) (&(LENGTH s) - &(LENGTH t)) in
      t = s ++ k /\ k <> [] /\ (&(LENGTH k) : int) > 0
Proof
  simp [int_ge, int_gt] >> strip_tac >>
  `LENGTH (s : 'a list) <= LENGTH (t : 'a list)` by decide_tac >> simp [] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_prefix_remainder]
QED

Theorem seq_lprop_rev:
  tx ++ (t : 'a list) = sx ++ s /\ (&(LENGTH t) : int) > &(LENGTH s) ==>
    let k = if (&(LENGTH t) : int) >= &(LENGTH s) then
            smt_seq_extract t 0 (&(LENGTH t) - &(LENGTH s))
          else smt_seq_extract s 0 (&(LENGTH s) - &(LENGTH t)) in
      t = k ++ s /\ k <> [] /\ (&(LENGTH k) : int) > 0
Proof
  simp [int_ge, int_gt] >> strip_tac >>
  `LENGTH (s : 'a list) <= LENGTH (t : 'a list)` by decide_tac >> simp [] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_suffix_remainder]
QED

Theorem str_lprop:
  smtstr_concat t tx = smtstr_concat s sx /\ (smtstr_len t) > smtstr_len s ==>
    let k = if smtstr_len t >= smtstr_len s then
            smtstr_substr t (smtstr_len s) (smtstr_len t - smtstr_len s)
          else smtstr_substr s (smtstr_len t) (smtstr_len s - smtstr_len t) in
      t = smtstr_concat s k /\
      k <> SmtStr [] /\ smtstr_len k > 0
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_cond, rep_extract, smtstr_rep_def, int_gt] >>
  metis_tac [SIMP_RULE (srw_ss()) [int_gt] seq_lprop]
QED

Theorem str_lprop_rev:
  smtstr_concat tx t = smtstr_concat sx s /\ (smtstr_len t) > smtstr_len s ==>
    let k = if smtstr_len t >= smtstr_len s then
            smtstr_substr t 0 (smtstr_len t - smtstr_len s)
          else smtstr_substr s 0 (smtstr_len s - smtstr_len t) in
      t = smtstr_concat k s /\
      k <> SmtStr [] /\ smtstr_len k > 0
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_cond, rep_extract, smtstr_rep_def, int_gt] >>
  metis_tac [SIMP_RULE (srw_ss()) [int_gt] seq_lprop_rev]
QED

Theorem str_cprop:
  smtstr_concat t tx = smtstr_concat s sx /\ (smtstr_len t) >= smtstr_len s ==>
    t = smtstr_concat s
      (smtstr_substr t (smtstr_len s) (smtstr_len t - smtstr_len s))
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract, smtstr_rep_def] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_cprop]
QED

Theorem str_cprop_rev:
  smtstr_concat tx t = smtstr_concat sx s /\ (smtstr_len t) >= smtstr_len s ==>
    t = smtstr_concat (smtstr_substr t 0 (smtstr_len t - (smtstr_len s))) s
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract, smtstr_rep_def] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_cprop_rev]
QED

Definition cpc_re_length_def:
  (cpc_re_length reglan_none = NONE) /\
  (cpc_re_length reglan_all = NONE) /\
  (cpc_re_length reglan_allchar = SOME 1) /\
  (cpc_re_length (reglan_to_re s) = SOME (LENGTH (smtstr_rep s))) /\
  (cpc_re_length (reglan_range lo hi) = SOME 1) /\
  (cpc_re_length (reglan_concat r s) =
    case (cpc_re_length r, cpc_re_length s) of
      (SOME m, SOME n) => SOME (m + n)
    | _ => NONE) /\
  (cpc_re_length (reglan_union r s) =
    if r = reglan_none then cpc_re_length s
    else if s = reglan_none then cpc_re_length r
    else if cpc_re_length r = cpc_re_length s then cpc_re_length r
    else NONE) /\
  (cpc_re_length (reglan_inter r s) =
    case (cpc_re_length r, cpc_re_length s) of
      (SOME m, SOME n) => if m = n then SOME m else NONE
    | (SOME m, NONE) => SOME m
    | (NONE, SOME n) => SOME n
    | _ => NONE) /\
  (cpc_re_length (reglan_diff r s) = cpc_re_length r) /\
  (cpc_re_length (reglan_comp r) = NONE) /\
  (cpc_re_length (reglan_star r) =
    if cpc_re_length r = SOME 0 then SOME 0 else NONE) /\
  (cpc_re_length (reglan_plus r) =
    if cpc_re_length r = SOME 0 then SOME 0 else NONE) /\
  (cpc_re_length (reglan_opt r) =
    if cpc_re_length r = SOME 0 then SOME 0 else NONE) /\
  (cpc_re_length (reglan_power r n) =
    if n = 0 then SOME 0 else OPTION_MAP ($* n) (cpc_re_length r)) /\
  (cpc_re_length (reglan_loop r lo hi) =
    if lo <> hi then NONE
    else if hi = 0 then SOME 0
    else OPTION_MAP ($* hi) (cpc_re_length r))
End

Theorem length_flat_fixed[local]:
  !ws. EVERY (\w. LENGTH w = n) ws ==>
       LENGTH (FLAT ws) = LENGTH ws * n
Proof
  Induct >> simp [MULT, MULT_SUC, ADD_COMM]
QED

Theorem repeat_fixed_length[local]:
  (!w. p w ==> LENGTH w = n) /\ reglan_repeat p k u ==>
  LENGTH u = k * n
Proof
  rw [reglan_repeat_def] >>
  irule length_flat_fixed >>
  fs [EVERY_MEM]
QED

Theorem star_zero_length[local]:
  (!w. p w ==> LENGTH w = 0) /\ reglan_kstar p u ==> LENGTH u = 0
Proof
  rw [reglan_kstar_def] >>
  Cases_on `ss` >> fs [] >>
  metis_tac [LENGTH_EQ_0]
QED

Theorem cpc_re_length_sound:
  !r n u. cpc_re_length r = SOME n /\ re_lang r u ==> LENGTH u = n
Proof
  Induct >>
  simp [cpc_re_length_def, re_lang_def, reglan_dot_def,
        reglan_loop_lang_bounds] >>
  rpt strip_tac >>
  TRY (BasicProvers.every_case_tac >> gvs [re_lang_def]) >>
  TRY (imp_res_tac star_zero_length >> gvs [LENGTH_EQ_0]) >>
  TRY (gvs [reglan_repeat_zero]) >>
  TRY (imp_res_tac repeat_fixed_length >> simp []) >>
  `j = n` by decide_tac >> fs []
QED

Theorem cpc_re_length_membership:
  cpc_re_length r = SOME n ==>
  smt_in_re s r ==> smtstr_len s = &n
Proof
  simp [smt_in_re_rep, smtstr_len_def] >>
  metis_tac [cpc_re_length_sound]
QED

Theorem cpc_re_inter:
  smt_in_re s r ==> smt_in_re s t ==> smt_in_re s (reglan_inter r t)
Proof
  simp [smt_in_re_rep, re_lang_def]
QED

Theorem cpc_re_concat:
  smt_in_re x r ==> smt_in_re y t ==>
  smt_in_re (smtstr_concat x y) (reglan_concat r t)
Proof
  simp [smt_in_re_concat] >>
  metis_tac []
QED

Theorem cpc_re_concat_empty:
  smt_in_re (SmtStr []) (reglan_to_re (SmtStr []))
Proof
  simp [smt_in_re_to_re]
QED

Theorem smtstr_len_substr_input_bound[local]:
  smtstr_len (smtstr_substr s i n) <= smtstr_len s
Proof
  rw [smtstr_len_substr, smtstr_len_def, MIN_DEF] >>
  simp []
QED

Theorem cpc_re_unfold_neg_concat:
  ~smt_in_re s (reglan_concat r t) ==>
  !i. i < 0 \/ smtstr_len s < i \/
      ~smt_in_re (smtstr_substr s 0 i) r \/
      ~smt_in_re (smtstr_substr s i (smtstr_len s - i)) t
Proof
  strip_tac >> gen_tac >> CCONTR_TAC >>
  fs [] >>
  `0 <= i /\ smtstr_len s >= i` by (fs [int_ge] >> intLib.ARITH_TAC) >>
  drule_all str_decompose >> simp [] >>
  metis_tac [cpc_re_concat]
QED

Theorem cpc_re_star_empty[local]:
  smt_in_re (SmtStr []) (reglan_star r)
Proof
  simp [smt_in_re_rep, re_lang_def, smtstr_rep_def, reglan_kstar_def] >>
  qexists_tac `[]` >> simp []
QED

Theorem cpc_re_star_cons[local]:
  smt_in_re a r /\ smt_in_re b (reglan_star r) ==>
  smt_in_re (smtstr_concat a b) (reglan_star r)
Proof
  simp [smt_in_re_rep, re_lang_def, smtstr_rep_concat, reglan_kstar_relaxed] >>
  rw [] >> qexists_tac `smtstr_rep a :: ss` >> simp []
QED

Theorem cpc_re_unfold_neg_star:
  ~smt_in_re s (reglan_star r) ==>
  s <> SmtStr [] /\
  !i. i <= 0 \/ smtstr_len s < i \/
      ~smt_in_re (smtstr_substr s 0 i) r \/
      ~smt_in_re (smtstr_substr s i (smtstr_len s - i)) (reglan_star r)
Proof
  strip_tac >> conj_tac
  >- metis_tac [cpc_re_star_empty] >>
  gen_tac >> CCONTR_TAC >> fs [] >>
  `0 <= i /\ smtstr_len s >= i` by (fs [int_ge] >> intLib.ARITH_TAC) >>
  drule_all str_decompose >> simp [] >>
  metis_tac [cpc_re_star_cons]
QED

Theorem cpc_re_unfold_neg_fixed:
  cpc_re_length r = SOME n ==>
  ~smt_in_re s (reglan_concat r t) ==>
  ~smt_in_re (smtstr_substr s 0 (&n)) r \/
  ~smt_in_re (smtstr_substr s (&n) (smtstr_len s - &n)) t
Proof
  strip_tac >> strip_tac >>
  CCONTR_TAC >> fs [] >>
  `smtstr_len (smtstr_substr s 0 (&n)) = &n` by
    metis_tac [cpc_re_length_membership] >>
  `&n <= smtstr_len s` by
    metis_tac [smtstr_len_substr_input_bound] >>
  `0 <= (&n : int) /\ smtstr_len s >= &n` by simp [int_ge] >>
  drule_all str_decompose >> simp [] >>
  metis_tac [cpc_re_concat]
QED

Theorem cpc_re_unfold_neg_fixed_rev:
  cpc_re_length r = SOME n ==>
  ~smt_in_re s (reglan_concat t r) ==>
  ~smt_in_re (smtstr_substr s (smtstr_len s - &n) (&n)) r \/
  ~smt_in_re (smtstr_substr s 0 (smtstr_len s - &n)) t
Proof
  strip_tac >> strip_tac >>
  CCONTR_TAC >> fs [] >>
  `smtstr_len (smtstr_substr s (smtstr_len s - &n) (&n)) = &n` by
    metis_tac [cpc_re_length_membership] >>
  `&n <= smtstr_len s` by
    metis_tac [smtstr_len_substr_input_bound] >>
  `0 <= (&n : int) /\ smtstr_len s >= &n` by simp [int_ge] >>
  drule_all str_decompose_rev >> simp [] >>
  metis_tac [cpc_re_concat]
QED

Theorem kstar_as_repeat[local]:
  reglan_kstar p u <=> ?k. reglan_repeat p k u
Proof
  simp [reglan_kstar_relaxed, reglan_repeat_def] >>
  metis_tac []
QED

Theorem star_singletons[local]:
  (!w. p w <=> ?c. q c /\ w = [c]) ==>
  (reglan_kstar p u <=> EVERY q u)
Proof
  strip_tac >>
  `p = (\w. ?c. q c /\ w = [c])` by simp [FUN_EQ_THM] >>
  simp [kstar_as_repeat, reglan_repeat_singletons]
QED

Theorem cpc_re_star_chars[local]:
  cpc_re_length r = SOME 1 ==>
  !u. re_lang (reglan_star r) u <=> EVERY (\c. re_lang r [c]) u
Proof
  strip_tac >> gen_tac >>
  PURE_REWRITE_TAC [re_lang_def] >>
  irule star_singletons >>
  simp [] >> metis_tac [cpc_re_length_sound, LENGTH_EQ_1]
QED

Theorem cpc_re_concat_star_char:
  cpc_re_length r = SOME 1 ==>
  (smt_in_re (smtstr_concat a b) (reglan_star r) <=>
   smt_in_re a (reglan_star r) /\ smt_in_re b (reglan_star r))
Proof
  simp [smt_in_re_rep, smtstr_rep_concat, cpc_re_star_chars]
QED

Definition cpc_sigma_size_def:
  cpc_sigma_size reglan_allchar = SOME (T, 1 : num) /\
  cpc_sigma_size (reglan_star r) =
    (if r = reglan_allchar then SOME (F, 0) else NONE) /\
  cpc_sigma_size (reglan_concat r s) =
    (case (cpc_sigma_size r, cpc_sigma_size s) of
       (SOME (a, m), SOME (b, n)) => SOME (a /\ b, m + n)
     | _ => NONE) /\
  cpc_sigma_size _ = NONE
End

Definition cpc_sigma_word_def:
  cpc_sigma_word exact n (u : num list) <=>
    (if exact then LENGTH u = n else n <= LENGTH u) /\
    EVERY (\c. c <= 196607) u
End

Theorem cpc_sigma_concat[local]:
  reglan_dot (cpc_sigma_word a m) (cpc_sigma_word b n) u <=>
  cpc_sigma_word (a /\ b) (m + n) u
Proof
  simp [reglan_dot_def, cpc_sigma_word_def] >> eq_tac
  >- (strip_tac >> Cases_on `a` >> Cases_on `b` >> fs []) >>
  strip_tac >>
  qabbrev_tac `k = if b then LENGTH u - n else m` >>
  `m <= k /\ k <= LENGTH u` by
    (Cases_on `a` >> Cases_on `b` >> fs [Abbr `k`]) >>
  qexistsl [`TAKE k u`, `DROP k u`] >>
  simp [EVERY_TAKE, EVERY_DROP, LENGTH_DROP, TAKE_DROP] >>
  Cases_on `a` >> Cases_on `b` >> fs [Abbr `k`]
QED

Theorem sigma_allchar[local]:
  cpc_sigma_word T 1 = re_lang reglan_allchar
Proof
  PURE_REWRITE_TAC [FUN_EQ_THM, re_lang_def, cpc_sigma_word_def] >>
  gen_tac >> simp [LENGTH_EQ_1] >> rw [EQ_IMP_THM] >> fs []
QED

Theorem sigma_concat_language[local]:
  re_lang r = cpc_sigma_word a m /\ re_lang s = cpc_sigma_word b n ==>
  re_lang (reglan_concat r s) = cpc_sigma_word (a /\ b) (m + n)
Proof
  strip_tac >>
  PURE_REWRITE_TAC [FUN_EQ_THM, re_lang_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  asm_rewrite_tac [cpc_sigma_concat]
QED

Theorem cpc_sigma_size_sound[local]:
  !r exact n. cpc_sigma_size r = SOME (exact, n) ==>
  re_lang r = cpc_sigma_word exact n
Proof
  Induct >> simp [cpc_sigma_size_def] >> rpt strip_tac
  >- ACCEPT_TAC sigma_allchar
  >- (Cases_on `cpc_sigma_size r` >> fs [] >>
      rename1 `cpc_sigma_size r = SOME first` >> PairCases_on `first` >>
      Cases_on `cpc_sigma_size r'` >> fs [] >>
      rename1 `cpc_sigma_size r' = SOME second` >> PairCases_on `second` >>
      gvs [] >> irule sigma_concat_language >> simp []) >>
  simp [FUN_EQ_THM, re_lang_def, cpc_sigma_word_def, reglan_kstar_allchar]
QED

Theorem cpc_re_sigma:
  cpc_sigma_size r = SOME (exact, n) ==>
  (smt_in_re s r <=>
   if exact then smtstr_len s = &n else smtstr_len s >= &n)
Proof
  strip_tac >> drule cpc_sigma_size_sound >> strip_tac >>
  Cases_on `exact` >>
  simp [smt_in_re_rep, smtstr_len_def, cpc_sigma_word_def, int_ge]
QED

Theorem repeat_sigma[local]:
  !k. reglan_repeat (cpc_sigma_word T n) k = cpc_sigma_word T (k * n)
Proof
  Induct
  >- (simp [FUN_EQ_THM, reglan_repeat_zero, cpc_sigma_word_def,
            LENGTH_EQ_0] >> rw [EQ_IMP_THM] >> fs []) >>
  PURE_REWRITE_TAC [FUN_EQ_THM, reglan_repeat_suc] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  asm_rewrite_tac [cpc_sigma_concat, MULT, AND_CLAUSES] >>
  metis_tac [ADD_COMM]
QED

Theorem cpc_re_sigma_star:
  cpc_sigma_size r = SOME (T, n) ==> n <> 0 ==>
  (smt_in_re s (reglan_star r) <=>
   emod (smtstr_len s) (&n) = 0)
Proof
  strip_tac >> drule cpc_sigma_size_sound >> strip_tac >> strip_tac >>
  `0 < n` by simp [] >>
  asm_rewrite_tac [smt_in_re_rep, re_lang_def, ETA_AX,
                   kstar_as_repeat, repeat_sigma] >>
  simp [smtstr_len_def, cpc_sigma_word_def, EMOD_DEF,
        INT_MOD, MOD_EQ_0_DIVISOR]
QED

Theorem cpc_re_eq_elim:
  reglan_equiv r t <=> !s. smt_in_re s r <=> smt_in_re s t
Proof
  eq_tac >- metis_tac [smt_in_re_equiv] >>
  strip_tac >> simp [reglan_equiv_def] >> gen_tac >>
  Cases_on `EVERY (\c. c <= 196607) u`
  >- (first_x_assum (qspec_then `SmtStr u` mp_tac) >>
      simp [smt_in_re_rep, smtstr_rep_def]) >>
  metis_tac [re_lang_wf]
QED

Theorem cpc_re_inter_inclusion:
  (!u. re_lang r u ==> re_lang t u) ==>
  reglan_equiv (reglan_inter r (reglan_comp t)) reglan_none
Proof
  simp [reglan_equiv_def, re_lang_def] >> metis_tac []
QED

Theorem cpc_re_union_inclusion:
  (!u. re_lang t u ==> re_lang r u) ==>
  reglan_equiv (reglan_union r (reglan_comp t)) (reglan_star reglan_allchar)
Proof
  simp [reglan_equiv_def, re_lang_def, reglan_kstar_allchar] >>
  metis_tac [re_lang_wf]
QED

(* Integer bounds used by the CPC length approximation rules. *)
Theorem seq_length_lower:
  0 <= (&(LENGTH (s : 'a list)) : int)
Proof
  simp []
QED

Theorem seq_length_append:
  (&(LENGTH ((s : 'a list) ++ t)) : int) = &(LENGTH s) + &(LENGTH t)
Proof
  simp [INT_ADD]
QED

Theorem seq_length_cons:
  (&(LENGTH ((h : 'a)::t)) : int) = 1 + &(LENGTH t)
Proof
  simp [ADD1, INT_ADD, ADD_COMM]
QED

Theorem seq_length_nil:
  (&(LENGTH ([] : 'a list)) : int) = 0
Proof
  simp []
QED

Theorem seq_extract_len_take[local]:
  &(LENGTH (smt_seq_extract (s : 'a list) i n)) =
    if 0 <= i /\ 0 <= n /\ i <= &(LENGTH s) then
      if n <= &(LENGTH s) - i then n else &(LENGTH s) - i
    else (0 : int)
Proof
  rw [smt_seq_extract_def, LENGTH_TAKE_EQ, LENGTH_DROP] >>
  fs [MIN_DEF, GSYM INT_ADD, INT_OF_NUM, INT_SUB] >>
  intLib.ARITH_TAC
QED

Theorem seq_extract_len_count_lower:
  0 <= i /\ i + n <= &(LENGTH (s : 'a list)) ==>
  n <= &(LENGTH (smt_seq_extract s i n))
Proof
  rw [seq_extract_len_take] >> intLib.ARITH_TAC
QED

Theorem seq_extract_len_count_upper:
  0 <= n ==> &(LENGTH (smt_seq_extract (s : 'a list) i n)) <= n
Proof
  rw [seq_extract_len_take] >> intLib.ARITH_TAC
QED

Theorem seq_extract_len_source_upper:
  &(LENGTH (smt_seq_extract (s : 'a list) i n)) <= (&(LENGTH s) : int)
Proof
  rw [smt_seq_extract_def] >>
  simp [LENGTH_TAKE_EQ, LENGTH_DROP, MIN_DEF] >>
  decide_tac
QED

Theorem seq_extract_len_remaining_lower:
  0 <= i /\ &(LENGTH (s : 'a list)) <= i + n ==>
  &(LENGTH s) - i <= &(LENGTH (smt_seq_extract s i n))
Proof
  rw [seq_extract_len_take] >> intLib.ARITH_TAC
QED

Theorem seq_extract_len_remaining_upper:
  i <= &(LENGTH (s : 'a list)) ==>
  &(LENGTH (smt_seq_extract s i n)) <= &(LENGTH s) - i
Proof
  rw [seq_extract_len_take] >> intLib.ARITH_TAC
QED

Theorem str_extract_len_count_lower:
  0 <= i /\ i + n <= smtstr_len s ==> n <= smtstr_len (smtstr_substr s i n)
Proof
  simp [smtstr_len_def, rep_extract, seq_extract_len_count_lower]
QED

Theorem str_extract_len_count_upper:
  0 <= n ==> smtstr_len (smtstr_substr s i n) <= n
Proof
  simp [smtstr_len_def, rep_extract, seq_extract_len_count_upper]
QED

Theorem str_extract_len_source_upper:
  smtstr_len (smtstr_substr s i n) <= smtstr_len s
Proof
  simp [smtstr_len_def, rep_extract, seq_extract_len_source_upper]
QED

Theorem str_extract_len_remaining_lower:
  0 <= i /\ smtstr_len s <= i + n ==>
  smtstr_len s - i <= smtstr_len (smtstr_substr s i n)
Proof
  simp [smtstr_len_def, rep_extract, seq_extract_len_remaining_lower]
QED

Theorem str_extract_len_remaining_upper:
  i <= smtstr_len s ==> smtstr_len (smtstr_substr s i n) <= smtstr_len s - i
Proof
  simp [smtstr_len_def, rep_extract, seq_extract_len_remaining_upper]
QED

Theorem seq_indexof_aux_bound[local]:
  !s i k. smt_seq_indexof_aux (t : 'a list) i s = SOME k ==>
    k + LENGTH t <= i + LENGTH s
Proof
  Induct >> rw [smt_seq_indexof_aux_def] >>
  imp_res_tac IS_PREFIX_LENGTH >>
  res_tac >> fs []
QED

Theorem seq_indexof_lower:
  -1 <= smt_seq_indexof (s : 'a list) t i
Proof
  rw [smt_seq_indexof_def] >> BasicProvers.every_case_tac >> simp []
QED

Theorem seq_indexof_remaining_upper:
  (&(LENGTH (t : 'a list)) : int) <= &(LENGTH s) ==>
  smt_seq_indexof s t i <= &(LENGTH s) - &(LENGTH t)
Proof
  rw [smt_seq_indexof_def] >>
  BasicProvers.every_case_tac >> fs [] >>
  imp_res_tac seq_indexof_aux_bound >>
  fs [LENGTH_DROP, INT_SUB]
QED

Theorem seq_indexof_source_upper:
  smt_seq_indexof (s : 'a list) t i <= &(LENGTH s)
Proof
  rw [smt_seq_indexof_def] >>
  BasicProvers.every_case_tac >> fs [] >>
  imp_res_tac seq_indexof_aux_bound >>
  fs [LENGTH_DROP, INT_SUB]
QED

Theorem indexof_aux_bridge[local]:
  !s t i. smtstr_indexof_aux t i s = smt_seq_indexof_aux t i s
Proof
  Induct >> simp [smtstr_indexof_aux_def, smt_seq_indexof_aux_def]
QED

Theorem str_indexof_bridge[local]:
  smtstr_indexof s t i = smt_seq_indexof (smtstr_rep s) (smtstr_rep t) i
Proof
  simp [smtstr_indexof_def, smt_seq_indexof_def, indexof_aux_bridge]
QED

Theorem str_indexof_lower:
  -1 <= smtstr_indexof s t i
Proof
  simp [str_indexof_bridge, seq_indexof_lower]
QED

Theorem str_indexof_source_upper:
  smtstr_indexof s t i <= smtstr_len s
Proof
  simp [str_indexof_bridge, smtstr_len_def, seq_indexof_source_upper]
QED

Theorem str_indexof_remaining_upper:
  smtstr_len t <= smtstr_len s ==>
  smtstr_indexof s t i <= smtstr_len s - smtstr_len t
Proof
  simp [str_indexof_bridge, smtstr_len_def, seq_indexof_remaining_upper]
QED

Theorem rep_replace_bridge[local]:
  smtstr_rep (smtstr_replace s t r) =
    smt_seq_replace (smtstr_rep s) (smtstr_rep t) (smtstr_rep r)
Proof
  simp [smt_seq_replace_def, smt_seq_replace_raw_def,
        smtstr_replace_raw_def, indexof_aux_bridge]
QED

Theorem seq_replace_len_hit[local]:
  smt_seq_indexof_aux (t : 'a list) 0 s = SOME k ==>
  &(LENGTH (smt_seq_replace s t r)) =
    &(LENGTH s) - &(LENGTH t) + (&(LENGTH r) : int)
Proof
  strip_tac >> imp_res_tac seq_indexof_aux_bound >>
  fs [smt_seq_replace_def, smt_seq_replace_raw_def, LENGTH_TAKE_EQ,
      LENGTH_DROP, MIN_DEF, INT_ADD, INT_SUB] >>
  decide_tac
QED

Theorem seq_replace_len_source_lower:
  ((&(LENGTH (t : 'a list)) : int) <= &(LENGTH r) \/
   (&(LENGTH s) : int) <= &(LENGTH r)) ==>
  (&(LENGTH s) : int) <= &(LENGTH (smt_seq_replace s t r))
Proof
  Cases_on `smt_seq_indexof_aux (t : 'a list) 0 s` >>
  simp [smt_seq_replace_def, smt_seq_replace_raw_def] >>
  imp_res_tac seq_indexof_aux_bound >>
  fs [LENGTH_TAKE_EQ, LENGTH_DROP, MIN_DEF] >>
  decide_tac
QED

Theorem seq_replace_len_source_upper:
  (&(LENGTH (r : 'a list)) : int) <= &(LENGTH t) ==>
  (&(LENGTH (smt_seq_replace s t r)) : int) <= &(LENGTH s)
Proof
  Cases_on `smt_seq_indexof_aux (t : 'a list) 0 s` >>
  simp [smt_seq_replace_def, smt_seq_replace_raw_def] >>
  imp_res_tac seq_indexof_aux_bound >>
  fs [LENGTH_TAKE_EQ, LENGTH_DROP, MIN_DEF] >>
  decide_tac
QED

Theorem seq_replace_len_sum_upper:
  (&(LENGTH (smt_seq_replace (s : 'a list) t r)) : int) <=
    &(LENGTH s) + &(LENGTH r)
Proof
  Cases_on `smt_seq_indexof_aux (t : 'a list) 0 s`
  >- simp [smt_seq_replace_def, smt_seq_replace_raw_def, INT_ADD] >>
  drule seq_replace_len_hit >> disch_then (fn th => rw [th]) >>
  simp [INT_LE_SUB_RADD, INT_ADD]
QED

Theorem seq_replace_len_diff_lower:
  &(LENGTH (s : 'a list)) - &(LENGTH t) <=
  (&(LENGTH (smt_seq_replace s t r)) : int)
Proof
  Cases_on `smt_seq_indexof_aux (t : 'a list) 0 s`
  >- simp [smt_seq_replace_def, smt_seq_replace_raw_def,
           INT_LE_SUB_RADD, INT_ADD] >>
  drule seq_replace_len_hit >> disch_then (fn th => rw [th]) >>
  simp []
QED

Theorem str_replace_len_source_lower:
  (smtstr_len t <= smtstr_len r \/ smtstr_len s <= smtstr_len r) ==>
  smtstr_len s <= smtstr_len (smtstr_replace s t r)
Proof
  REWRITE_TAC [smtstr_len_def, rep_replace_bridge] >>
  MATCH_ACCEPT_TAC seq_replace_len_source_lower
QED

Theorem str_replace_len_source_upper:
  smtstr_len r <= smtstr_len t ==>
  smtstr_len (smtstr_replace s t r) <= smtstr_len s
Proof
  REWRITE_TAC [smtstr_len_def, rep_replace_bridge] >>
  MATCH_ACCEPT_TAC seq_replace_len_source_upper
QED

Theorem str_replace_len_sum_upper:
  smtstr_len (smtstr_replace s t r) <= smtstr_len s + smtstr_len r
Proof
  REWRITE_TAC [smtstr_len_def, rep_replace_bridge] >>
  MATCH_ACCEPT_TAC seq_replace_len_sum_upper
QED

Theorem str_replace_len_diff_lower:
  smtstr_len s - smtstr_len t <= smtstr_len (smtstr_replace s t r)
Proof
  REWRITE_TAC [smtstr_len_def, rep_replace_bridge] >>
  MATCH_ACCEPT_TAC seq_replace_len_diff_lower
QED

Theorem str_from_int_len_positive_upper:
  0 < n ==> smtstr_len (smtstr_from_int n) <= n
Proof
  strip_tac >>
  `0 <= n /\ Num n <> 0` by intLib.ARITH_TAC >>
  `LOG 10 (Num n) < Num n` by
    (mp_tac (Q.INST [`b` |-> `10`, `x` |-> `Num n`] X_LT_EXP_X) >>
     simp [logrootTheory.LT_EXP_LOG]) >>
  `LOG 10 (Num n) + 1 <= Num n` by decide_tac >>
  `(&(Num n) : int) = n` by simp [] >>
  `(&(LOG 10 (Num n) + 1) : int) <= &(Num n)` by simp [] >>
  pop_assum (mp_tac o SUBS [Q.ASSUME `(&(Num n) : int) = n`]) >>
  simp [smtstr_from_int_ascii, smtstr_len_def, smtstr_rep_def,
        ASCIInumbersTheory.LENGTH_num_to_dec_string, INT_ADD]
QED

Theorem str_from_int_len_upper:
  0 <= n ==> smtstr_len (smtstr_from_int n) <= n + 1
Proof
  Cases_on `n = 0`
  >- simp [smtstr_from_int_ascii, smtstr_len_def,
           ASCIInumbersTheory.LENGTH_num_to_dec_string] >>
  strip_tac >>
  `0 < n` by intLib.ARITH_TAC >>
  imp_res_tac str_from_int_len_positive_upper >>
  intLib.ARITH_TAC
QED

Theorem str_from_int_len_lower:
  0 <= n ==> 1 <= smtstr_len (smtstr_from_int n)
Proof
  strip_tac >> imp_res_tac smtstr_from_int_nonempty >>
  fs [GSYM smtstr_len_eq_zero] >>
  mp_tac (Q.INST [`s` |-> `smtstr_from_int n`] smtstr_len_nonnegative) >>
  intLib.ARITH_TAC
QED

Theorem str_to_int_lower:
  -1 <= smtstr_to_int s
Proof
  rw [smtstr_to_int_def] >> intLib.ARITH_TAC
QED

Definition cpc_count_def:
  cpc_count x (s : 'a list) = (&(LENGTH (FILTER ($= x) s)) : int)
End

Theorem cpc_count_nonnegative:
  0 <= cpc_count x s
Proof
  simp [cpc_count_def]
QED

Theorem cpc_count_nil:
  cpc_count x [] = 0
Proof
  simp [cpc_count_def]
QED

Theorem cpc_count_cons:
  cpc_count x (y::s) = (if x = y then 1 else 0) + cpc_count x s
Proof
  rw [cpc_count_def] >> simp [ADD1, INT_ADD]
QED

Theorem cpc_count_append:
  cpc_count x (s ++ t) = cpc_count x s + cpc_count x t
Proof
  simp [cpc_count_def, FILTER_APPEND, INT_ADD]
QED

Theorem cpc_count_take_drop[local]:
  cpc_count x (TAKE n s) + cpc_count x (DROP n s) = cpc_count x s
Proof
  simp [GSYM cpc_count_append]
QED

Theorem cpc_count_take_upper[local]:
  cpc_count x (TAKE i s) <= cpc_count x s
Proof
  mp_tac (Q.INST [`s` |-> `DROP i s`] cpc_count_nonnegative) >>
  mp_tac (Q.INST [`n` |-> `i`] cpc_count_take_drop) >>
  intLib.ARITH_TAC
QED

Theorem cpc_count_drop_upper[local]:
  cpc_count x (DROP i s) <= cpc_count x s
Proof
  mp_tac (Q.INST [`s` |-> `TAKE i s`] cpc_count_nonnegative) >>
  mp_tac (Q.INST [`n` |-> `i`] cpc_count_take_drop) >>
  intLib.ARITH_TAC
QED

Theorem cpc_count_extract_upper:
  cpc_count x (smt_seq_extract s i n) <= cpc_count x s
Proof
  rw [smt_seq_extract_def] >>
  simp [cpc_count_nil, cpc_count_nonnegative] >>
  irule INT_LE_TRANS >>
  qexists `cpc_count x (DROP (Num i) s)` >>
  simp [cpc_count_take_upper, cpc_count_drop_upper]
QED

Theorem cpc_count_replace_upper:
  cpc_count x (smt_seq_replace s t r) <= cpc_count x s + cpc_count x r
Proof
  Cases_on `smt_seq_indexof_aux t 0 s` >>
  simp [smt_seq_replace_def, smt_seq_replace_raw_def, cpc_count_append]
  >- (mp_tac (Q.INST [`s` |-> `r`] cpc_count_nonnegative) >>
      intLib.ARITH_TAC) >>
  rename1 `smt_seq_indexof_aux t 0 s = SOME i` >>
  `DROP (i + LENGTH t) s = DROP (LENGTH t) (DROP i s)` by
    simp [DROP_DROP_T, ADD_COMM] >>
  `cpc_count x (DROP (i + LENGTH t) s) <= cpc_count x (DROP i s)` by
    asm_rewrite_tac [cpc_count_drop_upper] >>
  mp_tac (Q.INST [`n` |-> `i`] cpc_count_take_drop) >>
  intLib.ARITH_TAC
QED

Theorem cpc_count_factor[local]:
  cpc_count x t <= cpc_count x (pre ++ (t ++ post))
Proof
  REWRITE_TAC [cpc_count_append] >>
  `0 <= cpc_count x pre /\ 0 <= cpc_count x post` by
    simp [cpc_count_nonnegative] >>
  intLib.ARITH_TAC
QED

Theorem cpc_count_contains:
  !x. IS_SUBLIST s t ==> cpc_count x t <= cpc_count x s
Proof
  metis_tac [IS_SUBLIST_APPEND, cpc_count_factor]
QED

Theorem cpc_str_count_append:
  cpc_count x (smtstr_rep (smtstr_concat s t)) =
  cpc_count x (smtstr_rep s) + cpc_count x (smtstr_rep t)
Proof
  simp [cpc_count_append]
QED

Theorem cpc_str_count_extract_upper:
  cpc_count x (smtstr_rep (smtstr_substr s i n)) <= cpc_count x (smtstr_rep s)
Proof
  REWRITE_TAC [rep_extract] >> MATCH_ACCEPT_TAC cpc_count_extract_upper
QED

Theorem cpc_str_count_replace_upper:
  cpc_count x (smtstr_rep (smtstr_replace s t r)) <=
  cpc_count x (smtstr_rep s) + cpc_count x (smtstr_rep r)
Proof
  REWRITE_TAC [rep_replace_bridge] >> MATCH_ACCEPT_TAC cpc_count_replace_upper
QED

Theorem cpc_str_count_contains:
  !x. smtstr_contains s t ==> cpc_count x (smtstr_rep t) <=
                             cpc_count x (smtstr_rep s)
Proof
  simp [smtstr_contains_def, cpc_count_contains]
QED

(* In the Eo overlap test an empty suffix is never a candidate. *)
Definition cpc_no_overlap_def:
  (cpc_no_overlap ([] : 'a list) d <=> T) /\
  (cpc_no_overlap (h::c) d <=>
    ~IS_PREFIX (h::c) d /\ ~IS_PREFIX d (h::c) /\ cpc_no_overlap c d)
End

Theorem cpc_all_lt_suc[local]:
  (!i. i < SUC n ==> P i) <=> P 0 /\ (!i. i < n ==> P (SUC i))
Proof
  metis_tac [num_CASES, LESS_MONO_EQ, SUC_POS]
QED

Theorem cpc_no_overlap_iff:
  !c d. cpc_no_overlap c d <=>
    !i. i < LENGTH (c : 'a list) ==>
      ~IS_PREFIX (DROP i c) d /\ ~IS_PREFIX d (DROP i c)
Proof
  Induct >> simp [cpc_no_overlap_def, cpc_all_lt_suc, CONJ_ASSOC]
QED

Theorem cpc_no_overlap_suffix[local]:
  !p c d. cpc_no_overlap (p ++ (c : 'a list)) d ==> cpc_no_overlap c d
Proof
  Induct >> simp [cpc_no_overlap_def]
QED

Theorem cpc_no_overlap_empty[local]:
  cpc_no_overlap (c : 'a list) [] <=> c = []
Proof
  Cases_on `c` >> simp [cpc_no_overlap_def, IS_PREFIX]
QED

Theorem cpc_no_overlap_prefix[local]:
  c <> [] /\ cpc_no_overlap c d ==> ~IS_PREFIX ((c : 'a list) ++ s) (d ++ t)
Proof
  strip_tac >>
  `~IS_PREFIX c d /\ ~IS_PREFIX d c` by
    (Cases_on `c` >> fs [cpc_no_overlap_def]) >>
  metis_tac [IS_PREFIX_APPEND1, IS_PREFIX_APPEND2]
QED

Theorem cpc_no_overlap_prefix_split[local]:
  cpc_no_overlap d c /\ IS_PREFIX ((t : 'a list) ++ (c ++ s)) d ==>
  IS_PREFIX t d
Proof
  strip_tac >>
  spose_not_then assume_tac >>
  `IS_PREFIX d t` by metis_tac [IS_PREFIX_APPEND2] >>
  `?u. d = t ++ u` by metis_tac [IS_PREFIX_APPEND] >>
  pop_assum SUBST_ALL_TAC >>
  `cpc_no_overlap u c` by metis_tac [cpc_no_overlap_suffix] >>
  `IS_PREFIX (c ++ s) u` by fs [GSYM APPEND_ASSOC] >>
  `IS_PREFIX c u \/ IS_PREFIX u c` by metis_tac [IS_PREFIX_APPEND2] >>
  Cases_on `u` >> fs [cpc_no_overlap_def]
QED

Theorem overlap_sublist_cons[local]:
  IS_SUBLIST ((h : 'a)::s) d <=> IS_PREFIX (h::s) d \/ IS_SUBLIST s d
Proof
  Cases_on `d` >> simp [IS_PREFIX, IS_SUBLIST]
QED

Theorem seq_overlap_contains_front[local]:
  !c s d t. cpc_no_overlap c d ==>
    (IS_SUBLIST ((c : 'a list) ++ s) (d ++ t) <=> IS_SUBLIST s (d ++ t))
Proof
  Induct >> simp [] >>
  rpt gen_tac >> strip_tac >>
  `~IS_PREFIX ((h::c) ++ s) (d ++ t)` by
    metis_tac [cpc_no_overlap_prefix, NOT_CONS_NIL] >>
  fs [cpc_no_overlap_def, overlap_sublist_cons]
QED

Theorem seq_overlap_contains_back[local]:
  cpc_no_overlap (REVERSE c) (REVERSE d) ==>
  (IS_SUBLIST ((s : 'a list) ++ c) (t ++ d) <=> IS_SUBLIST s (t ++ d))
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`REVERSE c`, `REVERSE s`, `REVERSE d`, `REVERSE t`]
    seq_overlap_contains_front) >>
  asm_rewrite_tac [GSYM REVERSE_APPEND, IS_SUBLIST_REVERSE]
QED

Theorem seq_contained_prefix_split[local]:
  !t c s d. cpc_no_overlap d c ==>
    (IS_SUBLIST ((t : 'a list) ++ (c ++ s)) d <=>
     IS_SUBLIST t d \/ IS_SUBLIST (c ++ s) d)
Proof
  Induct >- (Cases_on `d` >> simp [IS_SUBLIST]) >>
  simp [] >> rpt gen_tac >> strip_tac >>
  `IS_PREFIX ((h::t) ++ (c ++ s)) d <=> IS_PREFIX (h::t) d` by
    metis_tac [cpc_no_overlap_prefix_split, IS_PREFIX_APPEND, APPEND_ASSOC] >>
  fs [overlap_sublist_cons] >> metis_tac []
QED

Theorem seq_overlap_split_contains:
  cpc_no_overlap c d /\ cpc_no_overlap d c ==>
  (IS_SUBLIST (((t : 'a list) ++ c) ++ s) d <=>
   IS_SUBLIST t d \/ IS_SUBLIST s d)
Proof
  strip_tac >>
  `IS_SUBLIST (c ++ s) d <=> IS_SUBLIST s d` by
    (mp_tac (Q.SPECL [`c`, `s`, `d`, `[]`] seq_overlap_contains_front) >>
     ASM_REWRITE_TAC [APPEND_NIL]) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  ASM_SIMP_TAC bool_ss [seq_contained_prefix_split]
QED

Theorem seq_overlap_endpoints_contains:
  cpc_no_overlap c1 d1 /\ cpc_no_overlap (REVERSE c2) (REVERSE d2) ==>
  (IS_SUBLIST (((c1 : 'a list) ++ s) ++ c2) ((d1 ++ t) ++ d2) <=>
   IS_SUBLIST s ((d1 ++ t) ++ d2))
Proof
  strip_tac >>
  `IS_SUBLIST (s ++ c2) ((d1 ++ t) ++ d2) <=>
   IS_SUBLIST s ((d1 ++ t) ++ d2)` by
    metis_tac [seq_overlap_contains_back] >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM APPEND_ASSOC]) >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
  ASM_SIMP_TAC bool_ss [seq_overlap_contains_front]
QED

Theorem seq_overlap_prefix_back[local]:
  cpc_no_overlap (REVERSE c) (REVERSE d) ==>
    (IS_PREFIX ((s : 'a list) ++ c) (t ++ d) <=> IS_PREFIX s (t ++ d))
Proof
  strip_tac >> EQ_TAC
  >- (strip_tac >> spose_not_then assume_tac >>
      `IS_PREFIX (t ++ d) s` by metis_tac [IS_PREFIX_APPEND2] >>
      `?u. t ++ d = s ++ u` by metis_tac [IS_PREFIX_APPEND] >>
      `u <> []` by metis_tac [APPEND_NIL, IS_PREFIX_REFL] >>
      `?p. c = u ++ p` by metis_tac [IS_PREFIX_APPEND, IS_PREFIX_APPENDS] >>
      `cpc_no_overlap (REVERSE u) (REVERSE d)` by
        metis_tac [REVERSE_APPEND, cpc_no_overlap_suffix] >>
      `IS_PREFIX (REVERSE d ++ REVERSE t) (REVERSE u)` by
        metis_tac [REVERSE_APPEND, IS_PREFIX_APPEND3] >>
      `IS_PREFIX (REVERSE u) (REVERSE d) \/
       IS_PREFIX (REVERSE d) (REVERSE u)` by metis_tac [IS_PREFIX_APPEND2] >>
      Cases_on `REVERSE u` >> fs [cpc_no_overlap_def]) >>
  metis_tac [IS_PREFIX_APPEND, APPEND_ASSOC]
QED

Theorem cpc_seq_indexof_aux_none[local]:
  !s t n. smt_seq_indexof_aux (t : 'a list) n s = NONE <=> ~IS_SUBLIST s t
Proof
  Induct
  >- simp [smt_seq_indexof_aux_def, IS_SUBLIST_APPEND] >>
  Cases_on `t` >> simp [smt_seq_indexof_aux_def, IS_SUBLIST] >>
  metis_tac []
QED

Theorem seq_overlap_aux_back[local]:
  !s n c t d. cpc_no_overlap (REVERSE c) (REVERSE d) ==>
    smt_seq_indexof_aux ((t : 'a list) ++ d) n (s ++ c) =
    smt_seq_indexof_aux (t ++ d) n s
Proof
  Induct
  >- (rpt gen_tac >> strip_tac >>
      Cases_on `t ++ d = []`
      >- (`d = []` by fs [] >>
          fs [cpc_no_overlap_empty, smt_seq_indexof_aux_def]) >>
      `~IS_SUBLIST c (t ++ d)` by
        (mp_tac (Q.INST [`s` |-> `[]`] seq_overlap_contains_back) >>
         simp [IS_SUBLIST_APPEND]) >>
      simp [smt_seq_indexof_aux_def, cpc_seq_indexof_aux_none]) >>
  rpt gen_tac >> strip_tac >>
  `IS_PREFIX (h::(s ++ c)) (t ++ d) <=> IS_PREFIX (h::s) (t ++ d)` by
    (mp_tac (Q.INST [`s` |-> `h::s`] seq_overlap_prefix_back) >> simp []) >>
  fs [smt_seq_indexof_aux_def]
QED

Theorem seq_overlap_aux_front[local]:
  !c s n t d. cpc_no_overlap c d ==>
    smt_seq_indexof_aux (d ++ t) n ((c : 'a list) ++ s) =
    smt_seq_indexof_aux (d ++ t) (LENGTH c + n) s
Proof
  Induct >> simp [] >>
  rpt gen_tac >> strip_tac >>
  `~IS_PREFIX ((h::c) ++ s) (d ++ t)` by
    metis_tac [cpc_no_overlap_prefix, NOT_CONS_NIL] >>
  fs [smt_seq_indexof_aux_def, cpc_no_overlap_def, ADD_CLAUSES]
QED

Theorem seq_overlap_aux_shift[local]:
  !s t n k. smt_seq_indexof_aux (t : 'a list) (n + k) s =
    OPTION_MAP ($+ k) (smt_seq_indexof_aux t n s)
Proof
  Induct
  >- rw [smt_seq_indexof_aux_def, ADD_COMM] >>
  rpt gen_tac >>
  simp [smt_seq_indexof_aux_def] >>
  Cases_on `IS_PREFIX (h::s) t`
  >- simp [ADD_COMM] >>
  first_x_assum (qspecl_then [`t`, `SUC n`, `k`] mp_tac) >>
  simp [ADD_CLAUSES]
QED

Theorem seq_overlap_endpoints_indexof:
  cpc_no_overlap (REVERSE c) (REVERSE d) ==>
  smt_seq_indexof ((s : 'a list) ++ c) (t ++ d) 0 =
  smt_seq_indexof s (t ++ d) 0
Proof
  simp [smt_seq_indexof_def, seq_overlap_aux_back]
QED

Theorem seq_overlap_endpoints_replace:
  cpc_no_overlap c1 d1 /\ cpc_no_overlap (REVERSE c2) (REVERSE d2) ==>
  smt_seq_replace (((c1 : 'a list) ++ s) ++ c2) ((d1 ++ t) ++ d2) r =
    (c1 ++ smt_seq_replace s ((d1 ++ t) ++ d2) r) ++ c2
Proof
  strip_tac >>
  qabbrev_tac `d = (d1 ++ t) ++ d2` >>
  `smt_seq_indexof_aux d 0 ((c1 ++ s) ++ c2) =
    smt_seq_indexof_aux d (LENGTH c1) (s ++ c2)` by
    (unabbrev_all_tac >>
     PURE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
     mp_tac (Q.SPECL [`c1`, `s ++ c2`, `0`, `t ++ d2`, `d1`]
       seq_overlap_aux_front) >>
     ASM_REWRITE_TAC [ADD_CLAUSES]) >>
  `smt_seq_indexof_aux d (LENGTH c1) (s ++ c2) =
    smt_seq_indexof_aux d (LENGTH c1) s` by
    (unabbrev_all_tac >>
     mp_tac (Q.SPECL [`s`, `LENGTH c1`, `c2`, `d1 ++ t`, `d2`]
       seq_overlap_aux_back) >>
     ASM_REWRITE_TAC []) >>
  `smt_seq_indexof_aux d (LENGTH c1) s =
    OPTION_MAP ($+ (LENGTH c1)) (smt_seq_indexof_aux d 0 s)` by
    (mp_tac (Q.SPECL [`s`, `d`, `0`, `LENGTH c1`] seq_overlap_aux_shift) >>
     simp []) >>
  Cases_on `smt_seq_indexof_aux d 0 s` >>
  fs [smt_seq_replace_def, smt_seq_replace_raw_def] >>
  rename1 `smt_seq_indexof_aux d 0 s = SOME k` >>
  `k + LENGTH d <= LENGTH s` by
    (mp_tac (Q.SPECL [`s`, `0`, `k`]
       (Q.INST [`t` |-> `d`] seq_indexof_aux_bound)) >> simp []) >>
  `TAKE (LENGTH c1 + k) ((c1 ++ s) ++ c2) = c1 ++ TAKE k s` by
    (`LENGTH c1 + k <= LENGTH (c1 ++ s) /\
      LENGTH c1 <= LENGTH c1 + k` by fs [] >>
     simp [TAKE_APPEND1, TAKE_APPEND2]) >>
  `DROP (LENGTH c1 + k + LENGTH d) ((c1 ++ s) ++ c2) =
    DROP (k + LENGTH d) s ++ c2` by
    (`LENGTH c1 + (k + LENGTH d) <= LENGTH (c1 ++ s)` by fs [] >>
     simp [GSYM ADD_ASSOC, DROP_APPEND1, DROP_APPEND2]) >>
  `k + LENGTH c1 = LENGTH c1 + k /\
    k + (LENGTH c1 + LENGTH d) = LENGTH c1 + k + LENGTH d` by decide_tac >>
  ASM_REWRITE_TAC [APPEND_ASSOC]
QED

Theorem str_overlap_split_contains:
  cpc_no_overlap (smtstr_rep c) (smtstr_rep d) /\
  cpc_no_overlap (smtstr_rep d) (smtstr_rep c) ==>
  (smtstr_contains (smtstr_concat (smtstr_concat t c) s) d <=>
   smtstr_contains t d \/ smtstr_contains s d)
Proof
  simp [smtstr_contains_def, seq_overlap_split_contains]
QED

Theorem str_overlap_endpoints_contains:
  cpc_no_overlap (smtstr_rep c1) (smtstr_rep d1) /\
  cpc_no_overlap (REVERSE (smtstr_rep c2)) (REVERSE (smtstr_rep d2)) ==>
  (smtstr_contains (smtstr_concat (smtstr_concat c1 s) c2)
     (smtstr_concat (smtstr_concat d1 t) d2) <=>
   smtstr_contains s (smtstr_concat (smtstr_concat d1 t) d2))
Proof
  simp [smtstr_contains_def, seq_overlap_endpoints_contains]
QED

Theorem str_overlap_endpoints_indexof:
  cpc_no_overlap (REVERSE (smtstr_rep c)) (REVERSE (smtstr_rep d)) ==>
  smtstr_indexof (smtstr_concat s c) (smtstr_concat t d) 0 =
  smtstr_indexof s (smtstr_concat t d) 0
Proof
  simp [str_indexof_bridge, seq_overlap_endpoints_indexof]
QED

Theorem str_overlap_endpoints_replace:
  cpc_no_overlap (smtstr_rep c1) (smtstr_rep d1) /\
  cpc_no_overlap (REVERSE (smtstr_rep c2)) (REVERSE (smtstr_rep d2)) ==>
  smtstr_replace (smtstr_concat (smtstr_concat c1 s) c2)
    (smtstr_concat (smtstr_concat d1 t) d2) r =
  smtstr_concat
    (smtstr_concat c1 (smtstr_replace s
      (smtstr_concat (smtstr_concat d1 t) d2) r)) c2
Proof
  strip_tac >>
  PURE_REWRITE_TAC
    [GSYM smtstr_rep_11, rep_replace_bridge, smtstr_rep_concat] >>
  MATCH_MP_TAC seq_overlap_endpoints_replace >> ASM_REWRITE_TAC []
QED
