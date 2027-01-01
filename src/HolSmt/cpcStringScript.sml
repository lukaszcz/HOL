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

Theorem seq_reduction_substr =
  GENL [``s : 'a list``, ``i : int``, ``n : int``]
    (CONJUNCT1 smt_seq_extract_reduction)

Theorem string_reduction_substr:
  !s i n.
    if i >= 0 /\ smtstr_len s > i /\ n > 0 then
      (s = smtstr_concat
        (smtstr_concat (smtstr_substr s 0 i) (smtstr_substr s i n))
        (smtstr_substr s (i + n) (smtstr_len s - (i + n)))) /\
      (smtstr_len (smtstr_substr s 0 i) = i) /\
      ((smtstr_len (smtstr_substr s (i + n) (smtstr_len s - (i + n))) =
        smtstr_len s - (i + n)) \/
       (smtstr_len (smtstr_substr s (i + n) (smtstr_len s - (i + n))) = 0)) /\
      smtstr_len (smtstr_substr s i n) <= n
    else
      smtstr_substr s i n = SmtStr []
Proof
  rpt gen_tac >>
  qspecl_then [`smtstr_rep s`, `i`, `n`] mp_tac seq_reduction_substr >>
  PURE_ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", rep_extract,
        smtstr_rep_concat, smtstr_rep_def]
QED

Theorem string_eager_to_code:
  !s. if smtstr_len s = 1 then
        smtstr_to_code s >= 0 /\ smtstr_to_code s < 196608
      else smtstr_to_code s = -1
Proof
  simp [INT_GE, smtstr_to_code_eager_reduction]
QED

Theorem string_eager_from_code:
  !n. if 0 <= n /\ n < 196608 then
        n = smtstr_to_code (smtstr_from_code n)
      else smtstr_from_code n = SmtStr []
Proof
  gen_tac >>
  Cases_on `0 <= n /\ n < 196608`
  >- (`~(n < 0) /\ Num n <= 196607` by intLib.ARITH_TAC >>
      simp [smtstr_from_code_def, smtstr_to_code_def, INT_OF_NUM]) >>
  `n < 0 \/ 196607 < Num n` by intLib.ARITH_TAC >>
  simp [smtstr_from_code_def]
QED

Theorem string_eager_to_int:
  !s. smtstr_to_int s >= -1
Proof
  rw [smtstr_to_int_def, INT_GE] >> intLib.ARITH_TAC
QED

Theorem extract_one[local]:
  0 <= i /\ i < &(LENGTH (s : 'a list)) ==>
  smt_seq_extract s i 1 = [EL (Num i) s]
Proof
  strip_tac >>
  `~(i < 0) /\ Num i < LENGTH s` by intLib.ARITH_TAC >>
  simp [smt_seq_extract_def, TAKE1_DROP]
QED

Theorem seq_reduction_rev:
  !s : 'a list.
    (&(LENGTH s) = (&(LENGTH (REVERSE s)) : int)) /\
    (!i. ~(i >= 0) \/ ~(i < &(LENGTH (REVERSE s))) \/
      smt_seq_extract (REVERSE s) i 1 =
        smt_seq_extract s (&(LENGTH s) - (i + 1)) 1)
Proof
  simp [INT_GE, GSYM IMP_DISJ_THM] >> rpt strip_tac >>
  `0 <= &(LENGTH s) - (i + 1) /\
    &(LENGTH s) - (i + 1) < &(LENGTH s) /\ Num i < LENGTH s /\
    Num (&(LENGTH s) - (i + 1)) = PRE (LENGTH s - Num i)`
    by intLib.ARITH_TAC >>
  simp [extract_one, EL_REVERSE]
QED

Theorem string_reduction_rev:
  !s.
    (smtstr_len s = smtstr_len (smtstr_rev s)) /\
    (!i. ~(i >= 0) \/ ~(i < smtstr_len (smtstr_rev s)) \/
      smtstr_substr (smtstr_rev s) i 1 =
        smtstr_substr s (smtstr_len s - (i + 1)) 1)
Proof
  gen_tac >> conj_tac >- simp [smtstr_len_rev] >>
  qspec_then `smtstr_rep s` mp_tac seq_reduction_rev >>
  PURE_ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", rep_extract, smtstr_rep_rev]
QED

Theorem extract_num[local]:
  smt_seq_extract (s : 'a list) (&i) (&n) = TAKE n (DROP i s)
Proof
  Cases_on `LENGTH s <= i` >>
  simp [smt_seq_extract_def, DROP_EQ_NIL] >>
  rw []
QED

Theorem string_reduction_nth:
  !s : 'a list. !i.
    i >= 0 /\ &(LENGTH s) > i ==>
      (s = (smt_seq_extract s 0 i ++ [smt_seq_nth s i]) ++
         smt_seq_extract s (i + 1) (&(LENGTH s) - (i + 1))) /\
      (&(LENGTH (smt_seq_extract s 0 i)) = i) /\
      (&(LENGTH (smt_seq_extract s (i + 1) (&(LENGTH s) - (i + 1)))) =
         &(LENGTH s) - (i + 1))
Proof
  simp [INT_GE, INT_GT] >> rpt strip_tac >>
  `Num i < LENGTH s /\ 0 <= i + 1 /\ i + 1 <= &(LENGTH s) /\
    i <= &(LENGTH s) /\ Num (i + 1) = Num i + 1` by intLib.ARITH_TAC >>
  mp_tac (Q.SPECL [`i`, `s`] seq_extract_cut) >>
  mp_tac (Q.SPECL [`i + 1`, `s`] seq_extract_cut) >>
  asm_rewrite_tac [] >> rpt strip_tac >>
  `TAKE (Num i) s ++ [EL (Num i) s] = TAKE (Num i + 1) s` by
    (ONCE_REWRITE_TAC [TAKE_SUM] >> simp []) >>
  simp [smt_seq_nth_def, LENGTH_DROP, LENGTH_TAKE_EQ] >>
  intLib.ARITH_TAC
QED

Theorem code_at[local]:
  0 <= i /\ i < smtstr_len s ==>
  smtstr_to_code (smtstr_substr s i 1) = &(EL (Num i) (smtstr_rep s))
Proof
  simp [smtstr_len_def, smtstr_to_code_def, rep_extract, extract_one]
QED

Theorem string_reduction_to_lower:
  !s.
    (smtstr_len s = smtstr_len (smtstr_to_lower s)) /\
    (!i. ~(i >= 0) \/ ~(i < smtstr_len (smtstr_to_lower s)) \/
      smtstr_to_code (smtstr_substr (smtstr_to_lower s) i 1) =
        if 65 <= smtstr_to_code (smtstr_substr s i 1) /\
           smtstr_to_code (smtstr_substr s i 1) <= 90
        then smtstr_to_code (smtstr_substr s i 1) + 32
        else smtstr_to_code (smtstr_substr s i 1))
Proof
  simp [smtstr_len_to_lower, INT_GE] >>
  rpt gen_tac >>
  Cases_on `0 <= i` >> simp [] >>
  Cases_on `i < smtstr_len s` >> simp [] >>
  `Num i < LENGTH (smtstr_rep s)`
    by (fs [smtstr_len_def] >> intLib.ARITH_TAC) >>
  simp [code_at, smtstr_len_to_lower, smtstr_rep_to_lower, EL_MAP,
        smtstr_lower_code_def, INT_ADD] >> rw []
QED

Theorem string_reduction_to_upper:
  !s.
    (smtstr_len s = smtstr_len (smtstr_to_upper s)) /\
    (!i. ~(i >= 0) \/ ~(i < smtstr_len (smtstr_to_upper s)) \/
      smtstr_to_code (smtstr_substr (smtstr_to_upper s) i 1) =
        if 97 <= smtstr_to_code (smtstr_substr s i 1) /\
           smtstr_to_code (smtstr_substr s i 1) <= 122
        then smtstr_to_code (smtstr_substr s i 1) + -32
        else smtstr_to_code (smtstr_substr s i 1))
Proof
  simp [smtstr_len_to_upper, INT_GE] >>
  rpt gen_tac >>
  Cases_on `0 <= i` >> simp [] >>
  Cases_on `i < smtstr_len s` >> simp [] >>
  `Num i < LENGTH (smtstr_rep s)`
    by (fs [smtstr_len_def] >> intLib.ARITH_TAC) >>
  simp [code_at, smtstr_len_to_upper, smtstr_rep_to_upper, EL_MAP,
        smtstr_upper_code_def] >>
  rw [] >> intLib.ARITH_TAC
QED

Theorem seq_sublist_position[local]:
  IS_SUBLIST (s : 'a list) t <=>
  ?i. i + LENGTH t <= LENGTH s /\ TAKE (LENGTH t) (DROP i s) = t
Proof
  REWRITE_TAC [IS_SUBLIST_APPEND] >> eq_tac >|
  [disch_then
     (Q.X_CHOOSE_THEN `p` (Q.X_CHOOSE_THEN `q` SUBST1_TAC)) >>
   qexists_tac `LENGTH p` >>
   PURE_REWRITE_TAC [DROP_LENGTH_APPEND, LENGTH_APPEND] >>
   conj_tac >| [decide_tac, simp [listTheory.TAKE_APPEND1]],
   disch_then (Q.X_CHOOSE_THEN `i` STRIP_ASSUME_TAC) >>
   qexistsl [`TAKE i s`, `DROP (i + LENGTH t) s`] >>
   `TAKE (i + LENGTH t) s = TAKE i s ++ t` by simp [TAKE_SUM] >>
   metis_tac [TAKE_DROP, APPEND_ASSOC]]
QED

Theorem seq_reduction_contains:
  !s t : 'a list.
    IS_SUBLIST s t =
      ~(!i. ~(i >= 0) \/ ~(i <= &(LENGTH s) - &(LENGTH t)) \/
        smt_seq_extract s i (&(LENGTH t)) <> t)
Proof
  simp [INT_GE, seq_sublist_position] >> rpt gen_tac >> eq_tac
  >- (strip_tac >> qexists_tac `&i` >> simp [extract_num] >>
      intLib.ARITH_TAC) >>
  strip_tac >>
  `&(Num i) = i` by simp [INT_OF_NUM] >>
  qexists_tac `Num i` >> conj_tac
  >- intLib.ARITH_TAC >>
  metis_tac [extract_num]
QED

Theorem string_reduction_contains:
  !s t.
    smtstr_contains s t =
      ~(!i. ~(i >= 0) \/ ~(i <= smtstr_len s - smtstr_len t) \/
        smtstr_substr s i (smtstr_len t) <> t)
Proof
  rpt gen_tac >>
  qspecl_then [`smtstr_rep s`, `smtstr_rep t`] mp_tac seq_reduction_contains >>
  PURE_ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_contains_def, smtstr_len_def, Excl "smtstr_rep_11", rep_extract]
QED

Theorem indexof_aux_rep[local]:
  !s t n.
    smtstr_indexof_aux t n s = smt_seq_indexof_aux t n s
Proof
  Induct >> simp [smtstr_indexof_aux_def, smt_seq_indexof_aux_def]
QED

Theorem indexof_rep[local]:
  smtstr_indexof s t i = smt_seq_indexof (smtstr_rep s) (smtstr_rep t) i
Proof
  simp [smtstr_indexof_def, smt_seq_indexof_def, indexof_aux_rep]
QED

Theorem replace_rep[local]:
  smtstr_rep (smtstr_replace s t u) =
    smt_seq_replace (smtstr_rep s) (smtstr_rep t) (smtstr_rep u)
Proof
  simp [smtstr_rep_replace, smtstr_replace_raw_def, smt_seq_replace_def,
        smt_seq_replace_raw_def, indexof_aux_rep]
QED

Theorem update_rep[local]:
  smtstr_rep (smtstr_update s i t) =
    smt_seq_update (smtstr_rep s) i (smtstr_rep t)
Proof
  rw [smtstr_update_def, smt_seq_update_def] >>
  simp [EVERY_TAKE, EVERY_DROP]
QED

Theorem update_splice[local]:
  j < LENGTH (s : 'a list) /\ ys = TAKE (LENGTH s - j) y ==>
  let k = j + LENGTH ys in
    smt_seq_update s (&j) y = (TAKE j s ++ ys) ++ DROP k s /\
    s = (TAKE j s ++ TAKE (LENGTH ys) (DROP j s)) ++ DROP k s /\
    LENGTH (TAKE j s) = j /\
    LENGTH ys = LENGTH (TAKE (LENGTH ys) (DROP j s))
Proof
  REWRITE_TAC [LET_THM] >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  `LENGTH ys <= LENGTH s - j`
    by (simp [LENGTH_TAKE_EQ] >> rw [] >> decide_tac) >>
  `DROP (j + LENGTH y) s = DROP (j + LENGTH ys) s` by
    (Cases_on `LENGTH y <= LENGTH s - j`
     >- simp [TAKE_LENGTH_TOO_LONG] >>
     `LENGTH ys = LENGTH s - j` by simp [LENGTH_TAKE_EQ] >>
     `LENGTH s <= j + LENGTH y /\ LENGTH s <= j + LENGTH ys`
       by decide_tac >>
     simp [DROP_EQ_NIL]) >>
  `~(LENGTH s <= j) /\ j <= LENGTH s` by decide_tac >>
  `LENGTH ys <= LENGTH (DROP j s)`
    by (PURE_REWRITE_TAC [LENGTH_DROP] >> FIRST_ASSUM ACCEPT_TAC) >>
  simp [smt_seq_update_def] >>
  PURE_ONCE_REWRITE_TAC [GSYM TAKE_SUM] >> simp []
QED

Theorem seq_reduction_update_aux[local]:
  if i >= 0 /\ &(LENGTH (s : 'a list)) > i then
    let ys = smt_seq_extract y 0 (&(LENGTH s) - i) in
    let p = smt_seq_extract s 0 i in
    let k = i + &(LENGTH ys) in
    let q = smt_seq_extract s k (&(LENGTH s) - k) in
    let r = smt_seq_extract s i (&(LENGTH ys)) in
      (smt_seq_update s i y = (p ++ ys) ++ q) /\
      (s = (p ++ r) ++ q) /\
      (&(LENGTH p) = i) /\
      (&(LENGTH ys) : int) = &(LENGTH r)
  else
    smt_seq_update s i y = s
Proof
  PURE_REWRITE_TAC [INT_GE, INT_GT] >>
  Cases_on `0 <= (i : int) /\ i < &(LENGTH s)`
  >- (`?j. (i : int) = &j` by
       (qexists_tac `Num i` >> fs [INT_OF_NUM]) >>
      pop_assum SUBST_ALL_TAC >>
      `j < LENGTH s` by fs [] >>
      `j <= LENGTH s` by decide_tac >>
      `(&(LENGTH s) : int) - &j = &(LENGTH s - j)` by simp [INT_SUB] >>
      simp [extract_num, INT_ADD] >>
      qabbrev_tac `ys = TAKE (LENGTH s - j) y` >>
      `j + LENGTH ys <= LENGTH s` by
        (simp [Abbr `ys`, LENGTH_TAKE_EQ] >> rw [] >> decide_tac) >>
      `(&(LENGTH s) : int) - &(j + LENGTH ys) =
        &(LENGTH s - (j + LENGTH ys))`
        by simp [INT_SUB] >>
      `smt_seq_extract s (&(j + LENGTH ys))
           (&(LENGTH s - (j + LENGTH ys))) = DROP (j + LENGTH ys) s`
        by simp [extract_num, LENGTH_DROP] >>
      simp [extract_num] >>
      mp_tac (Q.INST [`s` |-> `s`, `j` |-> `j`, `ys` |-> `ys`,
                      `y` |-> `y`] update_splice) >>
      simp [Abbr `ys`]) >>
  `i < 0 \/ LENGTH s <= Num i` by intLib.ARITH_TAC >>
  simp [smt_seq_update_def]
QED

fun expand_reduction theorem =
  Conv.BETA_RULE (PURE_REWRITE_RULE [LET_THM] theorem);

Theorem seq_reduction_update =
  GENL [``s : 'a list``, ``i : int``, ``y : 'a list``]
    (expand_reduction seq_reduction_update_aux)

Theorem seq_reduction_update_unit_aux[local]:
  LENGTH (y : 'a list) = 1 ==>
  if i >= 0 /\ &(LENGTH (s : 'a list)) > i then
    let p = smt_seq_extract s 0 i in
    let k = i + &(LENGTH y) in
    let q = smt_seq_extract s k (&(LENGTH s) - k) in
    let r = smt_seq_extract s i (&(LENGTH y)) in
      (smt_seq_update s i y = (p ++ y) ++ q) /\
      (s = (p ++ r) ++ q) /\
      (&(LENGTH p) = i) /\
      (&(LENGTH y) : int) = &(LENGTH r)
  else
    smt_seq_update s i y = s
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`s` |-> `s`, `i` |-> `i`, `y` |-> `y`]
    seq_reduction_update_aux) >>
  Cases_on `i >= 0 /\ &(LENGTH s) > i` >> simp [] >>
  `&(LENGTH y) <= &(LENGTH s) - i` by (fs [INT_GT] >> intLib.ARITH_TAC) >>
  simp [smt_seq_extract_full]
QED

Theorem seq_reduction_update_unit =
  GENL [``s : 'a list``, ``i : int``, ``y : 'a list``]
    (expand_reduction seq_reduction_update_unit_aux)

Theorem first_code_difference[local]:
  smtstr_lt s t ==>
    ?i. 0 <= i /\ i <= smtstr_len s /\ i <= smtstr_len t /\
        (smtstr_substr s 0 i = smtstr_substr t 0 i) /\
        smtstr_to_code (smtstr_substr s i 1) <
          smtstr_to_code (smtstr_substr t i 1)
Proof
  simp [smtstr_lt_def, LLEX_EL_THM] >> strip_tac >>
  qexists_tac `&n` >>
  `smtstr_substr s 0 (&n) = smtstr_substr t 0 (&n)` by
    (ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
     simp [Excl "smtstr_rep_11", rep_extract, extract_num]) >>
  `0 <= (&n : int) /\ &n <= smtstr_len s /\ &n < smtstr_len t`
    by simp [smtstr_len_def] >>
  simp [code_at] >>
  Cases_on `n = LENGTH (smtstr_rep s)`
  >- (`smtstr_len s <= &n` by simp [smtstr_len_def] >>
      simp [smtstr_substr_empty_start, smtstr_to_code_def, smtstr_rep_def] >>
      intLib.ARITH_TAC) >>
  `n < LENGTH (smtstr_rep s)` by decide_tac >>
  `&n < smtstr_len s` by simp [smtstr_len_def] >>
  simp [code_at]
QED

Theorem not_string_le[local]:
  ~smtstr_le s t <=> smtstr_lt t s
Proof
  mp_tac (MATCH_MP smt_lex_steps (MATCH_MP smt_lex_order smt_lex_num_order)) >>
  simp [smtstr_lt_def, smtstr_le_def, smt_lex_le_def] >>
  metis_tac [smtstr_rep_11]
QED

Theorem string_reduction_le:
  !s t. if s = t then smtstr_le s t else
    ~(!i. ~(i >= 0) \/ ~(i <= smtstr_len s) \/ ~(i <= smtstr_len t) \/
          smtstr_substr s 0 i <> smtstr_substr t 0 i \/
          if smtstr_le s t then
            smtstr_to_code (smtstr_substr s i 1) >=
            smtstr_to_code (smtstr_substr t i 1)
          else
            smtstr_to_code (smtstr_substr t i 1) >=
            smtstr_to_code (smtstr_substr s i 1))
Proof
  rpt gen_tac >>
  Cases_on `s = t` >- simp [smtstr_le_def] >>
  Cases_on `smtstr_le s t` >>
  simp [INT_GE, INT_NOT_LE] >>
  metis_tac [first_code_difference, smtstr_le_def, not_string_le]
QED

Theorem first_prefix_avoids[local]:
  (s : 'a list) = p ++ t ++ q /\ t <> [] /\
  (!i. i < LENGTH p ==> ~IS_PREFIX (DROP i s) t) ==>
  ~IS_SUBLIST (p ++ TAKE (LENGTH t - 1) t) t
Proof
  strip_tac >> REWRITE_TAC [IS_SUBLIST_APPEND] >>
  disch_then (Q.X_CHOOSE_THEN `l` (Q.X_CHOOSE_THEN `r` ASSUME_TAC)) >>
  `0 < LENGTH t` by (Cases_on `t` >> fs []) >>
  `LENGTH (TAKE (LENGTH t - 1) t) = LENGTH t - 1` by simp [] >>
  `LENGTH l < LENGTH p` by
    (qpat_x_assum `p ++ TAKE _ t = l ++ (t ++ r)`
       (mp_tac o AP_TERM ``LENGTH : 'a list -> num``) >>
     PURE_REWRITE_TAC [LENGTH_APPEND] >> decide_tac) >>
  `s = p ++ (TAKE (LENGTH t - 1) t ++ DROP (LENGTH t - 1) t) ++ q`
    by (PURE_ONCE_REWRITE_TAC [TAKE_DROP] >> FIRST_ASSUM ACCEPT_TAC) >>
  `IS_PREFIX (DROP (LENGTH l) s) t` by
    (pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     PURE_REWRITE_TAC [APPEND_ASSOC] >>
     qpat_x_assum `p ++ TAKE _ t = l ++ (t ++ r)`
        (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     PURE_REWRITE_TAC [GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
     simp [IS_PREFIX_APPEND]) >>
  qpat_x_assum `!i. i < LENGTH p ==> _`
    (qspec_then `LENGTH l` mp_tac) >>
  asm_rewrite_tac []
QED

Theorem seq_first_occurrence[local]:
  IS_SUBLIST (s : 'a list) t ==>
  let p = smt_seq_extract s 0 (smt_seq_indexof s t 0) in
  let k = &(LENGTH p) + &(LENGTH t) in
  let q = smt_seq_extract s k (&(LENGTH s) - k) in
    s = (p ++ t) ++ q /\
    smt_seq_indexof s t 0 = &(LENGTH p) /\
    (t <> [] ==> ~IS_SUBLIST (p ++ smt_seq_extract t 0 (&(LENGTH t) - 1)) t) /\
    (!u. smt_seq_replace s t u = (p ++ u) ++ q)
Proof
  simp [LET_THM] >> strip_tac >>
  `smt_seq_indexof_aux t 0 s <> NONE` by simp [smt_seq_indexof_aux_none] >>
  Cases_on `smt_seq_indexof_aux t 0 s` >> fs [] >>
  drule smt_seq_indexof_aux_split >> simp [] >>
  disch_then
    (Q.X_CHOOSE_THEN `p` (Q.X_CHOOSE_THEN `q`
       (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))) >>
  `smt_seq_indexof s t 0 = &(LENGTH p)` by
    (simp_tac (srw_ss()) [smt_seq_indexof_def] >>
     qpat_x_assum `smt_seq_indexof_aux t 0 s = SOME _`
       (fn th => simp_tac (srw_ss()) [th])) >>
  `TAKE (LENGTH p) s = p` by
    (qpat_x_assum `s = _ ++ _ ++ _`
       (fn th => PURE_REWRITE_TAC [th, GSYM APPEND_ASSOC]) >>
     simp_tac (srw_ss()) [listTheory.TAKE_APPEND1]) >>
  `smt_seq_extract s 0 (smt_seq_indexof s t 0) = p` by
    (qpat_x_assum `smt_seq_indexof s t 0 = _`
       (fn th => simp_tac (srw_ss()) [th, extract_num]) >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `DROP (LENGTH p + LENGTH t) s = q` by
    (qpat_x_assum `s = _ ++ _ ++ _`
       (fn th => PURE_REWRITE_TAC [th, GSYM APPEND_ASSOC]) >>
     simp_tac (srw_ss()) [DROP_APPEND]) >>
  `(&(LENGTH s) : int) - (&(LENGTH p) + &(LENGTH t)) = &(LENGTH q)` by
    (qpat_x_assum `s = _ ++ _ ++ _`
       (mp_tac o AP_TERM ``LENGTH : 'a list -> num``) >>
     simp_tac (srw_ss()) [] >> intLib.ARITH_TAC) >>
  `smt_seq_extract s (&(LENGTH p) + &(LENGTH t))
       (&(LENGTH s) - (&(LENGTH p) + &(LENGTH t))) = q` by
    (qpat_x_assum `(&(LENGTH s) : int) - _ = _`
       (fn th => PURE_REWRITE_TAC [th]) >>
     simp_tac (srw_ss()) [extract_num, INT_ADD] >>
     qpat_x_assum `DROP _ s = q`
       (fn th => simp_tac (srw_ss()) [th])) >>
  `!u. smt_seq_replace s t u = (p ++ u) ++ q` by
    (qpat_x_assum `smt_seq_indexof_aux t 0 s = SOME _`
       (fn th => PURE_REWRITE_TAC
         [smt_seq_replace_def, smt_seq_replace_raw_def, th]) >>
     simp_tac (srw_ss()) [] >>
     qpat_x_assum `DROP _ s = q` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum `TAKE _ s = p` (fn th => PURE_REWRITE_TAC [th]) >>
     REWRITE_TAC [APPEND_ASSOC]) >>
  qpat_x_assum `smt_seq_extract s 0 _ = p`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  qpat_x_assum `smt_seq_extract s (_ + _) _ = q`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  qpat_x_assum `!u. smt_seq_replace s t u = _`
    (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  asm_rewrite_tac [] >>
  strip_tac >>
  `0 < LENGTH t` by (Cases_on `t` >> fs []) >>
  `(&(LENGTH t) : int) - 1 = &(LENGTH t - 1)` by simp [INT_SUB] >>
  simp [extract_num] >>
  `!i. i < LENGTH p ==> ~IS_PREFIX (DROP i s) t` by
    metis_tac [smt_seq_indexof_aux_first] >>
  metis_tac [first_prefix_avoids]
QED

Theorem seq_eager_contains_aux[local]:
  if IS_SUBLIST (s : 'a list) t then
    let p = smt_seq_extract s 0 (smt_seq_indexof s t 0) in
    let k = &(LENGTH p) + &(LENGTH t) in
      s = (p ++ t) ++ smt_seq_extract s k (&(LENGTH s) - k)
  else
    s <> t
Proof
  Cases_on `IS_SUBLIST (s : 'a list) t`
  >- (drule seq_first_occurrence >> simp []) >>
  metis_tac [IS_PREFIX_REFL, IS_PREFIX_IS_SUBLIST]
QED

Theorem seq_eager_contains =
  GENL [``s : 'a list``, ``t : 'a list``]
    (expand_reduction seq_eager_contains_aux)

Theorem seq_reduction_replace_aux[local]:
  if (t : 'a list) = [] then smt_seq_replace s t u = u ++ s else
  if IS_SUBLIST s t then
    let p = smt_seq_extract s 0 (smt_seq_indexof s t 0) in
    let k = &(LENGTH p) + &(LENGTH t) in
    let q = smt_seq_extract s k (&(LENGTH s) - k) in
      (s = (p ++ t) ++ q) /\
      (smt_seq_replace s t u = (p ++ u) ++ q) /\
      ~IS_SUBLIST (p ++ smt_seq_extract t 0 (&(LENGTH t) - 1)) t
  else
    smt_seq_replace s t u = s
Proof
  Cases_on `(t : 'a list) = []` >- simp [smt_seq_replace_empty] >>
  Cases_on `IS_SUBLIST s t`
  >- (drule seq_first_occurrence >> simp []) >>
  simp [smt_seq_replace_absent]
QED

Theorem seq_reduction_replace =
  GENL [``s : 'a list``, ``t : 'a list``, ``u : 'a list``]
    (expand_reduction seq_reduction_replace_aux)

Theorem aux_offset[local]:
  !n s t.
    smt_seq_indexof_aux (t : 'a list) n s =
      OPTION_MAP ($+ n) (smt_seq_indexof_aux t 0 s)
Proof
  Induct >> simp [smt_seq_indexof_aux_suc] >>
  rpt gen_tac >> Cases_on `smt_seq_indexof_aux (t : 'a list) 0 s` >>
  simp []
QED

Theorem seq_eager_indexof:
  !s t : 'a list. !i.
    (smt_seq_indexof s t i = -1 \/ smt_seq_indexof s t i >= i) /\
    smt_seq_indexof s t i <= &(LENGTH s)
Proof
  simp [smt_seq_indexof_def, INT_GE] >> rpt gen_tac >>
  Cases_on `i < 0 \/ LENGTH s < Num i` >> simp [] >>
  Cases_on `smt_seq_indexof_aux (t : 'a list) (Num i) (DROP (Num i) s)`
  >> simp [] >>
  drule smt_seq_indexof_aux_split >> strip_tac >>
  pop_assum mp_tac >>
  qpat_x_assum `DROP _ s = _` (mp_tac o AP_TERM ``LENGTH : 'a list -> num``) >>
  simp [LENGTH_DROP] >> intLib.ARITH_TAC
QED

Theorem seq_indexof_suffix_result[local]:
  0 <= i /\ i <= &(LENGTH (s : 'a list)) ==>
  let sn = smt_seq_extract s i (&(LENGTH s) - i) in
    smt_seq_indexof s t i =
      if IS_SUBLIST sn t then i + smt_seq_indexof sn t 0 else -1
Proof
  simp [LET_THM] >> strip_tac >>
  `smt_seq_extract (s : 'a list) i (&(LENGTH s) - i) = DROP (Num i) s`
    by metis_tac [seq_extract_cut] >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  `~(i < 0) /\ Num i <= LENGTH s /\ &(Num i) = i` by intLib.ARITH_TAC >>
  assume_tac (Q.SPECL [`Num i`, `DROP (Num i) s`, `t`] aux_offset) >>
  Cases_on `smt_seq_indexof_aux t 0 (DROP (Num i) s)`
  >- (`~IS_SUBLIST (DROP (Num i) s) t` by
        metis_tac [smt_seq_indexof_aux_none] >>
      simp [smt_seq_indexof_def]) >>
  `IS_SUBLIST (DROP (Num i) s) t` by
    metis_tac [smt_seq_indexof_aux_none, optionTheory.NOT_NONE_SOME] >>
  simp [smt_seq_indexof_def] >> intLib.ARITH_TAC
QED

Theorem seq_reduction_indexof_aux[local]:
  let sn = smt_seq_extract (s : 'a list) i (&(LENGTH s) - i) in
  if ~IS_SUBLIST sn t \/ i > &(LENGTH s) \/ 0 > i then
    smt_seq_indexof s t i = -1
  else if t = [] then smt_seq_indexof s t i = i
  else
    let p = smt_seq_extract sn 0 (smt_seq_indexof sn t 0) in
    let k = &(LENGTH p) + &(LENGTH t) in
    let q = smt_seq_extract sn k (&(LENGTH sn) - k) in
      (sn = (p ++ t) ++ q) /\
      ~IS_SUBLIST (p ++ smt_seq_extract t 0 (&(LENGTH t) - 1)) t /\
      (smt_seq_indexof s t i = i + &(LENGTH p))
Proof
  simp_tac bool_ss [LET_THM, INT_GT] >>
  qabbrev_tac `sn = smt_seq_extract (s : 'a list) i (&(LENGTH s) - i)` >>
  Cases_on `(i : int) < 0` >- simp [smt_seq_indexof_def] >>
  Cases_on `&(LENGTH s) < (i : int)`
  >- (`LENGTH s < Num i` by intLib.ARITH_TAC >>
      simp [smt_seq_indexof_def]) >>
  `0 <= i /\ i <= &(LENGTH s)` by intLib.ARITH_TAC >>
  `smt_seq_extract s i (&(LENGTH s) - i) = sn` by simp [Abbr `sn`] >>
  mp_tac (Q.INST [`s` |-> `s`, `t` |-> `t`, `i` |-> `i`]
    seq_indexof_suffix_result) >>
  simp_tac bool_ss [LET_THM] >>
  qpat_x_assum `smt_seq_extract s i _ = sn`
    (fn th => PURE_REWRITE_TAC [th]) >>
  asm_rewrite_tac [] >> strip_tac >>
  Cases_on `IS_SUBLIST sn t` >> simp [] >>
  Cases_on `t = []` >- fs [smt_seq_indexof_empty] >>
  simp [] >>
  drule seq_first_occurrence >>
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  rpt conj_tac >>
  FIRST
    [FIRST_ASSUM ACCEPT_TAC,
     AP_TERM_TAC >> FIRST_ASSUM ACCEPT_TAC,
     qpat_x_assum `t <> [] ==> ~IS_SUBLIST _ t`
       (fn th => FIRST_ASSUM (ACCEPT_TAC o MATCH_MP th))]
QED

Theorem seq_reduction_indexof =
  GENL [``s : 'a list``, ``t : 'a list``, ``i : int``]
    (expand_reduction seq_reduction_indexof_aux)

Theorem string_eager_indexof:
  !s t i. (smtstr_indexof s t i = -1 \/ smtstr_indexof s t i >= i) /\
          smtstr_indexof s t i <= smtstr_len s
Proof
  rpt gen_tac >> simp [indexof_rep, smtstr_len_def, seq_eager_indexof]
QED

fun transfer_reduction theorem args =
  qspecl_then args mp_tac theorem >>
  PURE_ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", rep_cond, rep_extract,
        smtstr_rep_concat, smtstr_rep_def, smtstr_contains_def,
        indexof_rep, replace_rep, update_rep];

Theorem string_eager_contains_aux[local]:
  !s t. if smtstr_contains s t then
    let p = smtstr_substr s 0 (smtstr_indexof s t 0) in
    let k = smtstr_len p + smtstr_len t in
      s = smtstr_concat (smtstr_concat p t)
            (smtstr_substr s k (smtstr_len s - k))
  else
    s <> t
Proof
  rpt gen_tac >>
  simp_tac bool_ss [LET_THM] >>
  transfer_reduction seq_eager_contains [`smtstr_rep s`, `smtstr_rep t`]
QED

Theorem string_eager_contains =
  expand_reduction string_eager_contains_aux

Theorem string_reduction_replace_aux[local]:
  !s t u. if t = SmtStr [] then smtstr_replace s t u = smtstr_concat u s else
  if smtstr_contains s t then
    let p = smtstr_substr s 0 (smtstr_indexof s t 0) in
    let k = smtstr_len p + smtstr_len t in
    let q = smtstr_substr s k (smtstr_len s - k) in
      (s = smtstr_concat (smtstr_concat p t) q) /\
      (smtstr_replace s t u = smtstr_concat (smtstr_concat p u) q) /\
      ~smtstr_contains
        (smtstr_concat p (smtstr_substr t 0 (smtstr_len t - 1))) t
  else
    smtstr_replace s t u = s
Proof
  rpt gen_tac >>
  simp_tac bool_ss [LET_THM] >>
  transfer_reduction seq_reduction_replace
    [`smtstr_rep s`, `smtstr_rep t`, `smtstr_rep u`]
QED

Theorem string_reduction_replace =
  expand_reduction string_reduction_replace_aux

Theorem string_reduction_indexof_aux[local]:
  !s t i.
    let sn = smtstr_substr s i (smtstr_len s - i) in
    if ~smtstr_contains sn t \/ i > smtstr_len s \/ 0 > i then
      smtstr_indexof s t i = -1
    else if t = SmtStr [] then smtstr_indexof s t i = i
    else
      let p = smtstr_substr sn 0 (smtstr_indexof sn t 0) in
      let k = smtstr_len p + smtstr_len t in
      let q = smtstr_substr sn k (smtstr_len sn - k) in
        (sn = smtstr_concat (smtstr_concat p t) q) /\
        ~smtstr_contains
          (smtstr_concat p (smtstr_substr t 0 (smtstr_len t - 1))) t /\
        (smtstr_indexof s t i = i + smtstr_len p)
Proof
  rpt gen_tac >>
  simp_tac bool_ss [LET_THM] >>
  transfer_reduction seq_reduction_indexof
    [`smtstr_rep s`, `smtstr_rep t`, `i`]
QED

Theorem string_reduction_indexof =
  expand_reduction string_reduction_indexof_aux

Theorem string_reduction_update_aux[local]:
  !s i y.
    if i >= 0 /\ smtstr_len s > i then
      let ys = smtstr_substr y 0 (smtstr_len s - i) in
      let p = smtstr_substr s 0 i in
      let k = i + smtstr_len ys in
      let q = smtstr_substr s k (smtstr_len s - k) in
      let r = smtstr_substr s i (smtstr_len ys) in
        (smtstr_update s i y = smtstr_concat (smtstr_concat p ys) q) /\
        (s = smtstr_concat (smtstr_concat p r) q) /\
        (smtstr_len p = i) /\
        (smtstr_len ys = smtstr_len r)
    else
      smtstr_update s i y = s
Proof
  rpt gen_tac >>
  simp_tac bool_ss [LET_THM] >>
  transfer_reduction seq_reduction_update [`smtstr_rep s`, `i`, `smtstr_rep y`]
QED

Theorem string_reduction_update =
  expand_reduction string_reduction_update_aux

Theorem string_reduction_update_unit_aux[local]:
  !s i y.
    smtstr_len y = 1 ==>
    if i >= 0 /\ smtstr_len s > i then
      let p = smtstr_substr s 0 i in
      let k = i + smtstr_len y in
      let q = smtstr_substr s k (smtstr_len s - k) in
      let r = smtstr_substr s i (smtstr_len y) in
        (smtstr_update s i y = smtstr_concat (smtstr_concat p y) q) /\
        (s = smtstr_concat (smtstr_concat p r) q) /\
        (smtstr_len p = i) /\
        (smtstr_len y = smtstr_len r)
    else
      smtstr_update s i y = s
Proof
  rpt gen_tac >>
  simp_tac bool_ss [LET_THM] >>
  transfer_reduction seq_reduction_update_unit
    [`smtstr_rep s`, `i`, `smtstr_rep y`]
QED

Theorem string_reduction_update_unit =
  expand_reduction string_reduction_update_unit_aux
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

Definition cpc_stoi_result_def:
  cpc_stoi_result s (i : int) =
    if i < 0 then 0
    else FOLDL (\v d. 10 * v + (&d - 48)) (0 : int)
           (TAKE (Num i) (smtstr_rep s))
End

Definition cpc_itos_result_def:
  cpc_itos_result n = cpc_stoi_result (smtstr_from_int n)
End

Definition cpc_stoi_non_digit_def:
  cpc_stoi_non_digit s =
    &(LEAST i. i < LENGTH (smtstr_rep s) /\
               (EL i (smtstr_rep s) < 48 \/ 57 < EL i (smtstr_rep s))) : int
End

Theorem cpc_stoi_result_zero[simp]:
  cpc_stoi_result s 0 = 0
Proof
  simp [cpc_stoi_result_def]
QED

Theorem cpc_stoi_result_nonpositive:
  i <= 0 ==> cpc_stoi_result s i = 0
Proof
  Cases_on `i = 0` >> simp [cpc_stoi_result_def] >>
  strip_tac >> `i < 0` by intLib.ARITH_TAC >> simp []
QED

Theorem cpc_itos_result_nonpositive:
  i <= 0 ==> cpc_itos_result n i = 0
Proof
  simp [cpc_itos_result_def, cpc_stoi_result_nonpositive]
QED

Theorem cpc_code_at[local]:
  i < LENGTH (smtstr_rep s) ==>
  smtstr_to_code (smtstr_substr s (&i) 1) = &EL i (smtstr_rep s)
Proof
  strip_tac >>
  `EL i (smtstr_rep s) <= 196607` by
    (mp_tac (Q.INST [`s` |-> `s`] smtstr_rep_bound) >>
     PURE_REWRITE_TAC [EVERY_EL] >>
     disch_then (qspec_then `i` mp_tac) >> simp []) >>
  simp [smtstr_substr_def, smtstr_to_code_def, smtstr_len_def,
        DROP_EL_CONS, smtstr_rep_def]
QED

Theorem cpc_stoi_result_step[local]:
  i < LENGTH (smtstr_rep s) ==>
  cpc_stoi_result s (&i + 1) =
  (smtstr_to_code (smtstr_substr s (&i) 1) - 48) +
  10 * cpc_stoi_result s (&i)
Proof
  strip_tac >>
  `Num ((&i : int) + 1) = SUC i` by intLib.ARITH_TAC >>
  `TAKE (SUC i) (smtstr_rep s) =
   SNOC (EL i (smtstr_rep s)) (TAKE i (smtstr_rep s))`
    by simp [SNOC_EL_TAKE] >>
  simp [cpc_stoi_result_def, cpc_code_at, FOLDL_SNOC, INT_ADD_COMM] >> intLib.ARITH_TAC
QED

Theorem cpc_decimal_fold[local]:
  !ds. EVERY (\d. 48 <= d /\ d <= 57) ds ==>
  FOLDL (\v d. 10 * v + (&d - 48)) (0 : int) ds =
  &(ASCIInumbers$num_from_dec_string (MAP CHR ds))
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  simp [ASCIInumbersTheory.num_from_dec_string_def,
        ASCIInumbersTheory.s2n_def, numposrepTheory.l2n_def, EVERY_SNOC] >>
  rpt strip_tac >>
  `ASCIInumbers$UNHEX (CHR x) = x - 48` by
    (`x < 256` by decide_tac >>
     simp [ASCIInumbersTheory.UNHEX, stringTheory.ORD_CHR_RWT]) >>
  `(x - 48) MOD 10 = x - 48` by
    (irule LESS_MOD >> decide_tac) >>
  simp [FOLDL_SNOC, MAP_SNOC, REVERSE_SNOC,
        numposrepTheory.l2n_def, INT_ADD, INT_MUL, GSYM INT_SUB] >>
  intLib.ARITH_TAC
QED

Theorem cpc_decimal_fold_bound[local]:
  !ds v. EVERY (\d. 48 <= d /\ d <= 57) ds /\ 0 <= v ==>
         v <= FOLDL (\v d. 10 * v + (&d - 48)) (v : int) ds
Proof
  Induct >> simp [] >> rpt strip_tac >>
  qpat_x_assum `!u : int. _`
    (qspec_then `10 * v + (&h - 48)` mp_tac) >>
  simp [] >>
  `v <= 10 * v + (&h - 48)` by intLib.ARITH_TAC >>
  intLib.ARITH_TAC
QED

Theorem cpc_stoi_result_bound[local]:
  smtstr_digits s ==>
  cpc_stoi_result s (&i) <= cpc_stoi_result s (smtstr_len s)
Proof
  rw [cpc_stoi_result_def, smtstr_len_def, smtstr_digits_def] >>
  qabbrev_tac `ds = smtstr_rep s` >>
  qabbrev_tac `f = \v d. 10 * v + (&d - 48) : int` >>
  `FOLDL f 0 ds = FOLDL f (FOLDL f 0 (TAKE i ds)) (DROP i ds)` by
    (simp [GSYM FOLDL_APPEND]) >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac `v = FOLDL f 0 (TAKE i ds)` >>
  `0 <= v` by
    (simp [Abbr `v`, Abbr `f`] >> irule cpc_decimal_fold_bound >>
     simp [EVERY_TAKE]) >>
  simp [Abbr `f`] >>
  irule cpc_decimal_fold_bound >> simp [EVERY_DROP]
QED

Theorem cpc_stoi_total_value[local]:
  smtstr_digits s ==>
  cpc_stoi_result s (smtstr_len s) =
  &(ASCIInumbers$num_from_dec_string (MAP CHR (smtstr_rep s)))
Proof
  simp [cpc_stoi_result_def, smtstr_len_def, smtstr_digits_def,
        cpc_decimal_fold]
QED

Theorem cpc_stoi_non_digit[local]:
  ~smtstr_digits s ==>
  let i = cpc_stoi_non_digit s in
    0 <= i /\ i < smtstr_len s /\
    (smtstr_to_code (smtstr_substr s i 1) - 48 < 0 \/
     smtstr_to_code (smtstr_substr s i 1) - 48 >= 10)
Proof
  simp [LET_THM, smtstr_digits_def, EVERY_EL, cpc_stoi_non_digit_def] >>
  disch_tac >>
  qspec_then
    `\j. j < LENGTH (smtstr_rep s) /\
         (EL j (smtstr_rep s) < 48 \/ 57 < EL j (smtstr_rep s))`
    mp_tac WhileTheory.LEAST_EXISTS_IMP >>
  BETA_TAC >> impl_tac
  >- (pop_assum mp_tac >>
      REWRITE_TAC [NOT_FORALL_THM, NOT_IMP, DE_MORGAN_THM, NOT_LESS_EQUAL] >>
      simp [] >> metis_tac []) >>
  strip_tac >>
  simp [smtstr_len_def, cpc_code_at, INT_GE, INT_LT_SUB_RADD,
        INT_LE_SUB_LADD, INT_LT, INT_LE,
        DECIDE ``58 <= d <=> 57 < d:num``]
QED

Theorem cpc_stoi_prefix_digit[local]:
  smtstr_digits s /\ 0 <= i /\ i < smtstr_len s ==>
  let d = smtstr_to_code (smtstr_substr s i 1) - 48 in
    cpc_stoi_result s (i + 1) = d + 10 * cpc_stoi_result s i /\
    0 <= d /\ d < 10 /\
    cpc_stoi_result s (i + 1) <= cpc_stoi_result s (smtstr_len s)
Proof
  strip_tac >>
  `&(Num i) = i` by simp [INT_OF_NUM] >>
  `Num i < LENGTH (smtstr_rep s)` by
    (qpat_x_assum `i < smtstr_len s`
       (mp_tac o ONCE_REWRITE_RULE [GSYM (ASSUME ``&(Num i) = i``)]) >>
     PURE_REWRITE_TAC [smtstr_len_def, INT_LT] >> simp []) >>
  `48 <= EL (Num i) (smtstr_rep s) /\ EL (Num i) (smtstr_rep s) <= 57` by
    (qpat_x_assum `smtstr_digits s` mp_tac >>
     simp [smtstr_digits_def, EVERY_EL] >>
     disch_then (qspec_then `Num i` mp_tac) >> simp []) >>
  `smtstr_to_code (smtstr_substr s i 1) = &EL (Num i) (smtstr_rep s)`
    by metis_tac [cpc_code_at] >>
  `cpc_stoi_result s (i + 1) =
   (smtstr_to_code (smtstr_substr s i 1) - 48) + 10 * cpc_stoi_result s i`
    by metis_tac [cpc_stoi_result_step] >>
  `&(SUC (Num i)) = i + 1` by simp [ADD1, GSYM INT_ADD] >>
  `cpc_stoi_result s (i + 1) <= cpc_stoi_result s (smtstr_len s)` by
    metis_tac [cpc_stoi_result_bound] >>
  simp [LET_THM, INT_SUB_LE, INT_LT_SUB_RADD,
        INT_LT, INT_LE, DECIDE ``d < 58 <=> d <= 57:num``] >>
  metis_tac []
QED

Theorem string_reduction_to_int_aux[local]:
  let k = smtstr_to_int s in
  let R = cpc_stoi_result s in
  let ndi = cpc_stoi_non_digit s in
  if k < 0 then
    let d = smtstr_to_code (smtstr_substr s ndi 1) - 48 in
    k = -1 /\
    (s = SmtStr [] \/
     ndi >= 0 /\ ndi < smtstr_len s /\ (d < 0 \/ d >= 10))
  else
    k = R (smtstr_len s) /\ 0 = R 0 /\ smtstr_len s > 0 /\
    (!i. let d = smtstr_to_code (smtstr_substr s i 1) - 48 in
         let u = R (i + 1) in
         ~(i >= 0) \/ ~(i < smtstr_len s) \/
         u = d + 10 * R i /\ (d >= 0 /\ d < 10) /\ k >= u)
Proof
  simp [LET_THM, INT_GE, INT_GT] >>
  Cases_on `s = SmtStr []` >> simp [smtstr_to_int_def] >>
  Cases_on `smtstr_digits s` >> simp [] >>
  TRY (mp_tac cpc_stoi_non_digit >> simp [LET_THM, INT_GE] >> NO_TAC) >>
  rpt conj_tac >>
  TRY (simp [cpc_stoi_total_value] >> NO_TAC) >>
  TRY (mp_tac smtstr_length_positive_split >> simp [INT_GT] >> NO_TAC) >>
  rw [GSYM IMP_DISJ_THM] >>
  mp_tac (Q.INST [`i` |-> `i`] cpc_stoi_prefix_digit) >>
  simp [LET_THM, cpc_stoi_total_value]
QED

Theorem string_reduction_to_int =
  GENL [``s : smtstr``] (expand_reduction string_reduction_to_int_aux)

Theorem cpc_n2l_nonempty[local]:
  numposrep$n2l 10 n <> []
Proof
  Cases_on `n < 10` >> simp [Once numposrepTheory.n2l_def]
QED

Theorem cpc_n2l_lead[local]:
  !n. 0 < n ==> 0 < LAST (numposrep$n2l 10 n)
Proof
  completeInduct_on `n` >> rpt strip_tac >>
  Cases_on `n < 10` >>
  simp [Once numposrepTheory.n2l_def, cpc_n2l_nonempty] >>
  qpat_x_assum `!m. _` (qspec_then `n DIV 10` mp_tac) >>
  simp [DIV_LESS, dividesTheory.DIV_POS, NOT_LESS, LAST_CONS_cond,
        cpc_n2l_nonempty]
QED

Theorem cpc_decimal_lead[local]:
  1 < LENGTH (ASCIInumbers$num_to_dec_string n) ==>
  48 < ORD (HD (ASCIInumbers$num_to_dec_string n))
Proof
  strip_tac >>
  `n <> 0` by (strip_tac >> fs [ASCIInumbersTheory.LENGTH_num_to_dec_string]) >>
  `0 < LAST (numposrep$n2l 10 n)` by simp [cpc_n2l_lead, NOT_ZERO_LT_ZERO] >>
  `LAST (numposrep$n2l 10 n) < 10` by
    (mp_tac (Q.SPECL [`10`, `n`] numposrepTheory.n2l_BOUND) >>
     simp [EVERY_MEM, GREATER_DEF] >>
     disch_then (qspec_then `LAST (numposrep$n2l 10 n)` mp_tac) >>
     simp [LAST_MEM, cpc_n2l_nonempty]) >>
  simp [ASCIInumbersTheory.num_to_dec_string_def, ASCIInumbersTheory.n2s_def,
        HD_REVERSE, LAST_MAP, cpc_n2l_nonempty, ASCIInumbersTheory.HEX] >>
  `48 + LAST (numposrep$n2l 10 n) < 256` by decide_tac >>
  simp [stringTheory.ORD_CHR_RWT]
QED

Theorem cpc_itos_rep[local]:
  0 <= n ==>
  smtstr_rep (smtstr_from_int n) =
    MAP ORD (ASCIInumbers$num_to_dec_string (Num n))
Proof
  strip_tac >>
  simp [smtstr_from_int_ascii, smtstr_rep_def, EVERY_MAP, EVERY_MEM] >>
  metis_tac [stringTheory.ORD_BOUND, DECIDE ``d < 256 ==> d <= 196607:num``]
QED

Theorem cpc_itos_value[local]:
  0 <= n ==> cpc_itos_result n (smtstr_len (smtstr_from_int n)) = n
Proof
  strip_tac >>
  simp [cpc_itos_result_def, cpc_stoi_total_value, smtstr_from_int_digits,
        cpc_itos_rep, MAP_MAP_o, combinTheory.o_DEF, stringTheory.CHR_ORD,
        ASCIInumbersTheory.toNum_toString, INT_OF_NUM]
QED

Theorem cpc_itos_first_positive[local]:
  0 <= n /\ 1 < smtstr_len (smtstr_from_int n) ==>
  1 <= smtstr_to_code (smtstr_substr (smtstr_from_int n) 0 1) - 48
Proof
  strip_tac >>
  `smtstr_len (smtstr_from_int n) =
   &(LENGTH (ASCIInumbers$num_to_dec_string (Num n)))` by
    simp [smtstr_len_def, cpc_itos_rep] >>
  `1 < LENGTH (ASCIInumbers$num_to_dec_string (Num n))` by
    (qpat_x_assum `1 < smtstr_len (smtstr_from_int n)` mp_tac >>
     simp [] >> PURE_REWRITE_TAC [GSYM INT_1, INT_LT] >> simp []) >>
  drule cpc_decimal_lead >> strip_tac >>
  `HD (MAP ORD (ASCIInumbers$num_to_dec_string (Num n))) =
   ORD (HD (ASCIInumbers$num_to_dec_string (Num n)))` by
    (Cases_on `ASCIInumbers$num_to_dec_string (Num n)` >> fs []) >>
  `0 < LENGTH (smtstr_rep (smtstr_from_int n))` by
    simp [cpc_itos_rep] >>
  mp_tac (Q.INST [`s` |-> `smtstr_from_int n`, `i` |-> `0`] cpc_code_at) >>
  simp [cpc_itos_rep, GSYM HD, INT_LE_SUB_LADD, INT_LE] >>
  decide_tac
QED

Theorem string_reduction_from_int_aux[local]:
  let k = smtstr_from_int n in
  let R = cpc_itos_result n in
  if n >= 0 then
    smtstr_len k >= 1 /\ n = R (smtstr_len k) /\ 0 = R 0 /\
    (!i. let d = smtstr_to_code (smtstr_substr k i 1) - 48 in
         let u = R (i + 1) in
         ~(i >= 0) \/ ~(i < smtstr_len k) \/
         u = d + 10 * R i /\
         (d >= (if i = 0 /\ smtstr_len k > 1 then 1 else 0) /\ d < 10) /\
         n >= u)
  else k = SmtStr []
Proof
  simp [LET_THM, INT_GE, INT_GT] >>
  Cases_on `0 <= n` >>
  TRY (metis_tac [smtstr_from_int_negative, INT_NOT_LE]) >>
  `1 <= smtstr_len (smtstr_from_int n)` by
    (mp_tac (Q.INST [`s` |-> `smtstr_from_int n`] smtstr_length_positive_split) >>
     simp [smtstr_from_int_nonempty, INT_GT] >> intLib.ARITH_TAC) >>
  `cpc_stoi_result (smtstr_from_int n) (smtstr_len (smtstr_from_int n)) = n` by
    metis_tac [cpc_itos_value, cpc_itos_result_def] >>
  simp [cpc_itos_result_def] >>
  gen_tac >>
  Cases_on `0 <= i` >> simp [] >>
  Cases_on `i < smtstr_len (smtstr_from_int n)` >> simp [] >>
  mp_tac (Q.INST [`s` |-> `smtstr_from_int n`, `i` |-> `i`]
    cpc_stoi_prefix_digit) >>
  simp [LET_THM, smtstr_from_int_digits] >>
  Cases_on `i = 0 /\ 1 < smtstr_len (smtstr_from_int n)` >>
  simp [cpc_itos_first_positive]
QED

Theorem string_reduction_from_int =
  GENL [``n : int``] (expand_reduction string_reduction_from_int_aux)

(* A prefix of successful searches advances within the source string.
   The first failed search is therefore bounded by its length. *)
Theorem cpc_occurrence_advance[local]:
  (!p : int. 0 <= p /\ p <= &length /\ found p ==>
            p < next p /\ next p <= &length) ==>
  !n. (!j. j < n ==> found (FUNPOW next j 0)) ==>
    &n <= FUNPOW next n 0 /\ FUNPOW next n 0 <= &length
Proof
  disch_tac >> Induct >> simp [FUNPOW_SUC] >> disch_tac >>
  `&n <= FUNPOW next n 0 /\ FUNPOW next n 0 <= &length` by
    (qpat_x_assum `(!j. _ ==> _) ==> _` irule >>
     metis_tac [prim_recTheory.LESS_SUC]) >>
  `found (FUNPOW next n 0)` by
    (qpat_x_assum `!j. j < SUC n ==> _` irule >> simp []) >>
  `0 <= FUNPOW next n 0` by intLib.ARITH_TAC >>
  qpat_x_assum `!p : int. _` (qspec_then `FUNPOW next n 0` mp_tac) >>
  simp [ADD1, GSYM INT_ADD] >> intLib.ARITH_TAC
QED

Theorem cpc_occurrence_prefix[local]:
  !next found length.
    (!p : int. 0 <= p /\ p <= &length /\ found p ==>
              p < next p /\ next p <= &length) ==>
    let at = \i. FUNPOW next i 0 in
    let count = LEAST i. ~found (at i) in
    count <= length /\ ~found (at count) /\
    (!i. i <= count ==> &i <= at i /\ at i <= &length) /\
    (!i. i < count ==> found (at i))
Proof
  rpt gen_tac >> simp [LET_THM] >> strip_tac >>
  drule cpc_occurrence_advance >> disch_tac >>
  `?j. ~found (FUNPOW next j 0)` by
    (qpat_x_assum `!n. (!j. _) ==> _`
       (qspec_then `SUC length` mp_tac) >>
     `~(&(SUC length) <= FUNPOW next (SUC length) 0 /\
        FUNPOW next (SUC length) 0 <= &length)` by
       (strip_tac >>
        `(&(SUC length) : int) <= &length` by metis_tac [INT_LE_TRANS] >>
        fs [INT_LE]) >>
     metis_tac []) >>
  qabbrev_tac `occ = LEAST i. ~found (FUNPOW next i 0)` >>
  `~found (FUNPOW next occ 0) /\
   (!i. i < occ ==> found (FUNPOW next i 0))` by
    (qspec_then `\i. ~found (FUNPOW next i 0)` mp_tac
       WhileTheory.LEAST_EXISTS_IMP >>
     simp [Abbr `occ`] >> metis_tac []) >>
  `!i. i <= occ ==> &i <= FUNPOW next i 0 /\ FUNPOW next i 0 <= &length` by
    (gen_tac >> disch_tac >>
     qpat_x_assum `!n. (!j. _) ==> _` irule >>
     metis_tac [LESS_LESS_EQ_TRANS]) >>
  `occ <= length` by
    (qpat_x_assum `!i. i <= occ ==> _` (qspec_then `occ` mp_tac) >>
     simp [] >> metis_tac [INT_LE_TRANS, INT_LE]) >>
  simp []
QED

Definition cpc_seq_occur_index_def:
  cpc_seq_occur_index (x : 'a list) y (i : int) =
    FUNPOW (\p. smt_seq_indexof x y p + &(LENGTH y)) (Num i) 0
End

Definition cpc_seq_num_occur_def:
  cpc_seq_num_occur (x : 'a list) y =
    &(LEAST i. smt_seq_indexof x y (cpc_seq_occur_index x y (&i)) = -1)
    : int
End

Definition cpc_seq_replace_all_result_def:
  cpc_seq_replace_all_result (x : 'a list) y z i =
    smt_seq_replace_all
      (smt_seq_extract x (cpc_seq_occur_index x y i) (&(LENGTH x))) y z
End

Definition cpc_str_occur_index_def:
  cpc_str_occur_index s t = cpc_seq_occur_index (smtstr_rep s) (smtstr_rep t)
End

Definition cpc_str_num_occur_def:
  cpc_str_num_occur s t = cpc_seq_num_occur (smtstr_rep s) (smtstr_rep t)
End

Definition cpc_str_replace_all_result_def:
  cpc_str_replace_all_result s t u i =
    smtstr_replace_all (smtstr_substr s (cpc_str_occur_index s t i)
      (smtstr_len s)) t u
End

Theorem cpc_seq_replace_all_cons[local]:
  !s h t u. t <> [] /\ ~IS_PREFIX (h::s) t ==>
    smt_seq_replace_all (h::s) t u = h::smt_seq_replace_all s t u
Proof
  simp [smt_seq_replace_all_def, smt_seq_replace_all_aux_def]
QED

Theorem cpc_seq_replace_all_unfold[local]:
  !s t u n. t <> [] /\ smt_seq_indexof_aux t 0 s = SOME n ==>
    smt_seq_replace_all s t u =
      TAKE n s ++ u ++ smt_seq_replace_all (DROP (n + LENGTH t) s) t u
Proof
  Induct >> simp [smt_seq_indexof_aux_def] >>
  rpt gen_tac >>
  Cases_on `IS_PREFIX (h::s) t` >> simp [] >>
  TRY (qpat_x_assum `IS_PREFIX (h::s) t`
    (strip_assume_tac o PURE_REWRITE_RULE [IS_PREFIX_APPEND])) >>
  simp [smt_seq_replace_all_prefix, DROP_LENGTH_APPEND,
        smt_seq_indexof_aux_suc, cpc_seq_replace_all_cons] >>
  PURE_ONCE_REWRITE_TAC [Q.SPECL [`1`, `s : 'a list`, `t : 'a list`] aux_offset] >>
  Cases_on `smt_seq_indexof_aux t 0 s` >> simp [] >>
  rpt strip_tac >>
  simp [GSYM ADD1, ADD_CLAUSES]
QED

Theorem cpc_seq_indexof_cut[local]:
  0 <= p /\ p <= &(LENGTH (x : 'a list)) ==>
    let xs = DROP (Num p) x in
    case smt_seq_indexof_aux y 0 xs of
      NONE => smt_seq_indexof x y p = -1 /\ ~IS_SUBLIST xs y
    | SOME n =>
        smt_seq_indexof x y p = p + &n /\
        n + LENGTH y <= LENGTH xs
Proof
  simp [LET_THM] >> strip_tac >>
  `Num p <= LENGTH x /\ &(Num p) = p /\ ~(p < 0)` by intLib.ARITH_TAC >>
  assume_tac (Q.SPECL [`Num p`, `DROP (Num p) x`, `y`] aux_offset) >>
  Cases_on `smt_seq_indexof_aux y 0 (DROP (Num p) x)` >>
  fs [smt_seq_indexof_def]
  >- metis_tac [smt_seq_indexof_aux_none] >>
  drule smt_seq_indexof_aux_split >> rpt strip_tac >>
  simp [] >>
  qpat_x_assum `DROP _ x = _` (mp_tac o AP_TERM ``LENGTH : 'a list -> num``) >>
  simp [GSYM INT_ADD, INT_ADD_COMM] >> intLib.ARITH_TAC
QED

Theorem cpc_seq_next_occurrence[local]:
  y <> [] /\ 0 <= p /\ p <= &(LENGTH (x : 'a list)) /\
  smt_seq_indexof x y p <> -1 ==>
  p < smt_seq_indexof x y p + &(LENGTH y) /\
  smt_seq_indexof x y p + &(LENGTH y) <= &(LENGTH x)
Proof
  strip_tac >>
  `0 < LENGTH y` by (Cases_on `y` >> fs []) >>
  `Num p <= LENGTH x /\ &(Num p) = p` by intLib.ARITH_TAC >>
  mp_tac cpc_seq_indexof_cut >> simp [LET_THM] >>
  Cases_on `smt_seq_indexof_aux y 0 (DROP (Num p) x)` >>
  fs [LENGTH_DROP] >> intLib.ARITH_TAC
QED

Theorem cpc_seq_occurrences[local]:
  y <> [] ==>
  let oidx = cpc_seq_occur_index (x : 'a list) y in
  let count = cpc_seq_num_occur x y in
    0 <= count /\ count <= &(LENGTH x) /\
    smt_seq_indexof x y (oidx count) = -1 /\
    (!i. 0 <= i /\ i <= count ==> i <= oidx i /\ oidx i <= &(LENGTH x)) /\
    (!i. 0 <= i /\ i < count ==> smt_seq_indexof x y (oidx i) <> -1)
Proof
  strip_tac >>
  `!p. 0 <= p /\ p <= &(LENGTH (x : 'a list)) /\ smt_seq_indexof x y p <> -1 ==>
       p < smt_seq_indexof x y p + &(LENGTH y) /\
       smt_seq_indexof x y p + &(LENGTH y) <= &(LENGTH x)` by metis_tac [cpc_seq_next_occurrence] >>
  qspecl_then [`\p. smt_seq_indexof (x : 'a list) y p + &(LENGTH y)`,
               `\p. smt_seq_indexof (x : 'a list) y p <> -1`, `LENGTH x`]
    mp_tac cpc_occurrence_prefix >>
  simp [cpc_seq_num_occur_def, cpc_seq_occur_index_def, LET_THM] >>
  strip_tac >> conj_tac >>
  gen_tac >> strip_tac >>
  `?j. i = &j` by metis_tac [INT_OF_NUM] >>
  fs []
QED

Theorem cpc_seq_occur_index_step[local]:
  0 <= i ==>
  cpc_seq_occur_index (x : 'a list) y (i + 1) =
  smt_seq_indexof x y (cpc_seq_occur_index x y i) + &(LENGTH y)
Proof
  strip_tac >>
  `Num (i + 1) = SUC (Num i)` by intLib.ARITH_TAC >>
  simp [cpc_seq_occur_index_def, FUNPOW_SUC]
QED

Theorem cpc_seq_extract_suffix[local]:
  0 <= p ==> smt_seq_extract (x : 'a list) p (&(LENGTH x)) = DROP (Num p) x
Proof
  strip_tac >>
  simp [smt_seq_extract_def] >>
  rw [] >> fs [DROP_LENGTH_TOO_LONG, TAKE_LENGTH_TOO_LONG, LENGTH_DROP] >>
  intLib.ARITH_TAC
QED

Theorem cpc_seq_replace_all_suffix_step[local]:
  y <> [] /\ 0 <= p /\ p <= &(LENGTH (x : 'a list)) /\
  smt_seq_indexof x y p <> -1 ==>
  let j = smt_seq_indexof x y p in
    smt_seq_replace_all (smt_seq_extract x p (&(LENGTH x))) y z =
    smt_seq_extract x p (j - p) ++
      (z ++ smt_seq_replace_all
        (smt_seq_extract x (j + &(LENGTH y)) (&(LENGTH x))) y z)
Proof
  simp [LET_THM] >> strip_tac >>
  mp_tac cpc_seq_indexof_cut >>
  simp [LET_THM] >>
  Cases_on `smt_seq_indexof_aux y 0 (DROP (Num p) x)` >> simp [] >>
  strip_tac >>
  rename1 `smt_seq_indexof x y p = p + &n` >>
  `(p + &n : int) - p = &n /\
   0 <= p + &n + &(LENGTH y) /\
   Num (p + &n + &(LENGTH y)) = n + LENGTH y + Num p` by intLib.ARITH_TAC >>
  `smt_seq_extract x p (&n) = TAKE n (DROP (Num p) x)` by
    (simp [smt_seq_extract_def] >> rw [] >> fs [DROP_LENGTH_TOO_LONG] >>
     intLib.ARITH_TAC) >>
  simp [cpc_seq_extract_suffix] >> PURE_REWRITE_TAC [ADD_ASSOC] >>
  qpat_x_assum `y <> []` (fn nonempty =>
    qpat_x_assum `smt_seq_indexof_aux y 0 (DROP (Num p) x) = SOME n` (fn found =>
      ACCEPT_TAC (PURE_REWRITE_RULE [DROP_DROP_T, ADD_ASSOC]
        (MATCH_MP (Q.SPECL [`DROP (Num p) x`, `y`, `z`, `n`]
          cpc_seq_replace_all_unfold) (CONJ nonempty found)))))
QED

Theorem cpc_seq_replace_all_result_step[local]:
  y <> [] /\ 0 <= i /\ i < cpc_seq_num_occur (x : 'a list) y ==>
  let p = cpc_seq_occur_index x y i in
  let j = smt_seq_indexof x y p in
    cpc_seq_replace_all_result x y z i =
    smt_seq_extract x p (j - p) ++
      (z ++ cpc_seq_replace_all_result x y z (i + 1))
Proof
  strip_tac >>
  mp_tac cpc_seq_occurrences >> simp [LET_THM] >> strip_tac >>
  `i <= cpc_seq_occur_index x y i /\ cpc_seq_occur_index x y i <= &(LENGTH x)` by
    (qpat_x_assum `!j. _ ==> _ /\ _` (qspec_then `i` mp_tac) >>
     `i <= cpc_seq_num_occur x y` by intLib.ARITH_TAC >> simp []) >>
  `0 <= cpc_seq_occur_index (x : 'a list) y i` by intLib.ARITH_TAC >>
  simp [LET_THM, cpc_seq_replace_all_result_def, cpc_seq_occur_index_step] >>
  PURE_REWRITE_TAC [APPEND_ASSOC] >>
  match_mp_tac (PURE_REWRITE_RULE [APPEND_ASSOC] (Q.INST [`p` |-> `cpc_seq_occur_index (x : 'a list) y i`]
    (expand_reduction cpc_seq_replace_all_suffix_step))) >>
  metis_tac []
QED

Theorem cpc_seq_replace_all_suffix_end[local]:
  0 <= p /\ p <= &(LENGTH (x : 'a list)) /\ smt_seq_indexof x y p = -1 ==>
  let tail = smt_seq_extract x p (&(LENGTH x)) in
    smt_seq_replace_all tail y z = tail
Proof
  simp [LET_THM] >> strip_tac >>
  mp_tac cpc_seq_indexof_cut >>
  simp [LET_THM, cpc_seq_extract_suffix] >>
  Cases_on `smt_seq_indexof_aux y 0 (DROP (Num p) x)` >> simp []
  >- metis_tac [smt_seq_replace_all_absent] >>
  strip_tac >> `F` by intLib.ARITH_TAC >> fs []
QED

Theorem seq_reduction_replace_all_aux[local]:
  let k = smt_seq_replace_all (x : 'a list) y z in
  let count = cpc_seq_num_occur x y in
  let result = cpc_seq_replace_all_result x y z in
  let oidx = cpc_seq_occur_index x y in
  if y = [] then k = x
  else count >= 0 /\
       k = result 0 /\
       result count = smt_seq_extract x (oidx count) (&(LENGTH x)) /\
       oidx 0 = 0 /\
       smt_seq_indexof x y (oidx count) = -1 /\
       (!i. let j = smt_seq_indexof x y (oidx i) in
            ~(i >= 0) \/ ~(i < count) \/
            j <> -1 /\
            result i = (smt_seq_extract x (oidx i) (j - oidx i) ++ z) ++
                         result (i + 1) /\
            oidx (i + 1) = j + &(LENGTH y))
Proof
  Cases_on `y = []` >> simp [smt_seq_replace_all_empty, LET_THM, INT_GE] >>
  mp_tac cpc_seq_occurrences >> simp [LET_THM] >> strip_tac >>
  simp [] >>
  `cpc_seq_occur_index (x : 'a list) y 0 = 0` by
    simp [cpc_seq_occur_index_def] >>
  `cpc_seq_replace_all_result x y z 0 = smt_seq_replace_all x y z` by
    simp [cpc_seq_replace_all_result_def, cpc_seq_extract_suffix] >>
  simp [] >>
  conj_tac
  >- (qabbrev_tac `p = cpc_seq_occur_index (x : 'a list) y (cpc_seq_num_occur x y)` >>
      `0 <= p /\ p <= &(LENGTH x)` by
        (qpat_x_assum `!j. _ ==> _ /\ _`
           (qspec_then `cpc_seq_num_occur x y` mp_tac) >>
         simp [] >> intLib.ARITH_TAC) >>
      simp [cpc_seq_replace_all_result_def] >>
      irule (expand_reduction cpc_seq_replace_all_suffix_end) >> simp []) >>
  gen_tac >> Cases_on `0 <= i` >> simp [] >>
  Cases_on `i < cpc_seq_num_occur x y` >> simp [] >>
  mp_tac cpc_seq_replace_all_result_step >>
  simp [LET_THM, cpc_seq_occur_index_step] >>
  PURE_REWRITE_TAC [APPEND_ASSOC] >> simp []
QED

Theorem seq_reduction_replace_all =
  GENL [``x : 'a list``, ``y : 'a list``, ``z : 'a list``]
    (expand_reduction seq_reduction_replace_all_aux)

Theorem cpc_str_replace_all_result_rep[local]:
  smtstr_rep (cpc_str_replace_all_result x y z i) =
  cpc_seq_replace_all_result (smtstr_rep x) (smtstr_rep y) (smtstr_rep z) i
Proof
  simp [cpc_str_replace_all_result_def, cpc_seq_replace_all_result_def,
        cpc_str_occur_index_def, smtstr_len_def, rep_extract,
        smtstr_rep_replace_all]
QED

Theorem string_reduction_replace_all_aux[local]:
  let k = smtstr_replace_all x y z in
  let count = cpc_str_num_occur x y in
  let result = cpc_str_replace_all_result x y z in
  let oidx = cpc_str_occur_index x y in
  if y = SmtStr [] then k = x
  else count >= 0 /\
       k = result 0 /\
       result count = smtstr_substr x (oidx count) (smtstr_len x) /\
       oidx 0 = 0 /\
       smtstr_indexof x y (oidx count) = -1 /\
       (!i. let j = smtstr_indexof x y (oidx i) in
            ~(i >= 0) \/ ~(i < count) \/
            j <> -1 /\
            result i = smtstr_concat
                         (smtstr_concat (smtstr_substr x (oidx i) (j - oidx i)) z)
                         (result (i + 1)) /\
            oidx (i + 1) = j + smtstr_len y)
Proof
  simp [LET_THM, cpc_str_num_occur_def, cpc_str_occur_index_def] >>
  transfer_reduction seq_reduction_replace_all
    [`smtstr_rep x`, `smtstr_rep y`, `smtstr_rep z`] >>
  simp [Excl "smtstr_rep_11", smtstr_rep_replace_all,
        cpc_str_replace_all_result_rep, smtstr_replace_all_empty_pattern]
QED

Theorem string_reduction_replace_all =
  GENL [``x : smtstr``, ``y : smtstr``, ``z : smtstr``]
    (expand_reduction string_reduction_replace_all_aux)

Definition cpc_re_at_def:
  cpc_re_at s r i m = smt_in_re (SmtStr (TAKE m (DROP i s))) r
End

Theorem cpc_shortest_re_aux[local]:
  !fuel s r start.
    case smtstr_shortest_re_aux r s start fuel of
      NONE => !m. start <= m /\ m <= start + fuel ==> ~cpc_re_at s r 0 m
    | SOME n =>
        start <= n /\ n <= start + fuel /\ cpc_re_at s r 0 n /\
        !m. start <= m /\ m < n ==> ~cpc_re_at s r 0 m
Proof
  Induct >> rpt gen_tac >>
  Cases_on `smt_in_re (SmtStr (TAKE start s)) r` >>
  simp [smtstr_shortest_re_aux_def, cpc_re_at_def]
  >- (rpt strip_tac >> `m = start` by decide_tac >> fs []) >>
  qpat_x_assum `!u v k. _` (qspecl_then [`s`, `r`, `SUC start`] mp_tac) >>
  Cases_on `smtstr_shortest_re_aux r s (SUC start) fuel` >>
  simp [cpc_re_at_def] >> strip_tac >> rpt strip_tac >> TRY decide_tac >>
  Cases_on `m = start` >> fs [] >>
  first_x_assum (qspec_then `m` mp_tac) >>
  impl_tac >- decide_tac >> simp []
QED

Theorem cpc_shortest_re[local]:
  case smtstr_shortest_re empty r s of
    NONE => !m. (empty \/ 0 < m) /\ m <= LENGTH s ==> ~cpc_re_at s r 0 m
  | SOME n =>
      (empty \/ 0 < n) /\ n <= LENGTH s /\ cpc_re_at s r 0 n /\
      !m. (empty \/ 0 < m) /\ m < n ==> ~cpc_re_at s r 0 m
Proof
  Cases_on `empty`
  >- (simp [smtstr_shortest_re_def] >>
      qspecl_then [`LENGTH s`, `s`, `r`, `0`] mp_tac cpc_shortest_re_aux >>
      simp []) >>
  Cases_on `s` >> simp [smtstr_shortest_re_def] >>
  qspecl_then [`LENGTH t`, `h::t`, `r`, `1`] mp_tac cpc_shortest_re_aux >>
  simp [ADD_CLAUSES, DECIDE ``1 <= n <=> 0 < n:num``] >>
  PURE_REWRITE_TAC [ADD1] >> simp []
QED

Theorem cpc_find_re_offset[local]:
  !s r empty n.
    smtstr_find_re_aux empty r n s =
      OPTION_MAP (\(i, m). (n + i, m)) (smtstr_find_re empty r s)
Proof
  Induct >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [smtstr_find_re_def] >>
  PURE_ONCE_REWRITE_TAC [smtstr_find_re_aux_def]
  >- (Cases_on `smtstr_shortest_re empty r []` >> simp []) >>
  Cases_on `smtstr_shortest_re empty r (h::s)` >> simp [] >>
  Cases_on `smtstr_find_re empty r s` >> simp [] >>
  Cases_on `x` >> simp [] >> decide_tac
QED

Theorem cpc_find_re[local]:
  !s r empty.
    case smtstr_find_re empty r s of
      NONE => !i m. i + m <= LENGTH s /\ (empty \/ 0 < m) ==>
                    ~cpc_re_at s r i m
    | SOME (i, n) =>
        i + n <= LENGTH s /\ (empty \/ 0 < n) /\ cpc_re_at s r i n /\
        (!j m. j < i /\ j + m <= LENGTH s /\ (empty \/ 0 < m) ==>
                ~cpc_re_at s r j m) /\
        (!m. m < n /\ (empty \/ 0 < m) ==> ~cpc_re_at s r i m)
Proof
  Induct >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [smtstr_find_re_def] >>
  PURE_ONCE_REWRITE_TAC [smtstr_find_re_aux_def]
  >- (mp_tac (Q.INST [`s` |-> `[]`] cpc_shortest_re) >>
      Cases_on `smtstr_shortest_re empty r []` >> simp [] >>
      metis_tac [ADD_EQ_0]) >>
  mp_tac (Q.INST [`s` |-> `h::s`] cpc_shortest_re) >>
  Cases_on `smtstr_shortest_re empty r (h::s)` >>
  simp [cpc_find_re_offset] >>
  TRY (metis_tac []) >>
  disch_tac >>
  first_x_assum (qspecl_then [`r`, `empty`] mp_tac) >>
  Cases_on `smtstr_find_re empty r s` >> simp [] >>
  TRY (Cases_on `x` >> simp [GSYM ADD1, ADD_CLAUSES, cpc_re_at_def]) >>
  strip_tac >>
  rpt conj_tac >>
  TRY (Cases) >>
  fs [cpc_re_at_def, ADD_CLAUSES] >>
  metis_tac [ADD_COMM]
QED

Theorem cpc_reat_substr[local]:
  i + m <= LENGTH (smtstr_rep s) ==>
  (cpc_re_at (smtstr_rep s) r i m <=>
   smt_in_re (smtstr_substr s (&i) (&m)) r)
Proof
  strip_tac >> Cases_on `m = 0` >> simp [cpc_re_at_def, smtstr_substr_def,
                                         smtstr_len_def] >>
  `i < LENGTH (smtstr_rep s)` by decide_tac >> simp []
QED

Theorem string_eager_indexof_re:
  !s r i. (smtstr_indexof_re s r i = -1 \/ smtstr_indexof_re s r i >= i) /\
          smtstr_indexof_re s r i <= smtstr_len s
Proof
  rpt gen_tac >>
  Cases_on `i < 0 \/ smtstr_len s < i` >>
  simp [smtstr_indexof_re_def, INT_GE, smtstr_len_def] >>
  TRY intLib.ARITH_TAC >>
  Cases_on `smtstr_find_re T r (DROP (Num i) (smtstr_rep s))` >> simp [] >>
  TRY intLib.ARITH_TAC >>
  Cases_on `x` >> simp [] >>
  `0 <= i /\ Num i <= LENGTH (smtstr_rep s) /\ &(Num i) = i`
    by (fs [smtstr_len_def] >> intLib.ARITH_TAC) >>
  mp_tac (Q.SPECL [`DROP (Num i) (smtstr_rep s)`, `r`, `T`] cpc_find_re) >>
  simp [LENGTH_DROP] >> strip_tac >>
  intLib.ARITH_TAC
QED

Theorem cpc_re_at_drop[local]:
  cpc_re_at (DROP a s) r i m = cpc_re_at s r (a + i) m
Proof
  simp [cpc_re_at_def, DROP_DROP_T, ADD_COMM]
QED

Theorem cpc_find_re_slice[local]:
  !s r a. a <= LENGTH (smtstr_rep s) ==>
    case smtstr_find_re T r (DROP a (smtstr_rep s)) of
      NONE =>
        !i m. a <= i /\ i + m <= LENGTH (smtstr_rep s) ==>
              ~smt_in_re (smtstr_substr s (&i) (&m)) r
    | SOME (j, n) =>
        a + j + n <= LENGTH (smtstr_rep s) /\
        smt_in_re (smtstr_substr s (&(a + j)) (&n)) r /\
        (!i m. a <= i /\ i < a + j /\ i + m <= LENGTH (smtstr_rep s) ==>
               ~smt_in_re (smtstr_substr s (&i) (&m)) r) /\
        (!m. m < n ==> ~smt_in_re (smtstr_substr s (&(a + j)) (&m)) r)
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`DROP a (smtstr_rep s)`, `r`, `T`] cpc_find_re) >>
  simp [cpc_re_at_drop, LENGTH_DROP] >>
  Cases_on `smtstr_find_re T r (DROP a (smtstr_rep s))`
  >- (simp [] >> strip_tac >> rpt strip_tac >>
      `a + (i - a) = i /\ i - a + m <= LENGTH (smtstr_rep s) - a`
        by decide_tac >>
      first_x_assum (qspecl_then [`i - a`, `m`] mp_tac) >>
      simp [cpc_reat_substr]) >>
  Cases_on `x` >> simp [] >> strip_tac >>
  `a + q + r' <= LENGTH (smtstr_rep s)` by decide_tac >>
  simp [] >>
  rpt conj_tac
  >- fs [cpc_reat_substr]
  >- (rpt strip_tac >>
      `a + (i - a) = i /\ i - a < q /\
       i - a + m <= LENGTH (smtstr_rep s) - a` by decide_tac >>
      first_x_assum (qspecl_then [`i - a`, `m`] mp_tac) >>
      simp [cpc_reat_substr]) >>
  rpt strip_tac >>
  `a + q + m <= LENGTH (smtstr_rep s)` by decide_tac >>
  first_x_assum (qspec_then `m` mp_tac) >> simp [cpc_reat_substr]
QED

Theorem cpc_indexof_re_earlier[local]:
  0 <= n /\
  (!i m. Num n <= i /\ (&i : int) < stop /\
         i + m <= LENGTH (smtstr_rep s) ==>
         ~smt_in_re (smtstr_substr s (&i) (&m)) r) ==>
  !i m. ~(n <= i) \/ ~(i < stop) \/ ~(0 < m) \/
        ~(m <= smtstr_len s - i) \/ ~smt_in_re (smtstr_substr s i m) r
Proof
  strip_tac >> rpt gen_tac >> CCONTR_TAC >>
  qpat_x_assum `~(_ \/ _)`
    (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
  `0 <= i /\ 0 <= m` by intLib.ARITH_TAC >>
  `?j. i = &j` by metis_tac [INT_OF_NUM] >>
  `?l. m = &l` by metis_tac [INT_OF_NUM] >>
  `&(Num n) = n` by simp [INT_OF_NUM] >>
  first_x_assum (qspecl_then [`j`, `l`] mp_tac) >>
  fs [smtstr_len_def] >>
  PURE_REWRITE_TAC [GSYM INT_LE, GSYM INT_ADD] >>
  intLib.ARITH_TAC
QED

Theorem string_reduction_indexof_re_aux[local]:
  let k = smtstr_indexof_re s r n in
  if n > smtstr_len s \/ 0 > n then k = -1
  else if smt_in_re (SmtStr []) r then k = n
  else
    (!i m. ~(i >= n) \/ ~(i < if k = -1 then smtstr_len s else k) \/
           ~(m > 0) \/ ~(m <= smtstr_len s - i) \/
           ~smt_in_re (smtstr_substr s i m) r) /\
    (k = -1 \/
     k >= n /\ ~(!m. ~(m >= 0) \/ ~(m <= smtstr_len s - k) \/
                      ~smt_in_re (smtstr_substr s k m) r))
Proof
  simp [LET_THM, INT_GE, INT_GT] >>
  IF_CASES_TAC
  >- (PURE_REWRITE_TAC [smtstr_indexof_re_def] >>
      `n < 0 \/ smtstr_len s < n` by metis_tac [] >> simp []) >>
  `0 <= n /\ n <= smtstr_len s /\ ~(n < 0 \/ smtstr_len s < n)`
    by intLib.ARITH_TAC >>
  IF_CASES_TAC
  >- (irule smtstr_indexof_re_nullable >> simp [] >> intLib.ARITH_TAC) >>
  `Num n <= LENGTH (smtstr_rep s) /\ &(Num n) = n`
    by (fs [smtstr_len_def] >> intLib.ARITH_TAC) >>
  mp_tac (Q.SPECL [`s`, `r`, `Num n`] cpc_find_re_slice) >>
  simp [smtstr_indexof_re_def] >>
  Cases_on `smtstr_find_re T r (DROP (Num n) (smtstr_rep s))`
  >- (simp [] >> strip_tac >>
      irule cpc_indexof_re_earlier >> simp []) >>
  Cases_on `x` >> simp [] >> strip_tac >>
  `n + (&q : int) <> -1 /\ n + (&q : int) = &(q + Num n)`
    by intLib.ARITH_TAC >>
  simp [] >> conj_tac
  >- (irule cpc_indexof_re_earlier >> simp []) >>
  qexists `&r'` >> simp [smtstr_len_def] >>
  intLib.ARITH_TAC
QED

Theorem string_reduction_indexof_re =
  GENL [``s : smtstr``, ``r : reglan``, ``n : int``]
    (expand_reduction string_reduction_indexof_re_aux)

(* Occurrence skolems always use the shortest nonempty search. Eo also
   names these witnesses in single replacement, which permits empty matches
   and therefore needs a checked agreement condition. *)
Definition cpc_re_tail_match_def:
  cpc_re_tail_match s r p =
    smtstr_find_re F r (DROP (Num p) (smtstr_rep s))
End

Definition cpc_re_match_end_def:
  cpc_re_match_end s r (p : int) =
    case cpc_re_tail_match s r p of
      NONE => p
    | SOME (j, m) => p + &(j + m)
End

Definition cpc_occur_index_re_def:
  cpc_occur_index_re s r (i : int) =
    FUNPOW (cpc_re_match_end s r) (Num i) 0
End

Definition cpc_num_occur_re_def:
  cpc_num_occur_re s r =
    &(LEAST i. cpc_re_tail_match s r (cpc_occur_index_re s r (&i)) = NONE)
    : int
End

Definition cpc_replace_all_result_re_def:
  cpc_replace_all_result_re s r z i =
    smtstr_replace_re_all
      (smtstr_substr s (cpc_occur_index_re s r i) (smtstr_len s)) r z
End

Theorem cpc_re_nonempty_domain[local]:
  !fuel s r start. 0 < start /\ start + fuel <= LENGTH s /\
    EVERY (\d. d <= 196607) s ==>
    smtstr_shortest_re_aux (reglan_diff r (reglan_to_re (SmtStr [])))
      s start fuel =
    smtstr_shortest_re_aux r s start fuel
Proof
  Induct >> rpt strip_tac >>
  `TAKE start s <> []` by (Cases_on `s` >> Cases_on `start` >> fs []) >>
  `EVERY (\d. d <= 196607) (TAKE start s)` by simp [EVERY_TAKE] >>
  simp [smtstr_shortest_re_aux_def, smt_in_re_def,
        smtstr_eq_SmtStr, smtstr_rep_def] >>
  first_x_assum irule >> intLib.ARITH_TAC
QED

Theorem cpc_shortest_re_nonempty[local]:
  EVERY (\d. d <= 196607) s ==>
  smtstr_shortest_re T (reglan_diff r (reglan_to_re (SmtStr []))) s =
  smtstr_shortest_re F r s
Proof
  Cases_on `s` >>
  simp [smtstr_shortest_re_def, Once smtstr_shortest_re_aux_def,
        smt_in_re_def, cpc_re_nonempty_domain]
QED

Theorem cpc_find_re_nonempty[local]:
  !s i. EVERY (\d. d <= 196607) s ==>
  smtstr_find_re_aux T (reglan_diff r (reglan_to_re (SmtStr []))) i s =
  smtstr_find_re_aux F r i s
Proof
  Induct >> simp [smtstr_find_re_aux_def, cpc_shortest_re_nonempty] >>
  rpt strip_tac >>
  Cases_on `smtstr_shortest_re F r (h::s)` >>
  simp [cpc_shortest_re_nonempty]
QED

Theorem cpc_re_indexof_nonempty[local]:
  0 <= p /\ p <= smtstr_len s ==>
  smtstr_indexof_re s (reglan_diff r (reglan_to_re (SmtStr []))) p =
  case cpc_re_tail_match s r p of NONE => -1 | SOME (j, m) => p + &j
Proof
  strip_tac >>
  simp [smtstr_indexof_re_def, cpc_re_tail_match_def, smtstr_find_re_def,
        cpc_find_re_nonempty, EVERY_DROP] >>
  intLib.ARITH_TAC
QED

Theorem cpc_re_match_end_bound[local]:
  0 <= p /\ p <= smtstr_len s /\ cpc_re_tail_match s r p <> NONE ==>
  p < cpc_re_match_end s r p /\ cpc_re_match_end s r p <= smtstr_len s
Proof
  strip_tac >>
  `Num p <= LENGTH (smtstr_rep s) /\ &(Num p) = p`
    by (fs [smtstr_len_def] >> intLib.ARITH_TAC) >>
  mp_tac (Q.SPECL [`DROP (Num p) (smtstr_rep s)`, `r`, `F`] cpc_find_re) >>
  fs [cpc_re_match_end_def, cpc_re_tail_match_def] >>
  Cases_on `smtstr_find_re F r (DROP (Num p) (smtstr_rep s))` >> fs [] >>
  Cases_on `x` >> simp [smtstr_len_def, LENGTH_DROP] >>
  strip_tac >> intLib.ARITH_TAC
QED

Theorem cpc_re_occurrences[local]:
  let oidx = cpc_occur_index_re s r in
  let count = cpc_num_occur_re s r in
    0 <= count /\ count <= smtstr_len s /\
    cpc_re_tail_match s r (oidx count) = NONE /\
    (!i. 0 <= i /\ i <= count ==> i <= oidx i /\ oidx i <= smtstr_len s) /\
    (!i. 0 <= i /\ i < count ==> cpc_re_tail_match s r (oidx i) <> NONE)
Proof
  `!p. 0 <= p /\ p <= &(LENGTH (smtstr_rep s)) /\
       cpc_re_tail_match s r p <> NONE ==>
       p < cpc_re_match_end s r p /\
       cpc_re_match_end s r p <= &(LENGTH (smtstr_rep s))`
    by metis_tac [smtstr_len_def, cpc_re_match_end_bound] >>
  qspecl_then [`cpc_re_match_end s r`,
               `\p. cpc_re_tail_match s r p <> NONE`,
               `LENGTH (smtstr_rep s)`] mp_tac cpc_occurrence_prefix >>
  simp [cpc_num_occur_re_def, cpc_occur_index_re_def, smtstr_len_def,
        LET_THM] >>
  strip_tac >> conj_tac >>
  gen_tac >> strip_tac >>
  `?j. i = &j` by metis_tac [INT_OF_NUM] >>
  fs []
QED

Theorem cpc_occur_index_re_step[local]:
  0 <= i ==>
  cpc_occur_index_re s r (i + 1) =
  cpc_re_match_end s r (cpc_occur_index_re s r i)
Proof
  strip_tac >>
  `Num (i + 1) = SUC (Num i)` by intLib.ARITH_TAC >>
  simp [cpc_occur_index_re_def, FUNPOW_SUC]
QED

Theorem cpc_shortest_re_without_empty[local]:
  ~smt_in_re (SmtStr []) r ==>
  smtstr_shortest_re T r s = smtstr_shortest_re F r s
Proof
  Cases_on `s` >>
  simp [smtstr_shortest_re_def, Once smtstr_shortest_re_aux_def]
QED

Theorem cpc_re_without_empty[local]:
  !s start. ~smt_in_re (SmtStr []) r ==>
    smtstr_find_re_aux T r start s = smtstr_find_re_aux F r start s
Proof
  Induct >> simp [smtstr_find_re_aux_def, cpc_shortest_re_without_empty] >>
  rpt strip_tac >>
  Cases_on `smtstr_shortest_re F r (h::s)` >>
  simp [cpc_shortest_re_without_empty]
QED

Theorem cpc_find_re_nullable[local]:
  smt_in_re (SmtStr []) r ==> smtstr_find_re T r ds = SOME (0, 0)
Proof
  Cases_on `ds` >>
  simp [smtstr_find_re_def, smtstr_find_re_aux_def, smtstr_shortest_re_def,
        Once smtstr_shortest_re_aux_def]
QED

Theorem cpc_re_first_end[local]:
  (~smt_in_re (SmtStr []) r \/ cpc_occur_index_re s r 1 = 0) /\
  smtstr_find_re T r (smtstr_rep s) = SOME (j, m) ==>
  cpc_occur_index_re s r 1 = &(j + m)
Proof
  disch_tac >>
  Cases_on `smt_in_re (SmtStr []) r`
  >- (imp_res_tac cpc_find_re_nullable >> fs []) >>
  `smtstr_find_re F r (smtstr_rep s) = SOME (j, m)` by
    fs [smtstr_find_re_def, cpc_re_without_empty] >>
  simp [cpc_occur_index_re_def, cpc_re_match_end_def, cpc_re_tail_match_def]
QED

Theorem cpc_smtstr_rep_slice[local]:
  i + m <= LENGTH (smtstr_rep s) ==>
  smtstr_rep (smtstr_substr s (&i) (&m)) = TAKE m (DROP i (smtstr_rep s))
Proof
  strip_tac >> Cases_on `m = 0` >>
  simp [smtstr_rep_substr, smtstr_len_def] >>
  `i < LENGTH (smtstr_rep s)` by decide_tac >> simp []
QED

Theorem cpc_smtstr_rep_suffix[local]:
  i <= LENGTH (smtstr_rep s) ==>
  smtstr_rep (smtstr_substr s (&i) (smtstr_len s - &i)) =
  DROP i (smtstr_rep s)
Proof
  PURE_REWRITE_TAC [rep_extract, smtstr_len_def] >>
  metis_tac [seq_extract_cut, INT_LE, INT_POS, NUM_OF_INT]
QED

Theorem cpc_smtstr_split_slice[local]:
  j + m <= LENGTH (smtstr_rep s) ==>
  s = smtstr_concat (smtstr_substr s 0 (&j))
        (smtstr_concat (smtstr_substr s (&j) (&m))
          (smtstr_substr s (&(j + m)) (smtstr_len s - &(j + m))))
Proof
  strip_tac >>
  `j <= LENGTH (smtstr_rep s)` by
    metis_tac [LESS_EQ_TRANS, LESS_EQ_ADD] >>
  PURE_ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [Excl "smtstr_rep_11", smtstr_rep_concat, smtstr_substr_prefix,
        smtstr_rep_def, EVERY_TAKE, cpc_smtstr_rep_slice,
        cpc_smtstr_rep_suffix] >>
  `DROP (j + m) (smtstr_rep s) = DROP m (DROP j (smtstr_rep s))` by
    simp [DROP_DROP_T, ADD_COMM] >>
  qpat_x_assum `DROP (j + m) (smtstr_rep s) = _` (fn th =>
    PURE_REWRITE_TAC [th, GSYM APPEND_ASSOC, TAKE_DROP]) >> simp []
QED

Theorem string_reduction_replace_re_aux[local]:
  (~smt_in_re (SmtStr []) r \/ cpc_occur_index_re s r 1 = 0) ==>
  let k = smtstr_replace_re s r z in
  let start = smtstr_indexof_re s r 0 in
  let stop = cpc_occur_index_re s r 1 in
  let pre = smtstr_substr s 0 start in
  let hit = smtstr_substr s start (stop - start) in
  let post = smtstr_substr s stop (smtstr_len s - stop) in
  if start = -1 then k = s
  else s = smtstr_concat (smtstr_concat pre hit) post /\
       smtstr_len pre = start /\
       (!m. ~(m >= 0) \/ ~(m < smtstr_len hit) \/
            ~smt_in_re (smtstr_substr hit 0 m) r) /\
       smt_in_re hit r /\
       k = smtstr_concat (smtstr_concat pre z) post
Proof
  PURE_REWRITE_TAC [smtstr_concat_assoc] >>
  simp [LET_THM, INT_GE, smtstr_indexof_re_def, smtstr_len_def] >> disch_tac >>
  Cases_on `smtstr_find_re T r (smtstr_rep s)` >>
  simp [smtstr_replace_re_def, smtstr_replace_re_raw_def] >>
  Cases_on `x` >> simp [] >>
  `cpc_occur_index_re s r 1 = &(q + r')` by metis_tac [cpc_re_first_end] >>
  `(&(q + r') : int) - &q = &r'` by (simp [GSYM INT_ADD] >> intLib.ARITH_TAC) >>
  mp_tac (Q.SPECL [`smtstr_rep s`, `r`, `T`] cpc_find_re) >>
  simp [] >> strip_tac >>
  `q <= LENGTH (smtstr_rep s)` by decide_tac >>
  `smtstr_rep (smtstr_substr s 0 (&q)) = TAKE q (smtstr_rep s)` by
    simp [smtstr_substr_prefix, smtstr_rep_def, EVERY_TAKE] >>
  `smtstr_rep (smtstr_substr s (&q) (&r')) =
      TAKE r' (DROP q (smtstr_rep s))` by simp [cpc_smtstr_rep_slice] >>
  `smtstr_rep (smtstr_substr s (&(q + r')) (smtstr_len s - &(q + r'))) =
    DROP (q + r') (smtstr_rep s)` by simp [cpc_smtstr_rep_suffix] >>
  `r' <= LENGTH (DROP q (smtstr_rep s))` by
    (simp [LENGTH_DROP] >> decide_tac) >>
  `smtstr_len (smtstr_substr s (&q) (&r')) = &r'` by
    simp [smtstr_len_def] >>
  `smt_in_re (smtstr_substr s (&q) (&r')) r` by metis_tac [cpc_reat_substr] >>
  simp [GSYM smtstr_len_def, cpc_smtstr_split_slice] >>
  conj_tac
  >- (PURE_REWRITE_TAC [GSYM IMP_DISJ_THM] >> rpt strip_tac >>
      `?l. m = &l` by metis_tac [INT_OF_NUM] >>
      fs [] >>
      `l <= r'` by decide_tac >>
      first_x_assum (qspec_then `l` mp_tac) >>
      fs [smtstr_substr_prefix, cpc_re_at_def, TAKE_TAKE_T] >>
      qpat_x_assum `smt_in_re (SmtStr (TAKE l (smtstr_rep _))) r` mp_tac >>
      simp [TAKE_TAKE_T]) >>
  PURE_ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [Excl "smtstr_rep_11", smtstr_rep_concat, smtstr_rep_def,
        EVERY_TAKE, EVERY_DROP, EVERY_APPEND] >>
  PURE_REWRITE_TAC [APPEND_ASSOC] >> simp []
QED

Theorem string_reduction_replace_re =
  GENL [``s : smtstr``, ``r : reglan``, ``z : smtstr``]
    (expand_reduction string_reduction_replace_re_aux)

Theorem cpc_replace_re_all_fuel[local]:
  !fuel s other.
    LENGTH s <= fuel /\ LENGTH s <= other ==>
    smtstr_replace_re_all_aux fuel s r u =
    smtstr_replace_re_all_aux other s r u
Proof
  Induct >> rpt strip_tac
  >- (fs [LENGTH_EQ_0] >> Cases_on `other` >>
      simp [smtstr_replace_re_all_aux_def, smtstr_find_re_def,
            smtstr_find_re_aux_def, smtstr_shortest_re_def]) >>
  Cases_on `other`
  >- (fs [LENGTH_EQ_0] >>
      simp [smtstr_replace_re_all_aux_def, smtstr_find_re_def,
            smtstr_find_re_aux_def, smtstr_shortest_re_def]) >>
  simp [smtstr_replace_re_all_aux_def] >>
  mp_tac (Q.SPECL [`s`, `r`, `F`] cpc_find_re) >>
  Cases_on `smtstr_find_re F r s` >> simp [] >>
  Cases_on `x` >> simp [] >> strip_tac >>
  first_x_assum irule >> simp [LENGTH_DROP] >> decide_tac
QED

Theorem cpc_replace_re_all_valid[local]:
  !fuel s. EVERY P s /\ EVERY P u ==>
    EVERY P (smtstr_replace_re_all_aux fuel s r u)
Proof
  Induct >> simp [smtstr_replace_re_all_aux_def] >>
  rpt strip_tac >>
  Cases_on `smtstr_find_re F r s` >> simp [] >>
  Cases_on `x` >> simp [EVERY_TAKE, EVERY_DROP]
QED

Theorem cpc_rep_replace_re_all[local]:
  smtstr_rep (smtstr_replace_re_all s r z) =
  smtstr_replace_re_all_aux (LENGTH (smtstr_rep s)) (smtstr_rep s) r
    (smtstr_rep z)
Proof
  simp [smtstr_replace_re_all_def, smtstr_rep_def, cpc_replace_re_all_valid]
QED

Theorem cpc_re_tail_substr[local]:
  0 <= p ==>
  smtstr_rep (smtstr_substr s p (smtstr_len s)) = DROP (Num p) (smtstr_rep s)
Proof
  simp [smtstr_len_def, rep_extract, cpc_seq_extract_suffix]
QED

Theorem cpc_replace_re_all_unfold[local]:
  case smtstr_find_re F r (smtstr_rep s) of
    NONE => smtstr_replace_re_all s r z = s
  | SOME (j, m) =>
      smtstr_replace_re_all s r z =
      smtstr_concat (smtstr_substr s 0 (&j))
        (smtstr_concat z (smtstr_replace_re_all
          (smtstr_substr s (&(j + m)) (smtstr_len s)) r z))
Proof
  mp_tac (Q.SPECL [`smtstr_rep s`, `r`, `F`] cpc_find_re) >>
  Cases_on `smtstr_find_re F r (smtstr_rep s)`
  >- (Cases_on `LENGTH (smtstr_rep s)` >>
      simp [smtstr_replace_re_all_def, smtstr_replace_re_all_aux_def]) >>
  Cases_on `x` >> simp [] >> strip_tac >>
  Cases_on `LENGTH (smtstr_rep s)` >> fs [] >>
  `smtstr_replace_re_all_aux n (DROP (q + r') (smtstr_rep s)) r
     (smtstr_rep z) =
    smtstr_replace_re_all_aux (LENGTH (DROP (q + r') (smtstr_rep s)))
     (DROP (q + r') (smtstr_rep s)) r (smtstr_rep z)` by
    (irule cpc_replace_re_all_fuel >> simp [LENGTH_DROP] >> decide_tac) >>
  PURE_ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [Excl "smtstr_rep_11", smtstr_rep_concat, cpc_rep_replace_re_all,
        smtstr_replace_re_all_aux_def, cpc_re_tail_substr,
        smtstr_substr_prefix, smtstr_rep_def, EVERY_TAKE]
QED

Theorem cpc_smtstr_rep_at[local]:
  0 <= p ==>
  smtstr_rep (smtstr_substr s p (&m)) = TAKE m (DROP (Num p) (smtstr_rep s))
Proof
  strip_tac >>
  `~(p < 0)` by intLib.ARITH_TAC >>
  simp [rep_extract, smt_seq_extract_def] >>
  rw [] >> simp [DROP_LENGTH_TOO_LONG]
QED

Theorem cpc_re_result_step[local]:
  0 <= p /\ cpc_re_tail_match s r p = SOME (j, m) ==>
  let tail = smtstr_substr s p (smtstr_len s) in
  let next = smtstr_substr s (p + &(j + m)) (smtstr_len s) in
    smtstr_replace_re_all tail r z =
    smtstr_concat (smtstr_substr s p (&j))
      (smtstr_concat z (smtstr_replace_re_all next r z))
Proof
  simp [LET_THM] >> strip_tac >>
  qabbrev_tac `tail = smtstr_substr s p (smtstr_len s)` >>
  `smtstr_rep tail = DROP (Num p) (smtstr_rep s)` by
    simp [Abbr `tail`, cpc_re_tail_substr] >>
  `smtstr_find_re F r (smtstr_rep tail) = SOME (j, m)` by
    fs [cpc_re_tail_match_def] >>
  `smtstr_substr tail 0 (&j) = smtstr_substr s p (&j)` by
    (PURE_ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
     simp [Excl "smtstr_rep_11", cpc_smtstr_rep_at]) >>
  `0 <= p + (&(j + m) : int) /\
   Num (p + (&(j + m) : int)) = j + m + Num p` by intLib.ARITH_TAC >>
  `smtstr_substr tail (&(j + m)) (smtstr_len tail) =
    smtstr_substr s (p + &(j + m)) (smtstr_len s)` by
    (PURE_ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
     simp [Excl "smtstr_rep_11", cpc_re_tail_substr, DROP_DROP_T]) >>
  mp_tac (Q.INST [`s` |-> `tail`] cpc_replace_re_all_unfold) >>
  simp []
QED

Theorem cpc_re_match_evidence[local]:
  0 <= p /\ p <= smtstr_len s /\ cpc_re_tail_match s r p = SOME (j,m) ==>
  let start = p + &j in
    0 < (&m : int) /\
    smt_in_re (smtstr_substr s start (&m))
      (reglan_diff r (reglan_to_re (SmtStr []))) /\
    !l. ~(0 < l) \/ ~(l < &m) \/ ~smt_in_re (smtstr_substr s start l) r
Proof
  simp [LET_THM] >> strip_tac >>
  `Num p <= LENGTH (smtstr_rep s)` by
    (fs [smtstr_len_def] >> intLib.ARITH_TAC) >>
  `p + (&j : int) = &(j + Num p)` by intLib.ARITH_TAC >>
  mp_tac (Q.SPECL [`DROP (Num p) (smtstr_rep s)`, `r`, `F`] cpc_find_re) >>
  fs [cpc_re_tail_match_def, cpc_re_at_drop, LENGTH_DROP] >> strip_tac >>
  `j + Num p + m <= LENGTH (smtstr_rep s)` by decide_tac >>
  `m <= LENGTH (DROP (j + Num p) (smtstr_rep s))` by
    (simp [LENGTH_DROP] >> decide_tac) >>
  `smtstr_len (smtstr_substr s (&(j + Num p)) (&m)) = &m` by
    simp [smtstr_len_def, cpc_smtstr_rep_slice] >>
  `smtstr_substr s (&(j + Num p)) (&m) <> SmtStr []` by
    metis_tac [smtstr_len_eq_zero, INT_INJ, INT_0, NOT_ZERO_LT_ZERO] >>
  simp [smt_in_re_def] >>
  conj_tac
  >- metis_tac [cpc_reat_substr] >>
  PURE_REWRITE_TAC [GSYM IMP_DISJ_THM] >> rpt strip_tac >>
  `0 <= l` by intLib.ARITH_TAC >>
  `?b. l = &b` by metis_tac [INT_OF_NUM] >>
  fs [] >>
  `j + Num p + b <= LENGTH (smtstr_rep s)` by decide_tac >>
  first_x_assum (qspec_then `b` mp_tac) >>
  fs [cpc_reat_substr]
QED

Theorem cpc_re_replace_all_step[local]:
  0 <= i /\ i < cpc_num_occur_re s r ==>
  let rn = reglan_diff r (reglan_to_re (SmtStr [])) in
  let p = cpc_occur_index_re s r i in
  let j = smtstr_indexof_re s rn p in
  let m = cpc_occur_index_re s r (i + 1) - j in
    0 < m /\ smt_in_re (smtstr_substr s j m) rn /\
    (!l. ~(0 < l) \/ ~(l < m) \/ ~smt_in_re (smtstr_substr s j l) r) /\
    cpc_replace_all_result_re s r z i =
      smtstr_concat (smtstr_substr s p (j - p))
        (smtstr_concat z (cpc_replace_all_result_re s r z (i + 1)))
Proof
  simp [LET_THM] >> strip_tac >>
  mp_tac cpc_re_occurrences >> simp [LET_THM] >> strip_tac >>
  qabbrev_tac `p = cpc_occur_index_re s r i` >>
  `0 <= p /\ p <= smtstr_len s` by
    (qpat_x_assum `!u. _ ==> _ /\ _` (qspec_then `i` mp_tac) >>
     `i <= cpc_num_occur_re s r` by intLib.ARITH_TAC >>
     simp [] >> intLib.ARITH_TAC) >>
  `cpc_re_tail_match s r p <> NONE` by simp [Abbr `p`] >>
  Cases_on `cpc_re_tail_match s r p` >> fs [] >>
  Cases_on `x` >>
  `cpc_occur_index_re s r (i + 1) = p + &(q + r')` by
    simp [cpc_occur_index_re_step, cpc_re_match_end_def, Abbr `p`] >>
  simp [cpc_re_indexof_nonempty] >>
  `p + (&(q + r') : int) - (p + &q) = &r'` by intLib.ARITH_TAC >>
  `p + (&q : int) - p = &q` by intLib.ARITH_TAC >>
  simp [] >>
  mp_tac (Q.INST [`m` |-> `r'`, `j` |-> `q`] cpc_re_match_evidence) >>
  simp [LET_THM] >>
  mp_tac (Q.INST [`m` |-> `r'`, `j` |-> `q`] cpc_re_result_step) >>
  simp [LET_THM, cpc_replace_all_result_re_def, Abbr `p`]
QED

Theorem cpc_re_replace_all_end[local]:
  0 <= p /\ cpc_re_tail_match s r p = NONE ==>
  let tail = smtstr_substr s p (smtstr_len s) in
    smtstr_replace_re_all tail r z = tail /\
    smtstr_indexof_re tail (reglan_diff r (reglan_to_re (SmtStr []))) 0 = -1
Proof
  simp [LET_THM] >> strip_tac >>
  qabbrev_tac `tail = smtstr_substr s p (smtstr_len s)` >>
  `smtstr_rep tail = DROP (Num p) (smtstr_rep s)` by
    simp [Abbr `tail`, cpc_re_tail_substr] >>
  `smtstr_find_re F r (smtstr_rep tail) = NONE` by
    fs [cpc_re_tail_match_def] >>
  `0 <= smtstr_len tail` by simp [smtstr_len_def] >>
  mp_tac (Q.INST [`s` |-> `tail`] cpc_replace_re_all_unfold) >>
  fs [cpc_re_indexof_nonempty, cpc_re_tail_match_def]
QED

Theorem string_reduction_replace_re_all_aux[local]:
  let k = smtstr_replace_re_all s r z in
  let r' = reglan_diff r (reglan_to_re (SmtStr [])) in
  let count = cpc_num_occur_re s r in
  let result = cpc_replace_all_result_re s r z in
  let oidx = cpc_occur_index_re s r in
  let tail = smtstr_substr s (oidx count) (smtstr_len s) in
  if smtstr_indexof_re s r' 0 = -1 then k = s
  else count > 0 /\
       k = result 0 /\
       result count = tail /\
       oidx 0 = 0 /\
       smtstr_indexof_re tail r' 0 = -1 /\
       (!i. let p = oidx i in
            let j = smtstr_indexof_re s r' p in
            let m = oidx (i + 1) - j in
            ~(i >= 0) \/ ~(i < count) \/
            m > 0 /\ smt_in_re (smtstr_substr s j m) r' /\
            (!l. ~(l > 0) \/ ~(l < m) \/
                 ~smt_in_re (smtstr_substr s j l) r) /\
            result i = smtstr_concat
                         (smtstr_concat (smtstr_substr s p (j - p)) z)
                         (result (i + 1)))
Proof
  PURE_REWRITE_TAC [smtstr_concat_assoc] >>
  simp [LET_THM, INT_GE, INT_GT] >>
  `0 <= smtstr_len s` by simp [smtstr_len_def] >>
  `cpc_occur_index_re s r 0 = 0` by simp [cpc_occur_index_re_def] >>
  simp [cpc_re_indexof_nonempty] >>
  Cases_on `cpc_re_tail_match s r 0`
  >- (simp [] >>
      mp_tac (Q.INST [`p` |-> `0`] cpc_re_replace_all_end) >>
      simp [LET_THM, smtstr_substr_full]) >>
  Cases_on `x` >> simp [] >>
  mp_tac cpc_re_occurrences >> simp [LET_THM] >> strip_tac >>
  `cpc_num_occur_re s r <> 0` by
    (strip_tac >>
     qpat_x_assum `cpc_re_tail_match s r _ = NONE` mp_tac >>
     simp []) >>
  `0 < cpc_num_occur_re s r` by intLib.ARITH_TAC >>
  qabbrev_tac `last = cpc_occur_index_re s r (cpc_num_occur_re s r)` >>
  `0 <= last` by
    (qpat_x_assum `!u. _ ==> _ /\ _`
       (qspec_then `cpc_num_occur_re s r` mp_tac) >>
     simp [] >> intLib.ARITH_TAC) >>
  mp_tac (Q.INST [`p` |-> `last`] cpc_re_replace_all_end) >>
  simp [LET_THM, cpc_replace_all_result_re_def, smtstr_substr_full] >>
  strip_tac >> simp [] >>
  gen_tac >> Cases_on `0 <= i` >> simp [] >>
  Cases_on `i < cpc_num_occur_re s r` >> simp [] >>
  mp_tac cpc_re_replace_all_step >>
  simp [LET_THM, cpc_replace_all_result_re_def]
QED

Theorem string_reduction_replace_re_all =
  GENL [``s : smtstr``, ``r : reglan``, ``z : smtstr``]
    (expand_reduction string_reduction_replace_re_all_aux)
