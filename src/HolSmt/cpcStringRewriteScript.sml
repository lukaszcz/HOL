Theory cpcStringRewrite
Ancestors
  smtstring HolSmt
Libs
  intLib

Theorem str_indexof_re_none:
  smtstr_indexof_re s reglan_none n = -1
Proof
  simp [smtstr_indexof_re_none]
QED

Theorem str_indexof_re_emp_re:
  (smt_in_re (SmtStr []) r = T) /\
  ((smtstr_len s >= n) = T) /\ ((n >= -1) = T) ==>
  smtstr_indexof_re s r n = n
Proof
  simp [integerTheory.int_ge, smtstr_indexof_re_nullable]
QED

Theorem str_to_lower_concat:
  smtstr_to_lower (smtstr_concat (smtstr_concat s t) u) =
  smtstr_concat (smtstr_to_lower s) (smtstr_to_lower (smtstr_concat t u))
Proof
  REWRITE_TAC [smtstr_concat_assoc] >>
  CONV_TAC (LHS_CONV (REWR_CONV smtstr_to_lower_concat)) >> REFL_TAC
QED

Theorem str_to_upper_concat:
  smtstr_to_upper (smtstr_concat (smtstr_concat s t) u) =
  smtstr_concat (smtstr_to_upper s) (smtstr_to_upper (smtstr_concat t u))
Proof
  REWRITE_TAC [smtstr_concat_assoc] >>
  CONV_TAC (LHS_CONV (REWR_CONV smtstr_to_upper_concat)) >> REFL_TAC
QED

Theorem str_to_lower_upper:
  smtstr_to_lower (smtstr_to_upper s) = smtstr_to_lower s
Proof
  simp [smtstr_to_lower_upper]
QED

Theorem str_to_upper_lower:
  smtstr_to_upper (smtstr_to_lower s) = smtstr_to_upper s
Proof
  simp [smtstr_to_upper_lower]
QED

Theorem str_to_lower_len:
  smtstr_len (smtstr_to_lower s) = smtstr_len s
Proof
  simp [smtstr_len_to_lower]
QED

Theorem str_to_upper_len:
  smtstr_len (smtstr_to_upper s) = smtstr_len s
Proof
  simp [smtstr_len_to_upper]
QED

Theorem str_to_lower_from_int:
  smtstr_to_lower (smtstr_from_int n) = smtstr_from_int n
Proof
  simp [smtstr_to_lower_from_int]
QED

Theorem str_to_upper_from_int:
  smtstr_to_upper (smtstr_from_int n) = smtstr_from_int n
Proof
  simp [smtstr_to_upper_from_int]
QED

Theorem str_substr_combine1 =
  CONJ smt_seq_extract_combine_right smtstr_substr_combine_right

Theorem str_substr_combine2 =
  CONJ smt_seq_extract_combine_left smtstr_substr_combine_left

Theorem str_substr_combine3 =
  CONJ smt_seq_extract_combine_inner_bound smtstr_substr_combine_inner_bound

Theorem str_substr_combine4 =
  CONJ smt_seq_extract_combine_actual_bound smtstr_substr_combine_actual_bound

Theorem str_prefixof_elim =
  CONJ smt_seq_prefix_extract smtstr_prefixof_substr

Theorem str_suffixof_elim =
  CONJ smt_seq_suffix_extract smtstr_suffixof_substr

Theorem str_at_elim = CONJ smt_seq_at_extract smtstr_at_def

Theorem seq_len_rev:
  (&LENGTH (REVERSE (x : 'a list)) : int) = &LENGTH x
Proof
  simp []
QED

Theorem seq_rev_rev:
  REVERSE (REVERSE (x : 'a list)) = x
Proof
  simp []
QED

Theorem seq_rev_concat:
  REVERSE (x ++ y ++ z : 'a list) = REVERSE z ++ REVERSE (x ++ y)
Proof
  simp [listTheory.REVERSE_APPEND, listTheory.APPEND_ASSOC]
QED

Theorem seq_len_unit:
  (&LENGTH [x : 'a] : int) = 1
Proof
  simp []
QED

Theorem seq_nth_unit = smt_seq_nth_unit

Theorem seq_rev_unit:
  REVERSE [x : 'a] = [x]
Proof
  simp []
QED

Theorem string_laws = LIST_CONJ
  [str_indexof_re_none, str_indexof_re_emp_re, str_to_lower_concat,
   str_to_upper_concat, str_to_lower_upper, str_to_upper_lower,
   str_to_lower_len, str_to_upper_len, str_to_lower_from_int,
   str_to_upper_from_int,
   str_substr_combine1, str_substr_combine2, str_substr_combine3,
   str_substr_combine4, str_prefixof_elim, str_suffixof_elim, str_at_elim,
   seq_len_rev, seq_rev_rev, seq_rev_concat, seq_len_unit, seq_nth_unit,
   seq_rev_unit]
