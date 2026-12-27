(* Copyright (c) 2026 The HOL4 contributors. *)

Theory smtfloatWordDiv
Ancestors
  smtfloatWordMul integer integer_word real binary_ieee smtfloat
  smtfloatReplay smtfloatReplayEncodeWord smtfloatRound smtfloatWordRound
  words bit arithmetic
Libs
  wordsLib intLib realLib

val _ = intLib.deprecate_int ();

(* A nonzero remainder of a scaled division is visible in the low quotient
   bits, provided their range is at least as large as the divisor. *)
Theorem smtfp_div_sticky:
  j <= k /\ 0 < b /\ b <= 2 ** j /\ (a * 2 ** k) MOD b <> 0 ==>
  ((a * 2 ** k) DIV b) MOD 2 ** j <> 0
Proof
  strip_tac >>
  qabbrev_tac `n = a * 2 ** k` >>
  qabbrev_tac `r = n MOD b` >>
  strip_tac >>
  `k = k - j + j` by decide_tac >>
  `n MOD 2 ** j = 0` by
    (qunabbrev_tac `n` >>
     qpat_x_assum `k = _` (fn th => once_rewrite_tac [th]) >>
     simp [EXP_ADD, MULT_ASSOC, MOD_EQ_0]) >>
  `r < 2 ** j /\ n = n DIV b * b + r` by
    (`n = n DIV b * b + n MOD b /\ n MOD b < b` by simp [DIVISION] >>
     fs [Abbr `r`] >> decide_tac) >>
  `(n DIV b * b) MOD 2 ** j = 0` by
    (irule MOD_MULTIPLE_ZERO >> simp []) >>
  `(n DIV b * b + r) MOD 2 ** j = r` by
    (once_rewrite_tac [GSYM MOD_PLUS] >>
     asm_simp_tac bool_ss [LESS_MOD, ADD_CLAUSES, MOD_MOD, ZERO_LT_EXP]) >>
  metis_tac []
QED
