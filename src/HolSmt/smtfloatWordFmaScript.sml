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

val _ = export_theory ();
