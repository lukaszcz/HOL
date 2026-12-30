Theory realAutoSeed
Ancestors
  real rat linarithSeed
Libs
  clasetLib clasimpLib seedCollections RealField

(* src/HOL/Real.thy:1231,1259 @ f7e02b7e.  [real_add_minus_iff] and
   [sum_squares_eq_zero_iff] are simp. *)
Theorem REAL_AUTO_ADD_NEG_EQ_ZERO[iff]:
  (x : real) + -a = 0 <=> x = a
Proof
  REAL_ARITH_TAC
QED

Theorem REAL_SUMSQ_AUTO[iff] = realTheory.REAL_SUMSQ

(* src/HOL/Fields.thy:32-62 @ f7e02b7e.  The arithmetic decision
   procedure's own facts; Isabelle's [arith] needs no declaration. *)

Theorem REAL_SUMSQ_ARITH[arith] = realTheory.REAL_SUMSQ
Theorem REAL_LE_SQUARE_ARITH[arith] = realTheory.REAL_LE_SQUARE
Theorem REAL_POSSQ_ARITH[arith] = realTheory.REAL_POSSQ
Theorem REAL_MUL_POS_LT_ARITH[arith] = realTheory.REAL_MUL_POS_LT
Theorem REAL_LT_TOTAL_ARITH[arith] = realTheory.REAL_LT_TOTAL
Theorem REAL_LE_TOTAL_ARITH[arith] = realTheory.REAL_LE_TOTAL
Theorem REAL_LT_TRANS_ARITH[arith] = realTheory.REAL_LT_TRANS
Theorem REAL_LE_TRANS_ARITH[arith] = realTheory.REAL_LE_TRANS
Theorem REAL_LT_IMP_LE_ARITH[arith] = realTheory.REAL_LT_IMP_LE
Theorem REAL_EQ_IMP_LE_ARITH[arith] = realTheory.REAL_EQ_IMP_LE

(* src/HOL/Lattices.thy:20-27,351-355,552-554 @ f7e02b7e.
   Take left idempotence from the ACI laws. Use associativity only
   to prove right idempotence, leaving unrelated operands in place. *)
Theorem REAL_MIN_IDEM_AUTO[simp_bottom_up] = realTheory.REAL_MIN_REFL
Theorem REAL_MAX_IDEM_AUTO[simp_bottom_up] = realTheory.REAL_MAX_REFL

Theorem REAL_MIN_LEFT_IDEM_AUTO[simp_bottom_up] =
  cj 5 (SPEC_ALL realTheory.REAL_MIN_ACI)

Theorem REAL_MAX_LEFT_IDEM_AUTO[simp_bottom_up] =
  cj 5 (SPEC_ALL realTheory.REAL_MAX_ACI)

Theorem REAL_MIN_RIGHT_IDEM_AUTO[simp_bottom_up]:
  min (min x y) y = min x y : real
Proof
  simp [cj 2 realTheory.REAL_MIN_ACI, realTheory.REAL_MIN_REFL]
QED

Theorem REAL_MAX_RIGHT_IDEM_AUTO[simp_bottom_up]:
  max (max x y) y = max x y : real
Proof
  simp [cj 2 realTheory.REAL_MAX_ACI, realTheory.REAL_MAX_REFL]
QED

Theorem REAL_MIN_MAX_ABSORB_AUTO[simp_bottom_up]:
  min x (max x y) = x : real
Proof
  simp [realTheory.REAL_MIN_ALT, realTheory.REAL_LE_MAX1]
QED

Theorem REAL_MAX_MIN_ABSORB_AUTO[simp_bottom_up]:
  max x (min x y) = x : real
Proof
  simp [realTheory.REAL_MAX_ALT, realTheory.REAL_MIN_LE1]
QED

(* src/HOL/Groups.thy:1228 and src/HOL/Fields.thy:593,606 @ f7e02b7e. *)
Theorem REAL_ABS_LE0_AUTO[simp] = realTheory.REAL_ABS_LE0

(* Test the normalized summands, not their original abs heads.
   REAL_LE_INV_EQ and ABS_POS already handle inv (abs y). *)
Theorem REAL_ABS_ADD_NONNEG_AUTO[simp_bottom_up]:
  !x y : real. 0 <= x /\ 0 <= y ==> abs (x + y) = x + y
Proof
  metis_tac [realTheory.REAL_LE_ADD, realTheory.ABS_REDUCE]
QED

Theorem REAL_ABS_DIV_NONNEG_AUTO[simp_bottom_up]:
  !x y : real. 0 <= abs x / abs y <=> T
Proof
  REWRITE_TAC [GSYM realTheory.REAL_ABS_DIV, realTheory.ABS_POS]
QED

Theorem REAL_ABS_DIV_AUTO[clasimp_simp] = realTheory.REAL_ABS_DIV

(* REAL_ABS_DIV includes a zero denominator, unlike ABS_DIV. *)
Theorem REAL_ABS_INV_AUTO[clasimp_simp]:
  !x : real. abs (inv x) = inv (abs x)
Proof
  REWRITE_TAC [realTheory.REAL_INV_1OVER, realTheory.REAL_ABS_DIV,
               realTheory.ABS_1]
QED

(* As in integerAutoSeed, limit the comparison to a direct order proof. *)
val flat_order = CONV_RULE (LAND_CONV (REWR_CONV (GSYM FlatOrder_def)))

Theorem REAL_MIN_ABSORB1_AUTO[simp_bottom_up] =
  flat_order (cj 1 (SPEC_ALL realTheory.REAL_MIN_ALT))
Theorem REAL_MIN_ABSORB2_AUTO[simp_bottom_up] =
  flat_order (cj 2 (SPEC_ALL realTheory.REAL_MIN_ALT))
Theorem REAL_MAX_ABSORB1_AUTO[simp_bottom_up] =
  flat_order (cj 1 (SPEC_ALL realTheory.REAL_MAX_ALT))
Theorem REAL_MAX_ABSORB2_AUTO[simp_bottom_up] =
  flat_order (cj 2 (SPEC_ALL realTheory.REAL_MAX_ALT))
Theorem REAL_ABS_OF_NONNEG_AUTO[simp_bottom_up] =
  flat_order (SPEC_ALL realTheory.ABS_REDUCE)
Theorem REAL_ABS_OF_NONPOS_AUTO[simp_bottom_up] =
  flat_order (SPEC_ALL realTheory.ABS_EQ_NEG')

(* Finish the nonpositive case without swapping operands under abs. *)
Theorem REAL_NEG_SUB_AUTO[simp_bottom_up] = realTheory.REAL_NEG_SUB

(* src/HOL/Groups.thy:221-341,563-612 @ f7e02b7e.  The rat rules live
   here too: there is no separate rational seed. *)
Theorem REAL_ADD_ASSOC_ALGEBRA[algebra_simps, field_simps] =
  realTheory.REAL_ADD_ASSOC

Theorem REAL_ADD_COMM_ALGEBRA[algebra_simps, field_simps] =
  realTheory.REAL_ADD_COMM

Theorem REAL_MUL_ASSOC_ALGEBRA[algebra_simps, field_simps] =
  realTheory.REAL_MUL_ASSOC

Theorem REAL_MUL_COMM_ALGEBRA[algebra_simps, field_simps] =
  realTheory.REAL_MUL_COMM

Theorem REAL_EQ_SUB_RADD_ALGEBRA[algebra_simps, field_simps] =
  realTheory.REAL_EQ_SUB_RADD

Theorem REAL_EQ_SUB_LADD_ALGEBRA[algebra_simps, field_simps] =
  realTheory.REAL_EQ_SUB_LADD

Theorem REAL_LT_SUB_RADD_ALGEBRA[algebra_simps, field_simps] =
  realTheory.REAL_LT_SUB_RADD

Theorem REAL_LT_SUB_LADD_ALGEBRA[algebra_simps, field_simps] =
  realTheory.REAL_LT_SUB_LADD

Theorem REAL_LE_SUB_RADD_ALGEBRA[algebra_simps, field_simps] =
  realTheory.REAL_LE_SUB_RADD

Theorem REAL_LE_SUB_LADD_ALGEBRA[algebra_simps, field_simps] =
  realTheory.REAL_LE_SUB_LADD

Theorem RAT_ADD_ASSOC_ALGEBRA[algebra_simps, field_simps] =
  ratTheory.RAT_ADD_ASSOC

Theorem RAT_ADD_COMM_ALGEBRA[algebra_simps, field_simps] =
  ratTheory.RAT_ADD_COMM

Theorem RAT_MUL_ASSOC_ALGEBRA[algebra_simps, field_simps] =
  ratTheory.RAT_MUL_ASSOC

Theorem RAT_MUL_COMM_ALGEBRA[algebra_simps, field_simps] =
  ratTheory.RAT_MUL_COMM

Theorem RAT_LSUB_EQ_ALGEBRA[algebra_simps, field_simps] = ratTheory.RAT_LSUB_EQ
Theorem RAT_RSUB_EQ_ALGEBRA[algebra_simps, field_simps] = ratTheory.RAT_RSUB_EQ

Theorem RAT_LSUB_LES_ALGEBRA[algebra_simps, field_simps] =
  ratTheory.RAT_LSUB_LES

Theorem RAT_RSUB_LES_ALGEBRA[algebra_simps, field_simps] =
  ratTheory.RAT_RSUB_LES

Theorem RAT_LSUB_LEQ_ALGEBRA[algebra_simps, field_simps] =
  ratTheory.RAT_LSUB_LEQ

Theorem RAT_RSUB_LEQ_ALGEBRA[algebra_simps, field_simps] =
  ratTheory.RAT_RSUB_LEQ

Theorem ALG_REAL_ADD_LEFT_COMM[algebra_simps, field_simps]:
  !x y z : real. x + (y + z) = y + (x + z)
Proof
  REAL_ARITH_TAC
QED

Theorem ALG_REAL_MUL_LEFT_COMM[algebra_simps, field_simps]:
  !x y z : real. x * (y * z) = y * (x * z)
Proof
  simp [AC realTheory.REAL_MUL_ASSOC realTheory.REAL_MUL_COMM]
QED

Theorem ALG_REAL_DIFF_DIFF_ADD[algebra_simps, field_simps]:
  !a b c : real. a - b - c = a - (b + c)
Proof
  REAL_ARITH_TAC
QED

Theorem ALG_REAL_ADD_DIFF_EQ[algebra_simps, field_simps]:
  !a b c : real. a + (b - c) = (a + b) - c
Proof
  REAL_ARITH_TAC
QED

Theorem ALG_REAL_DIFF_DIFF_EQ2[algebra_simps, field_simps]:
  !a b c : real. a - (b - c) = (a + c) - b
Proof
  REAL_ARITH_TAC
QED

Theorem ALG_REAL_DIFF_ADD_EQ[algebra_simps, field_simps]:
  !a b c : real. (a - b) + c = (a + c) - b
Proof
  REAL_ARITH_TAC
QED

Theorem ALG_RAT_ADD_LEFT_COMM[algebra_simps, field_simps]:
  !x y z : rat. x + (y + z) = y + (x + z)
Proof
  simp [AC ratTheory.RAT_ADD_ASSOC ratTheory.RAT_ADD_COMM]
QED

Theorem ALG_RAT_MUL_LEFT_COMM[algebra_simps, field_simps]:
  !x y z : rat. x * (y * z) = y * (x * z)
Proof
  simp [AC ratTheory.RAT_MUL_ASSOC ratTheory.RAT_MUL_COMM]
QED

Theorem ALG_RAT_DIFF_DIFF_ADD[algebra_simps, field_simps]:
  !a b c : rat. a - b - c = a - (b + c)
Proof
  simp [ratTheory.RAT_SUB_ADDAINV, ratTheory.RAT_AINV_ADD,
        AC ratTheory.RAT_ADD_ASSOC ratTheory.RAT_ADD_COMM]
QED

Theorem ALG_RAT_ADD_DIFF_EQ[algebra_simps, field_simps]:
  !a b c : rat. a + (b - c) = (a + b) - c
Proof
  simp [ratTheory.RAT_SUB_ADDAINV,
        AC ratTheory.RAT_ADD_ASSOC ratTheory.RAT_ADD_COMM]
QED

Theorem ALG_RAT_DIFF_DIFF_EQ2[algebra_simps, field_simps]:
  !a b c : rat. a - (b - c) = (a + c) - b
Proof
  simp [ratTheory.RAT_SUB_ADDAINV, ratTheory.RAT_AINV_ADD,
        AC ratTheory.RAT_ADD_ASSOC ratTheory.RAT_ADD_COMM]
QED

Theorem ALG_RAT_DIFF_ADD_EQ[algebra_simps, field_simps]:
  !a b c : rat. (a - b) + c = (a + c) - b
Proof
  simp [ratTheory.RAT_SUB_ADDAINV,
        AC ratTheory.RAT_ADD_ASSOC ratTheory.RAT_ADD_COMM]
QED

(* src/HOL/Fields.thy:180,204-252,775-887 @ f7e02b7e. *)
Theorem REAL_INV_1OVER_FIELD[field_simps] = realTheory.REAL_INV_1OVER
Theorem REAL_EQ_RDIV_EQ_FIELD[field_simps] = realTheory.REAL_EQ_RDIV_EQ'
Theorem REAL_LT_RDIV_EQ_FIELD[field_simps] = realTheory.REAL_LT_RDIV_EQ
Theorem REAL_LT_LDIV_EQ_FIELD[field_simps] = realTheory.REAL_LT_LDIV_EQ
Theorem REAL_LE_RDIV_EQ_FIELD[field_simps] = realTheory.REAL_LE_RDIV_EQ
Theorem REAL_LE_LDIV_EQ_FIELD[field_simps] = realTheory.REAL_LE_LDIV_EQ
Theorem RAT_RDIV_EQ_FIELD[field_simps] = ratTheory.RAT_RDIV_EQ
Theorem RAT_LDIV_EQ_FIELD[field_simps] = ratTheory.RAT_LDIV_EQ
Theorem RAT_RDIV_LES_POS_FIELD[field_simps] = ratTheory.RAT_RDIV_LES_POS
Theorem RAT_LDIV_LES_POS_FIELD[field_simps] = ratTheory.RAT_LDIV_LES_POS
Theorem RAT_RDIV_LEQ_POS_FIELD[field_simps] = ratTheory.RAT_RDIV_LEQ_POS
Theorem RAT_LDIV_LEQ_POS_FIELD[field_simps] = ratTheory.RAT_LDIV_LEQ_POS
Theorem RAT_RDIV_LES_NEG_FIELD[field_simps] = ratTheory.RAT_RDIV_LES_NEG
Theorem RAT_LDIV_LES_NEG_FIELD[field_simps] = ratTheory.RAT_LDIV_LES_NEG
Theorem RAT_RDIV_LEQ_NEG_FIELD[field_simps] = ratTheory.RAT_RDIV_LEQ_NEG
Theorem RAT_LDIV_LEQ_NEG_FIELD[field_simps] = ratTheory.RAT_LDIV_LEQ_NEG

Theorem FIELD_REAL_RDIV_EQ[field_simps]:
  !a b c : real. c <> 0 ==> (b / c = a <=> b = a * c)
Proof
  REAL_FIELD_TAC
QED

Theorem FIELD_REAL_NEG_RDIV_EQ[field_simps]:
  !a b c : real. b <> 0 ==>
    (-(a / b) = c <=> -a = c * b)
Proof
  REAL_FIELD_TAC
QED

Theorem FIELD_REAL_EQ_NEG_RDIV[field_simps]:
  !a b c : real. b <> 0 ==>
    (c = -(a / b) <=> c * b = -a)
Proof
  REAL_FIELD_TAC
QED

Theorem FIELD_REAL_ADD_RDIV[field_simps]:
  !x y z : real. z <> 0 ==>
    x + y / z = (x * z + y) / z
Proof
  REAL_FIELD_TAC
QED

Theorem FIELD_REAL_RDIV_ADD[field_simps]:
  !x y z : real. z <> 0 ==>
    x / z + y = (x + y * z) / z
Proof
  REAL_FIELD_TAC
QED

Theorem FIELD_REAL_DIFF_RDIV[field_simps]:
  !x y z : real. z <> 0 ==>
    x - y / z = (x * z - y) / z
Proof
  REAL_FIELD_TAC
QED

Theorem FIELD_REAL_NEG_RDIV_ADD[field_simps]:
  !x y z : real. z <> 0 ==>
    -(x / z) + y = (-x + y * z) / z
Proof
  REAL_FIELD_TAC
QED

Theorem FIELD_REAL_RDIV_DIFF[field_simps]:
  !x y z : real. z <> 0 ==>
    x / z - y = (x - y * z) / z
Proof
  REAL_FIELD_TAC
QED

Theorem FIELD_REAL_NEG_RDIV_DIFF[field_simps]:
  !x y z : real. z <> 0 ==>
    -(x / z) - y = (-x - y * z) / z
Proof
  REAL_FIELD_TAC
QED

Theorem FIELD_REAL_POS_LE_NEG_RDIV[field_simps]:
  !a b c : real. 0 < c ==>
    (a <= -(b / c) <=> a * c <= -b)
Proof
  metis_tac [realTheory.REAL_DIV_LNEG,
             realTheory.REAL_LE_RDIV_EQ]
QED

Theorem FIELD_REAL_LE_RDIV_EQ_NEG[field_simps]:
  !a b c : real. c < 0 ==>
    (a <= b / c <=> b <= a * c)
Proof
  rpt strip_tac >>
  `c <> 0` by
    metis_tac [realTheory.REAL_LT_IMP_NE] >>
  `c * (b / c) <= c * a <=> a <= b / c` by
    (irule realTheory.REAL_LE_LMUL_NEG >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `c * (b / c) = b` by
    (irule realTheory.REAL_DIV_LMUL >>
     FIRST_ASSUM ACCEPT_TAC) >>
  metis_tac [realTheory.REAL_MUL_COMM]
QED

Theorem FIELD_REAL_LT_RDIV_EQ_NEG[field_simps]:
  !a b c : real. c < 0 ==>
    (a < b / c <=> b < a * c)
Proof
  rpt strip_tac >>
  `c <> 0` by
    metis_tac [realTheory.REAL_LT_IMP_NE] >>
  `c * (b / c) < c * a <=> a < b / c` by
    (irule realTheory.REAL_LT_LMUL_NEG >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `c * (b / c) = b` by
    (irule realTheory.REAL_DIV_LMUL >>
     FIRST_ASSUM ACCEPT_TAC) >>
  metis_tac [realTheory.REAL_MUL_COMM]
QED

Theorem FIELD_REAL_LT_LDIV_EQ_NEG[field_simps]:
  !a b c : real. c < 0 ==>
    (b / c < a <=> a * c < b)
Proof
  rpt strip_tac >>
  `c <> 0` by
    metis_tac [realTheory.REAL_LT_IMP_NE] >>
  `c * a < c * (b / c) <=> b / c < a` by
    (irule realTheory.REAL_LT_LMUL_NEG >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `c * (b / c) = b` by
    (irule realTheory.REAL_DIV_LMUL >>
     FIRST_ASSUM ACCEPT_TAC) >>
  metis_tac [realTheory.REAL_MUL_COMM]
QED

Theorem FIELD_REAL_LE_LDIV_EQ_NEG[field_simps]:
  !a b c : real. c < 0 ==>
    (b / c <= a <=> a * c <= b)
Proof
  rpt strip_tac >>
  `c <> 0` by
    metis_tac [realTheory.REAL_LT_IMP_NE] >>
  `c * a <= c * (b / c) <=> b / c <= a` by
    (irule realTheory.REAL_LE_LMUL_NEG >>
     FIRST_ASSUM ACCEPT_TAC) >>
  `c * (b / c) = b` by
    (irule realTheory.REAL_DIV_LMUL >>
     FIRST_ASSUM ACCEPT_TAC) >>
  metis_tac [realTheory.REAL_MUL_COMM]
QED

Theorem FIELD_REAL_NEG_LE_NEG_RDIV[field_simps]:
  !a b c : real. c < 0 ==>
    (a <= -(b / c) <=> -b <= a * c)
Proof
  metis_tac [realTheory.REAL_DIV_LNEG,
             FIELD_REAL_LE_RDIV_EQ_NEG]
QED

Theorem FIELD_REAL_POS_LT_NEG_RDIV[field_simps]:
  !a b c : real. 0 < c ==>
    (a < -(b / c) <=> a * c < -b)
Proof
  metis_tac [realTheory.REAL_DIV_LNEG,
             realTheory.REAL_LT_RDIV_EQ]
QED

Theorem FIELD_REAL_NEG_LT_NEG_RDIV[field_simps]:
  !a b c : real. c < 0 ==>
    (a < -(b / c) <=> -b < a * c)
Proof
  metis_tac [realTheory.REAL_DIV_LNEG,
             FIELD_REAL_LT_RDIV_EQ_NEG]
QED

Theorem FIELD_REAL_POS_NEG_RDIV_LT[field_simps]:
  !a b c : real. 0 < c ==>
    (-(b / c) < a <=> -b < a * c)
Proof
  metis_tac [realTheory.REAL_DIV_LNEG,
             realTheory.REAL_LT_LDIV_EQ]
QED

Theorem FIELD_REAL_NEG_NEG_RDIV_LT[field_simps]:
  !a b c : real. c < 0 ==>
    (-(b / c) < a <=> a * c < -b)
Proof
  metis_tac [realTheory.REAL_DIV_LNEG,
             FIELD_REAL_LT_LDIV_EQ_NEG]
QED

Theorem FIELD_REAL_POS_NEG_RDIV_LE[field_simps]:
  !a b c : real. 0 < c ==>
    (-(b / c) <= a <=> -b <= a * c)
Proof
  metis_tac [realTheory.REAL_DIV_LNEG,
             realTheory.REAL_LE_LDIV_EQ]
QED

Theorem FIELD_REAL_NEG_NEG_RDIV_LE[field_simps]:
  !a b c : real. c < 0 ==>
    (-(b / c) <= a <=> a * c <= -b)
Proof
  metis_tac [realTheory.REAL_DIV_LNEG,
             FIELD_REAL_LE_LDIV_EQ_NEG]
QED

Theorem FIELD_RAT_INV_EQ_DIV[field_simps]:
  !a : rat. rat_minv a = 1 / a
Proof
  simp [ratTheory.RAT_DIV_MULMINV]
QED

Theorem FIELD_RAT_RDIV_EQ[field_simps]:
  !a b c : rat. c <> 0 ==> (b / c = a <=> b = a * c)
Proof
  simp [ratTheory.RAT_LDIV_EQ, ratTheory.RAT_MUL_COMM]
QED

Theorem FIELD_RAT_NEG_DIV[field_simps]:
  !a b : rat. -(a / b) = -a / b
Proof
  simp [ratTheory.RAT_DIV_MULMINV,
        ratTheory.RAT_AINV_LMUL]
QED

Theorem FIELD_RAT_NEG_RDIV_EQ[field_simps]:
  !a b c : rat. b <> 0 ==>
    (-(a / b) = c <=> -a = c * b)
Proof
  metis_tac [FIELD_RAT_NEG_DIV,
             ratTheory.RAT_LDIV_EQ,
             ratTheory.RAT_MUL_COMM]
QED

Theorem FIELD_RAT_EQ_NEG_RDIV[field_simps]:
  !a b c : rat. b <> 0 ==>
    (c = -(a / b) <=> c * b = -a)
Proof
  metis_tac [FIELD_RAT_NEG_DIV,
             ratTheory.RAT_RDIV_EQ]
QED

Theorem FIELD_RAT_ADD_RDIV[field_simps]:
  !x y z : rat. z <> 0 ==>
    x + y / z = (x * z + y) / z
Proof
  simp [ratTheory.RAT_DIV_MULMINV,
        ratTheory.RAT_RDISTRIB,
        GSYM ratTheory.RAT_MUL_ASSOC,
        ratTheory.RAT_MUL_RINV]
QED

Theorem FIELD_RAT_RDIV_ADD[field_simps]:
  !x y z : rat. z <> 0 ==>
    x / z + y = (x + y * z) / z
Proof
  simp [ratTheory.RAT_DIV_MULMINV,
        ratTheory.RAT_RDISTRIB,
        GSYM ratTheory.RAT_MUL_ASSOC,
        ratTheory.RAT_MUL_RINV,
        AC ratTheory.RAT_ADD_ASSOC ratTheory.RAT_ADD_COMM,
        AC ratTheory.RAT_MUL_ASSOC ratTheory.RAT_MUL_COMM]
QED

Theorem FIELD_RAT_DIFF_RDIV[field_simps]:
  !x y z : rat. z <> 0 ==>
    x - y / z = (x * z - y) / z
Proof
  simp [ratTheory.RAT_SUB_ADDAINV,
        ratTheory.RAT_DIV_MULMINV,
        ratTheory.RAT_AINV_LMUL,
        ratTheory.RAT_RDISTRIB,
        GSYM ratTheory.RAT_MUL_ASSOC,
        ratTheory.RAT_MUL_RINV]
QED

Theorem FIELD_RAT_NEG_RDIV_ADD[field_simps]:
  !x y z : rat. z <> 0 ==>
    -(x / z) + y = (-x + y * z) / z
Proof
  simp [ratTheory.RAT_DIV_MULMINV,
        ratTheory.RAT_AINV_LMUL,
        ratTheory.RAT_RDISTRIB,
        GSYM ratTheory.RAT_MUL_ASSOC,
        ratTheory.RAT_MUL_RINV,
        AC ratTheory.RAT_ADD_ASSOC ratTheory.RAT_ADD_COMM,
        AC ratTheory.RAT_MUL_ASSOC ratTheory.RAT_MUL_COMM]
QED

Theorem FIELD_RAT_RDIV_DIFF[field_simps]:
  !x y z : rat. z <> 0 ==>
    x / z - y = (x - y * z) / z
Proof
  simp [ratTheory.RAT_SUB_ADDAINV,
        FIELD_RAT_RDIV_ADD,
        ratTheory.RAT_AINV_LMUL]
QED

Theorem FIELD_RAT_NEG_RDIV_DIFF[field_simps]:
  !x y z : rat. z <> 0 ==>
    -(x / z) - y = (-x - y * z) / z
Proof
  simp [ratTheory.RAT_SUB_ADDAINV,
        FIELD_RAT_NEG_RDIV_ADD,
        ratTheory.RAT_AINV_LMUL]
QED

Theorem FIELD_RAT_POS_LE_NEG_RDIV[field_simps]:
  !a b c : rat. 0 < c ==>
    (a <= -(b / c) <=> a * c <= -b)
Proof
  metis_tac [FIELD_RAT_NEG_DIV,
             ratTheory.RAT_RDIV_LEQ_POS]
QED

Theorem FIELD_RAT_NEG_LE_NEG_RDIV[field_simps]:
  !a b c : rat. c < 0 ==>
    (a <= -(b / c) <=> -b <= a * c)
Proof
  metis_tac [FIELD_RAT_NEG_DIV,
             ratTheory.RAT_RDIV_LEQ_NEG]
QED

Theorem FIELD_RAT_POS_LT_NEG_RDIV[field_simps]:
  !a b c : rat. 0 < c ==>
    (a < -(b / c) <=> a * c < -b)
Proof
  metis_tac [FIELD_RAT_NEG_DIV,
             ratTheory.RAT_RDIV_LES_POS]
QED

Theorem FIELD_RAT_NEG_LT_NEG_RDIV[field_simps]:
  !a b c : rat. c < 0 ==>
    (a < -(b / c) <=> -b < a * c)
Proof
  metis_tac [FIELD_RAT_NEG_DIV,
             ratTheory.RAT_RDIV_LES_NEG]
QED

Theorem FIELD_RAT_POS_NEG_RDIV_LT[field_simps]:
  !a b c : rat. 0 < c ==>
    (-(b / c) < a <=> -b < a * c)
Proof
  metis_tac [FIELD_RAT_NEG_DIV,
             ratTheory.RAT_LDIV_LES_POS,
             ratTheory.RAT_MUL_COMM]
QED

Theorem FIELD_RAT_NEG_NEG_RDIV_LT[field_simps]:
  !a b c : rat. c < 0 ==>
    (-(b / c) < a <=> a * c < -b)
Proof
  metis_tac [FIELD_RAT_NEG_DIV,
             ratTheory.RAT_LDIV_LES_NEG,
             ratTheory.RAT_MUL_COMM]
QED

Theorem FIELD_RAT_POS_NEG_RDIV_LE[field_simps]:
  !a b c : rat. 0 < c ==>
    (-(b / c) <= a <=> -b <= a * c)
Proof
  metis_tac [FIELD_RAT_NEG_DIV,
             ratTheory.RAT_LDIV_LEQ_POS,
             ratTheory.RAT_MUL_COMM]
QED

Theorem FIELD_RAT_NEG_NEG_RDIV_LE[field_simps]:
  !a b c : rat. c < 0 ==>
    (-(b / c) <= a <=> a * c <= -b)
Proof
  metis_tac [FIELD_RAT_NEG_DIV,
             ratTheory.RAT_LDIV_LEQ_NEG,
             ratTheory.RAT_MUL_COMM]
QED

(* src/HOL/Fun.thy:743-793 @ f7e02b7e. *)
Theorem BIJ_ADD_REAL_AUTO[simp]:
  !a A B. BIJ ($+ (a : real)) A B <=> IMAGE ($+ a) A = B
Proof
  rw [pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF, pred_setTheory.SURJ_DEF,
      pred_setTheory.EXTENSION] >> metis_tac []
QED

Theorem INJ_REAL_NEG_AUTO[simp, intro]:
  !A. INJ real_neg A UNIV
Proof
  rw [pred_setTheory.INJ_DEF]
QED

Theorem SURJ_REAL_NEG_AUTO[simp]:
  SURJ real_neg UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> qexists_tac `-x` >> rw []
QED

Theorem SURJ_REAL_ADD_LEFT_AUTO[simp]:
  !a. SURJ ($+ (a : real)) UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> qexists_tac `x - a` >> REAL_ARITH_TAC
QED

Theorem SURJ_REAL_ADD_RIGHT_AUTO[simp]:
  !a. SURJ (\b : real. b + a) UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> qexists_tac `x - a` >> REAL_ARITH_TAC
QED

Theorem INJ_REAL_SUB_LEFT_AUTO[simp]:
  !a A. INJ ($- (a : real)) A UNIV
Proof
  rw [pred_setTheory.INJ_DEF] >> pop_assum mp_tac >> REAL_ARITH_TAC
QED

Theorem INJ_REAL_SUB_RIGHT_AUTO[simp]:
  !a A. INJ (\b : real. b - a) A UNIV
Proof
  rw [pred_setTheory.INJ_DEF] >> pop_assum mp_tac >> REAL_ARITH_TAC
QED

Theorem SURJ_REAL_SUB_LEFT_AUTO[simp]:
  !a. SURJ ($- (a : real)) UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> qexists_tac `a - x` >> REAL_ARITH_TAC
QED

Theorem SURJ_REAL_SUB_RIGHT_AUTO[simp]:
  !a. SURJ (\b : real. b - a) UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> qexists_tac `x + a` >> REAL_ARITH_TAC
QED
