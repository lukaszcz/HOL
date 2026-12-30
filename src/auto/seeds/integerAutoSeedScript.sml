Theory integerAutoSeed
Ancestors
  integer linarithSeed
Libs
  clasetLib clasimpLib seedCollections

(* src/HOL/Int.thy:726-732 @ f7e02b7e. *)
Theorem INT_AUTO_NEG_SUC_LT_NUM[iff]:
  -&(SUC n) < &m
Proof
  intLib.ARITH_TAC
QED

Theorem INT_AUTO_NEG_LE_NUM[iff]:
  -&n <= &m
Proof
  intLib.ARITH_TAC
QED

(* Offer divisibility as an alternative proof of an existential
   multiple, never as a replacement for a witness in a hypothesis.
   Folding by simp hides such witnesses and can loop with an explicit
   unfolding.  These ordinary introductions only reduce an existential
   goal to a divisibility atom; no elimination expands that atom again. *)
Theorem INT_AUTO_MULTIPLE_RIGHT[intro] =
  integerTheory.int_divides |> SPEC_ALL |> EQ_IMP_RULE |> fst

Theorem INT_AUTO_MULTIPLE_RIGHT_SYM[intro]:
  a int_divides b ==> ?x. a * x = b
Proof
  metis_tac [integerTheory.int_divides]
QED

Theorem INT_AUTO_MULTIPLE_LEFT[intro] =
  integerTheory.INT_DIVIDES |> SPEC_ALL |> EQ_IMP_RULE |> fst

Theorem INT_AUTO_MULTIPLE_LEFT_SYM[intro]:
  a int_divides b ==> ?x. b = x * a
Proof
  metis_tac [integerTheory.INT_DIVIDES]
QED

(* The same introductions for naturals. The integer theory imports
   natural divisibility as well. *)
Theorem NAT_AUTO_MULTIPLE_RIGHT[intro]:
  $divides a b ==> ?x. b = a * x
Proof
  metis_tac [dividesTheory.divides_def, arithmeticTheory.MULT_COMM]
QED

Theorem NAT_AUTO_MULTIPLE_RIGHT_SYM[intro]:
  $divides a b ==> ?x. a * x = b
Proof
  metis_tac [NAT_AUTO_MULTIPLE_RIGHT]
QED

Theorem NAT_AUTO_MULTIPLE_LEFT[intro]:
  $divides a b ==> ?x. x * a = b
Proof
  metis_tac [dividesTheory.divides_def]
QED

Theorem NAT_AUTO_MULTIPLE_LEFT_SYM[intro] =
  dividesTheory.divides_def |> SPEC_ALL |> EQ_IMP_RULE |> fst

(* Match the first link against a hypothesis and the endpoints against
   the goal. Only then ask for the remaining link: an introduction
   would have to guess the middle term. *)
Theorem DIVIDES_TRANS_AUTO[elim] =
  dividesTheory.DIVIDES_TRANS |> SPEC_ALL |> CONV_RULE ANTE_CONJ_CONV

Theorem INT_DIVIDES_TRANS_AUTO[elim] =
  integerTheory.INT_DIVIDES_TRANS |> SPEC_ALL |> CONV_RULE ANTE_CONJ_CONV

(* src/HOL/Lattices.thy:20-27,351-355,552-554 @ f7e02b7e.
   Both definitions test the same comparison. Split it once in the
   proof; install only contractions, each to a proper subterm. *)
Theorem INT_MIN_MAX_LAWS[local]:
  int_min x x = x /\
  int_max x x = x /\
  int_min x (int_min x y) = int_min x y /\
  int_max x (int_max x y) = int_max x y /\
  int_min (int_min x y) y = int_min x y /\
  int_max (int_max x y) y = int_max x y /\
  int_min x (int_max x y) = x /\
  int_max x (int_min x y) = x
Proof
  Cases_on `x < y` >>
  ASM_SIMP_TAC bool_ss [integerTheory.INT_MIN, integerTheory.INT_MAX]
QED

Theorem INT_MIN_IDEM_AUTO[simp_bottom_up] = cj 1 INT_MIN_MAX_LAWS
Theorem INT_MAX_IDEM_AUTO[simp_bottom_up] = cj 2 INT_MIN_MAX_LAWS
Theorem INT_MIN_LEFT_IDEM_AUTO[simp_bottom_up] = cj 3 INT_MIN_MAX_LAWS
Theorem INT_MAX_LEFT_IDEM_AUTO[simp_bottom_up] = cj 4 INT_MIN_MAX_LAWS
Theorem INT_MIN_RIGHT_IDEM_AUTO[simp_bottom_up] = cj 5 INT_MIN_MAX_LAWS
Theorem INT_MAX_RIGHT_IDEM_AUTO[simp_bottom_up] = cj 6 INT_MIN_MAX_LAWS
Theorem INT_MIN_MAX_ABSORB_AUTO[simp_bottom_up] = cj 7 INT_MIN_MAX_LAWS
Theorem INT_MAX_MIN_ABSORB_AUTO[simp_bottom_up] = cj 8 INT_MIN_MAX_LAWS

(* src/HOL/Int.thy:225, Rings.thy:2714,2757,2760 and Power.thy:770,773
   @ f7e02b7e.  Cancel ABS only where the sign is immaterial.  Let an
   inner ABS normalize first: e.g. (ABS (-a)) ** 2 should become a ** 2,
   not (-a) ** 2. *)
Theorem INT_ABS_LT_1_AUTO[simp_bottom_up]:
  !a. ABS a < 1 <=> a = 0
Proof
  rewrite_tac [GSYM integerTheory.INT_ABS_LE0, integerTheory.INT_LE_LT1,
               integerTheory.INT_ADD_LID]
QED

Theorem INT_ABS_DIVIDES_AUTO[simp_bottom_up]:
  !m k. ABS m int_divides k <=> m int_divides k
Proof
  rw [integerTheory.INT_ABS, integerTheory.INT_DIVIDES_NEG]
QED

Theorem INT_DIVIDES_ABS_AUTO[simp_bottom_up]:
  !m k. m int_divides ABS k <=> m int_divides k
Proof
  rw [integerTheory.INT_ABS, integerTheory.INT_DIVIDES_NEG]
QED

(* With ABS on the outside, remove it before simplifying the summands
   or factors.  The product form also covers an expanded square. *)
Theorem INT_ABS_ADD_ABS_AUTO[simp]:
  !a b. ABS (ABS a + ABS b) = ABS a + ABS b
Proof
  rpt gen_tac >> rewrite_tac [integerTheory.INT_ABS_EQ_ID] >>
  match_mp_tac integerTheory.INT_LE_ADD >> simp []
QED

Theorem INT_ABS_SQUARE_AUTO[simp]:
  !a. ABS (a * a) = a * a
Proof
  rewrite_tac [integerTheory.INT_ABS_EQ_ID, integerTheory.INT_LE_SQUARE]
QED

Theorem INT_ABS_MUL_SELF_AUTO[simp_bottom_up]:
  !a. ABS a * ABS a = a * a
Proof
  rewrite_tac [integerTheory.INT_ABS_MUL, INT_ABS_SQUARE_AUTO]
QED

Theorem INT_POW2_AUTO[local]:
  !a : int. a ** 2 = a * a
Proof
  gen_tac >> intLib.INT_RING_TAC
QED

Theorem INT_ABS_POW2_AUTO[simp]:
  !a. ABS (a ** 2) = a ** 2
Proof
  rewrite_tac [INT_POW2_AUTO, INT_ABS_SQUARE_AUTO]
QED

Theorem INT_POW2_ABS_AUTO[simp_bottom_up]:
  !a. ABS a ** 2 = a ** 2
Proof
  rewrite_tac [INT_POW2_AUTO, INT_ABS_MUL_SELF_AUTO]
QED

(* Lattices.thy:556-559 and Groups.thy:1193,1274 @ f7e02b7e.
   Compare normal operands once, not by simplifying them recursively. *)
Theorem INT_MIN_ABSORB1_AUTO[simp_bottom_up]:
  !x y. FlatOrder (x <= y) ==> int_min x y = x
Proof
  rw [FlatOrder_def, integerTheory.INT_MIN] >> intLib.ARITH_TAC
QED

Theorem INT_MIN_ABSORB2_AUTO[simp_bottom_up]:
  !x y. FlatOrder (y <= x) ==> int_min x y = y
Proof
  rw [FlatOrder_def, integerTheory.INT_MIN] >> intLib.ARITH_TAC
QED

Theorem INT_MAX_ABSORB1_AUTO[simp_bottom_up]:
  !x y. FlatOrder (y <= x) ==> int_max x y = x
Proof
  rw [FlatOrder_def, integerTheory.INT_MAX] >> intLib.ARITH_TAC
QED

Theorem INT_MAX_ABSORB2_AUTO[simp_bottom_up]:
  !x y. FlatOrder (x <= y) ==> int_max x y = y
Proof
  rw [FlatOrder_def, integerTheory.INT_MAX] >> intLib.ARITH_TAC
QED

Theorem INT_ABS_OF_NONNEG_AUTO[simp_bottom_up]:
  !a. FlatOrder (0 <= a) ==> ABS a = a
Proof
  rw [FlatOrder_def, integerTheory.INT_ABS] >> intLib.ARITH_TAC
QED

Theorem INT_ABS_OF_NONPOS_AUTO[simp_bottom_up]:
  !a. FlatOrder (a <= 0) ==> ABS a = -a
Proof
  rw [FlatOrder_def, integerTheory.INT_ABS] >> intLib.ARITH_TAC
QED

(* Conservative arithmetic facts, never claset transitivity rules. *)
Theorem INT_LT_TOTAL_ARITH[arith] = integerTheory.INT_LT_TOTAL
Theorem INT_LE_TOTAL_ARITH[arith] = integerTheory.INT_LE_TOTAL
Theorem INT_LT_TRANS_ARITH[arith] = integerTheory.INT_LT_TRANS
Theorem INT_LE_TRANS_ARITH[arith] = integerTheory.INT_LE_TRANS
Theorem INT_LT_IMP_LE_ARITH[arith] = integerTheory.INT_LT_IMP_LE
Theorem INT_EQ_IMP_LE_ARITH[arith] = integerTheory.INT_EQ_IMP_LE

(* src/HOL/Groups.thy:221-341,563-612 @ f7e02b7e. *)
Theorem INT_ADD_ASSOC_ALGEBRA[algebra_simps, field_simps] =
  integerTheory.INT_ADD_ASSOC

Theorem INT_ADD_COMM_ALGEBRA[algebra_simps, field_simps] =
  integerTheory.INT_ADD_COMM

Theorem INT_MUL_ASSOC_ALGEBRA[algebra_simps, field_simps] =
  integerTheory.INT_MUL_ASSOC

Theorem INT_MUL_COMM_ALGEBRA[algebra_simps, field_simps] =
  integerTheory.INT_MUL_COMM

Theorem INT_EQ_SUB_RADD_ALGEBRA[algebra_simps, field_simps] =
  integerTheory.INT_EQ_SUB_RADD

Theorem INT_EQ_SUB_LADD_ALGEBRA[algebra_simps, field_simps] =
  integerTheory.INT_EQ_SUB_LADD

Theorem INT_LT_SUB_RADD_ALGEBRA[algebra_simps, field_simps] =
  integerTheory.INT_LT_SUB_RADD

Theorem INT_LT_SUB_LADD_ALGEBRA[algebra_simps, field_simps] =
  integerTheory.INT_LT_SUB_LADD

Theorem INT_LE_SUB_RADD_ALGEBRA[algebra_simps, field_simps] =
  integerTheory.INT_LE_SUB_RADD

Theorem INT_LE_SUB_LADD_ALGEBRA[algebra_simps, field_simps] =
  integerTheory.INT_LE_SUB_LADD

Theorem ALG_INT_ADD_LEFT_COMM[algebra_simps, field_simps]:
  !x y z : int. x + (y + z) = y + (x + z)
Proof
  intLib.INT_RING_TAC
QED

Theorem ALG_INT_MUL_LEFT_COMM[algebra_simps, field_simps]:
  !x y z : int. x * (y * z) = y * (x * z)
Proof
  intLib.INT_RING_TAC
QED

Theorem ALG_INT_DIFF_DIFF_ADD[algebra_simps, field_simps]:
  !a b c : int. a - b - c = a - (b + c)
Proof
  intLib.INT_RING_TAC
QED

Theorem ALG_INT_ADD_DIFF_EQ[algebra_simps, field_simps]:
  !a b c : int. a + (b - c) = (a + b) - c
Proof
  intLib.INT_RING_TAC
QED

Theorem ALG_INT_DIFF_DIFF_EQ2[algebra_simps, field_simps]:
  !a b c : int. a - (b - c) = (a + c) - b
Proof
  intLib.INT_RING_TAC
QED

Theorem ALG_INT_DIFF_ADD_EQ[algebra_simps, field_simps]:
  !a b c : int. (a - b) + c = (a + c) - b
Proof
  intLib.INT_RING_TAC
QED

(* src/HOL/Fun.thy:743-793 @ f7e02b7e. *)
Theorem BIJ_ADD_INT_AUTO[simp]:
  !a A B. BIJ ($+ (a : int)) A B <=> IMAGE ($+ a) A = B
Proof
  rw [pred_setTheory.BIJ_DEF, pred_setTheory.INJ_DEF, pred_setTheory.SURJ_DEF,
      pred_setTheory.EXTENSION] >> metis_tac []
QED

Theorem INJ_INT_NEG_AUTO[simp, intro]:
  !A. INJ int_neg A UNIV
Proof
  rw [pred_setTheory.INJ_DEF]
QED

Theorem SURJ_INT_NEG_AUTO[simp]:
  SURJ int_neg UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> qexists_tac `-x` >> rw []
QED

Theorem SURJ_INT_ADD_LEFT_AUTO[simp]:
  !a. SURJ ($+ (a : int)) UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> qexists_tac `x - a` >> intLib.ARITH_TAC
QED

Theorem SURJ_INT_ADD_RIGHT_AUTO[simp]:
  !a. SURJ (\b : int. b + a) UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> qexists_tac `x - a` >> intLib.ARITH_TAC
QED

Theorem INJ_INT_SUB_LEFT_AUTO[simp]:
  !a A. INJ ($- (a : int)) A UNIV
Proof
  rw [pred_setTheory.INJ_DEF] >> intLib.ARITH_TAC
QED

Theorem INJ_INT_SUB_RIGHT_AUTO[simp]:
  !a A. INJ (\b : int. b - a) A UNIV
Proof
  rw [pred_setTheory.INJ_DEF] >> intLib.ARITH_TAC
QED

Theorem SURJ_INT_SUB_LEFT_AUTO[simp]:
  !a. SURJ ($- (a : int)) UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> qexists_tac `a - x` >> intLib.ARITH_TAC
QED

Theorem SURJ_INT_SUB_RIGHT_AUTO[simp]:
  !a. SURJ (\b : int. b - a) UNIV UNIV
Proof
  rw [pred_setTheory.SURJ_DEF] >> qexists_tac `x + a` >> intLib.ARITH_TAC
QED
