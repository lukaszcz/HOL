Theory integerAutoSeed
Ancestors
  integer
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
