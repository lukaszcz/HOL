(* Copyright (c) 2026 The HOL4 contributors. *)

Theory cpcCore
Ancestors
  HolSmt integer real list pred_set cardinalityCore pair fcp words integer_word
  arithmetic gcd divides bit sum_num
Libs intLib RealField

Theorem xor_elim1:
  xor p q ==> p \/ q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem xor_elim2:
  xor p q ==> ~p \/ ~q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem not_xor_elim1:
  ~xor p q ==> p \/ ~q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem not_xor_elim2:
  ~xor p q ==> ~p \/ q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem arrays_read_over_write_contra:
  ~(((i:'a) =+ (e:'b)) a j = a j) ==> j = i
Proof
  metis_tac [HolSmtTheory.z3_array_store_select_other]
QED

Theorem sets_singleton_inj:
  {a:'a} = {b} ==> a = b
Proof
  simp [pred_setTheory.EXTENSION] >> metis_tac []
QED

Theorem quant_miniscope_ite:
  (!x:'a. if a then f x else g x) =
  (if a then (!x. f x) else (!x. g x))
Proof
  Cases_on ‘a’ >> simp[]
QED

Theorem int_tangent_difference[local]:
  (x * y - ((b * x + a * y) - a * b) : int) = (x - a) * (y - b)
Proof
  intLib.INT_RING_TAC
QED

Theorem real_tangent_difference[local]:
  (x * y - ((b * x + a * y) - a * b) : real) = (x - a) * (y - b)
Proof
  ACCEPT_TAC (RealField.REAL_RING
    “(x * y - ((b * x + a * y) - a * b) : real) = (x - a) * (y - b)”)
QED

Theorem int_tangent_order[local]:
  let tp = (b * x + a * y) - a * b : int in
  ((tp <= x * y) = (0 <= (x - a) * (y - b))) /\
  ((x * y <= tp) = ((x - a) * (y - b) <= 0))
Proof
  simp [LET_THM, GSYM int_tangent_difference,
        INT_SUB_LE, INT_LE_SUB_RADD]
QED

Theorem real_tangent_order[local]:
  let tp = (b * x + a * y) - a * b : real in
  ((tp <= x * y) = (0 <= (x - a) * (y - b))) /\
  ((x * y <= tp) = ((x - a) * (y - b) <= 0))
Proof
  simp [LET_THM, GSYM real_tangent_difference,
        REAL_SUB_LE, REAL_LE_SUB_RADD]
QED

Theorem int_non_strict_mul_sign[local]:
  ((0 <= (x * y : int)) = (0 <= x /\ 0 <= y \/ x <= 0 /\ y <= 0)) /\
  ((x * y <= 0) = (0 <= x /\ y <= 0 \/ x <= 0 /\ 0 <= y))
Proof
  simp [GSYM INT_NOT_LT, INT_MUL_SIGN_CASES] >> intLib.ARITH_TAC
QED

Theorem arith_mult_tangent_int[local]:
  !x y a b:int. !s.
    if s then
      (x * y >= (b * x + a * y) - a * b) =
      (x <= a /\ y <= b \/ x >= a /\ y >= b)
    else
      (x * y <= (b * x + a * y) - a * b) =
      (x <= a /\ y >= b \/ x >= a /\ y <= b)
Proof
  simp [LET_THM, SIMP_RULE bool_ss [LET_THM] int_tangent_order,
        int_non_strict_mul_sign, INT_GE, INT_SUB_LE, INT_LE_SUB_RADD] >>
  tautLib.TAUT_TAC
QED

Theorem arith_mult_tangent_real[local]:
  !x y a b:real. !s.
    if s then
      (x * y >= (b * x + a * y) - a * b) =
      (x <= a /\ y <= b \/ x >= a /\ y >= b)
    else
      (x * y <= (b * x + a * y) - a * b) =
      (x <= a /\ y >= b \/ x >= a /\ y <= b)
Proof
  simp [LET_THM, SIMP_RULE bool_ss [LET_THM] real_tangent_order,
        REAL_MUL_SIGN, real_ge, REAL_SUB_LE, REAL_LE_SUB_RADD] >>
  tautLib.TAUT_TAC
QED

Theorem arith_mult_tangent =
  CONJ arith_mult_tangent_int arith_mult_tangent_real

Theorem pairwise_cong:
  f = g ==> x = y ==> f x = g y
Proof
  simp[]
QED

Theorem distinct_true:
  ALL_DISTINCT (xs:'a list) ==> (ALL_DISTINCT xs = T)
Proof
  simp[]
QED

Theorem distinct_card_conflict:
  FINITE univ(:'a) /\ CARD univ(:'a) < LENGTH (xs:'a list) ==>
  (ALL_DISTINCT xs = F)
Proof
  rpt strip_tac >>
  CCONTR_TAC >> fs[] >>
  drule ALL_DISTINCT_CARD_LIST_TO_SET >> strip_tac >>
  ‘CARD (set xs) <= CARD univ(:'a)’ by (irule CARD_SUBSET >> simp[]) >>
  decide_tac
QED

Theorem univ_product_size:
  univ(:'a) HAS_SIZE m /\ univ(:'b) HAS_SIZE n ==>
  univ(:'a # 'b) HAS_SIZE (m * n)
Proof
  simp [CROSS_UNIV, HAS_SIZE, FINITE_CROSS, CARD_CROSS]
QED

Theorem finite_set_exp_card[local]:
  !B:'b set. FINITE B ==> !A:'a set. FINITE A ==>
    CARD (set_exp A B) = CARD A ** CARD B
Proof
  Induct_on ‘FINITE’ >> simp [EMPTY_set_exp] >> rpt strip_tac >>
  rename1 ‘CARD (set_exp A (e INSERT B)) = _’ >>
  ‘FINITE (set_exp A (e INSERT B))’ by simp[] >>
  ‘CARD (set_exp A (e INSERT B)) = CARD (A CROSS set_exp A B)’
    by metis_tac [exp_INSERT_cardeq, CARDEQ_CARD] >>
  simp [CARD_CROSS, CARD_INSERT, arithmeticTheory.EXP]
QED

Theorem univ_function_size:
  univ(:'a) HAS_SIZE m /\ univ(:'b) HAS_SIZE n ==>
  univ(:'a -> 'b) HAS_SIZE (n ** m)
Proof
  simp [HAS_SIZE, UNIV_fun_exp, finite_set_exp_card] >> metis_tac []
QED

Theorem univ_word_size:
  FINITE univ(:'a) ==> univ(:'a word) HAS_SIZE (2 ** dimindex(:'a))
Proof
  simp [HAS_SIZE, CARD_WORD]
QED

Theorem singleton_size:
  !x:'a. {x} HAS_SIZE 1
Proof
  simp [HAS_SIZE]
QED

Theorem odd_word_mul_zero[local]:
  ODD (w2n c) ==> ((c * (x:'a word) = 0w) <=> x = 0w)
Proof
  strip_tac >>
  ‘gcd 2 (w2n c) = 1’ by metis_tac [PRIME_GCD, PRIME_2, ODD_ALT] >>
  ‘gcd (dimword(:'a)) (w2n c) = 1’ by
    metis_tac [dimword_def, coprime_exp] >>
  ‘divides (dimword(:'a)) (w2n c * w2n x) <=>
   divides (dimword(:'a)) (w2n x)’ by metis_tac [divides_coprime_mul] >>
  fs [word_mul_def, n2w_11, DIVIDES_MOD_0, LESS_MOD, w2n_lt, w2n_eq_0]
QED

Theorem bv_poly_norm_eq:
  (cx * (x1 - x2) = cy * (y1 - y2):'a word) ==>
  ODD (w2n cx) ==> ODD (w2n cy) ==> ((x1 = x2) <=> (y1 = y2))
Proof
  rpt strip_tac >>
  metis_tac [odd_word_mul_zero, WORD_EQ_SUB_ZERO]
QED

Theorem word_concat_index[local]:
  FINITE univ(:'a) /\ FINITE univ(:'b) /\
  dimindex(:'c) <= dimindex(:'a) + dimindex(:'b) /\ i < dimindex(:'c) ==>
  (((a:'a word) @@ (b:'b word)) : 'c word) ' i =
    if i < dimindex(:'b) then b ' i else a ' (i - dimindex(:'b))
Proof
  strip_tac >>
  ‘i < dimindex(:'a + 'b)’ by fs [index_sum] >>
  simp [word_concat_def, w2w, FCP_BETA, word_join_index]
QED

Theorem word_replicate_identity:
  word_replicate 1 (w:'a word) = w
Proof
  simp [CART_EQ, word_replicate_def, FCP_BETA, LESS_MOD]
QED

Theorem word_replicate_concat:
  FINITE univ(:'a) /\ FINITE univ(:'b) /\
  dimindex(:'a) = m * dimindex(:'d) /\
  dimindex(:'b) = n * dimindex(:'d) /\
  dimindex(:'c) = (m + n) * dimindex(:'d) ==>
  (((word_replicate m (w:'d word):'a word) @@
    (word_replicate n w:'b word)):'c word) = word_replicate (m + n) w
Proof
  strip_tac >>
  ‘0 < m’ by (Cases_on ‘m’ >> fs [DIMINDEX_GT_0]) >>
  simp [CART_EQ] >> rpt strip_tac >>
  ‘dimindex(:'c) <= dimindex(:'a) + dimindex(:'b)’ by
    simp [RIGHT_ADD_DISTRIB] >>
  simp [word_concat_index, word_replicate_def, FCP_BETA] >>
  Cases_on ‘i < dimindex(:'b)’ >- simp [] >>
  ‘i - dimindex(:'b) < dimindex(:'a)’ by fs [RIGHT_ADD_DISTRIB] >>
  ‘i = (i - dimindex(:'b)) + n * dimindex(:'d)’ by decide_tac >>
  ‘i MOD dimindex(:'d) = (i - dimindex(:'b)) MOD dimindex(:'d)’ by
    metis_tac [MOD_TIMES, ADD_COMM] >>
  simp []
QED

Theorem word_bit_extract_one:
  i < dimindex(:'a) ==>
  (word_bit i (w:'a word) <=> ((i >< i) w = 1w:word1))
Proof
  metis_tac [WORD_BIT_EXTRACT, word_bit]
QED

Definition word_bit_sum_def:
  (word_bit_sum 0 i w = (0:int)) /\
  (word_bit_sum (SUC n) i (w:'a word) =
    (if word_bit i w then &(2 ** i) else 0) + word_bit_sum n (SUC i) w)
End

Theorem word_bit_sum_gsum[local]:
  !n i (w:'a word).
    word_bit_sum n i w = &(GSUM (i,n) (\j. SBIT (word_bit j w) j))
Proof
  Induct >- simp [word_bit_sum_def, GSUM_def] >>
  rpt gen_tac >>
  qspecl_then [‘i’, ‘1’, ‘n’, ‘\j. SBIT (word_bit j (w:'a word)) j’] mp_tac
    GSUM_ADD >>
  simp [GSUM_1, word_bit_sum_def, SBIT_def, INT_ADD, ADD_CLAUSES] >>
  Cases_on ‘word_bit i w’ >> simp [GSYM INT_ADD, ADD1]
QED

Theorem ubv_to_int_bits:
  &(w2n (w:'a word)) = word_bit_sum (dimindex(:'a)) 0 w
Proof
  simp [word_bit_sum_gsum, GSYM SUM, w2n_def] >>
  irule SUM_FUN_EQUAL >> simp [word_bit]
QED

Theorem unsigned_value_range:
  !x:'a word. (0 <= (&w2n x :int)) /\ (&w2n x :int) < &dimword(:'a)
Proof
  simp [w2n_lt]
QED

Theorem unsigned_value_i2w_in_range:
  !i:int. 0 <= i /\ i < &dimword(:'a) ==>
    (&w2n ((i2w i):'a word) :int) = i
Proof
  metis_tac [integer_wordTheory.w2n_i2w, INT_LESS_MOD]
QED

Theorem unsigned_value_less:
  !x y:'a word. x <+ y <=> ((&w2n x :int) < &w2n y)
Proof
  simp [WORD_LO]
QED

Theorem signed_value_from_unsigned:
  !x:'a word. w2i x = (&w2n x :int) -
    (if (&w2n x :int) < &(words$INT_MIN(:'a)) then 0 else &dimword(:'a))
Proof
  simp [integer_wordTheory.w2i_eq_w2n] >> rpt strip_tac >>
  COND_CASES_TAC >> simp []
QED

Theorem unsigned_value_equality:
  !x y:'a word. (x = y) <=> ((&w2n x :int) = &w2n y)
Proof
  simp []
QED

Theorem unsigned_value_conditional:
  !p (x y:'a word).
    (&w2n (if p then x else y) :int) = if p then &w2n x else &w2n y
Proof
  Cases >> simp []
QED

Theorem unsigned_value_negate:
  !x:'a word. (&w2n (-x) :int) =
    smt_emod_total (&dimword(:'a) - &w2n x) (&dimword(:'a))
Proof
  gen_tac >> ‘dimword(:'a) <> 0’ by simp [dimword_def] >>
  simp [word_2comp_def, w2n_n2w, INT_NUM_EMOD, smt_emod_total_eq_emod,
        INT_SUB, LESS_IMP_LESS_OR_EQ, w2n_lt]
QED

Theorem unsigned_value_udiv:
  !x y:'a word. (&w2n (smt_bvudiv x y) :int) =
    if (&w2n y :int) = 0 then &UINT_MAX(:'a)
    else smt_ediv_total (&w2n x) (&w2n y)
Proof
  rpt gen_tac >> Cases_on ‘y = 0w’
  >- simp [smt_bvudiv_smtlib, word_T_def, w2n_n2w, LESS_MOD, BOUND_ORDER] >>
  ‘0 < w2n y’ by fs [GSYM NOT_ZERO_LT_ZERO] >>
  ‘w2n x DIV w2n y < dimword(:'a)’ by
    metis_tac [DIV_LESS_EQ, w2n_lt, LESS_EQ_LESS_TRANS] >>
  fs [smt_bvudiv_smtlib, w2n_n2w, LESS_MOD, INT_NUM_EDIV,
      smt_ediv_total_eq_ediv]
QED

Theorem unsigned_value_umod:
  !x y:'a word. (&w2n (word_mod x y) :int) =
    if (&w2n y :int) = 0 then &w2n x else smt_emod_total (&w2n x) (&w2n y)
Proof
  rpt gen_tac >> Cases_on ‘y = 0w’ >- simp [word_mod_smtlib] >>
  ‘0 < w2n y’ by fs [GSYM NOT_ZERO_LT_ZERO] >>
  ‘w2n x MOD w2n y < dimword(:'a)’ by
    metis_tac [MOD_LESS, w2n_lt, LESS_TRANS] >>
  fs [word_mod_smtlib, w2n_n2w, LESS_MOD, INT_NUM_EMOD,
      smt_emod_total_eq_emod]
QED

Theorem emod_of_smaller_modulus:
  !x m n:int. 0 < m /\ m <= n ==> emod (emod x m) n = emod x m
Proof
  rpt strip_tac >> ‘m <> 0 /\ ~(m < 0) /\ ~(n < 0)’ by intLib.ARITH_TAC >>
  simp [EMOD_DEF, INT_ABS] >>
  irule INT_LESS_MOD >>
  qspecl_then [‘x’, ‘m’] mp_tac INT_MOD_BOUNDS >>
  fs [] >> intLib.ARITH_TAC
QED

Theorem unsigned_value_bits:
  !h l (x:'a word).
    (h -- l) x = n2w (BITS (MIN h (dimindex(:'a) - 1)) l (w2n x))
Proof
  rpt gen_tac >>
  ‘(h -- l) x = (h -- l) (n2w (w2n x))’ by simp [] >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
  REWRITE_TAC [word_bits_n2w]
QED

Theorem bit_mod_threshold[local]:
  BIT i a <=> 2 ** i <= a MOD 2 ** SUC i
Proof
  PURE_REWRITE_TAC [BIT_def, BITS_THM2] >>
  ‘a MOD 2 ** SUC i < (2:num) * 2 ** i’ by simp [GSYM EXP, MOD_LESS] >>
  ‘(a MOD 2 ** SUC i) DIV 2 ** i < 2’ by simp [DIV_LT_X] >>
  ‘((a MOD 2 ** SUC i) DIV 2 ** i < 1) <=>
   a MOD 2 ** SUC i < 2 ** i’ by simp [DIV_LT_X] >>
  decide_tac
QED

Theorem bit_w2n[local]:
  BIT i (w2n a) <=> word_bit i (a:'a word)
Proof
  Cases_on ‘a’ >>
  Cases_on ‘i <= dimindex(:'a) - 1’ >-
    simp [word_bit_n2w, w2n_n2w, LESS_MOD] >>
  ‘dimindex(:'a) <= i’ by
    (assume_tac (INST_TYPE [alpha |-> “:'a”] DIMINDEX_GT_0) >> decide_tac) >>
  ‘dimword(:'a) <= 2 ** i’ by simp [dimword_def, TWOEXP_MONO2] >>
  ‘n < 2 ** i’ by metis_tac [LESS_LESS_EQ_TRANS] >>
  simp [word_bit_n2w, w2n_n2w, LESS_MOD, NOT_BIT_GT_TWOEXP]
QED

Theorem int_mod_factor[local]:
  0 < (d:int) /\ 0 < k ==> x % (k * d) % d = x % d
Proof
  strip_tac >>
  ‘0 < (k * d:int)’ by metis_tac [INT_LT_MUL, INT_0] >>
  ‘(d:int) <> 0 /\ k * d <> 0’ by intLib.ARITH_TAC >>
  ‘x = (x / (k * d) * k) * d + x % (k * d)’ by
    (qspec_then ‘k * d:int’ mp_tac INT_DIVISION >>
     simp [INT_MUL_ASSOC] >>
     disch_then (qspec_then ‘x’ (ACCEPT_TAC o CONJUNCT1))) >>
  ‘x % d = ((x / (k * d) * k) * d + x % (k * d)) % d’ by metis_tac [] >>
  pop_assum (fn th => CONV_TAC (RAND_CONV (REWR_CONV th))) >>
  simp [INT_MOD_ADD_MULTIPLES]
QED

Theorem word_bit_i2w_threshold[local]:
  i < dimindex(:'a) ==>
  (word_bit i (i2w x:'a word) <=> &(2 ** i) <= x % &(2 ** SUC i))
Proof
  strip_tac >>
  ‘dimindex(:'a) = (dimindex(:'a) - SUC i) + SUC i’ by decide_tac >>
  ‘dimword(:'a) = 2 ** (dimindex(:'a) - SUC i) * 2 ** SUC i’ by
    metis_tac [EXP_ADD, dimword_def] >>
  ‘(&(dimword(:'a)):int) = &(2 ** (dimindex(:'a) - SUC i)) * &(2 ** SUC i)’ by
    metis_tac [INT_MUL] >>
  PURE_REWRITE_TAC [GSYM bit_w2n, bit_mod_threshold, GSYM INT_LE] >>
  asm_simp_tac std_ss [GSYM INT_MOD, w2n_i2w, int_mod_factor,
    TWOEXP_NOT_ZERO, INT_LT, ZERO_LT_TWOEXP]
QED

Definition int_word_slice_def:
  int_word_slice offset x : 'a word =
    FCP i. &(2 ** (i + offset)) <=
      smt_emod_total x &(2 ** SUC (i + offset))
End

Theorem int_to_bv_slice:
  (i2w x:'a word) = int_word_slice 0 x
Proof
  simp [CART_EQ, int_word_slice_def, FCP_BETA, GSYM word_bit,
        word_bit_i2w_threshold, smt_emod_total_compute] >>
  metis_tac [word_bit, word_bit_i2w_threshold]
QED

Theorem int_to_bv_slice_bit:
  (int_word_slice offset x : word1) =
  if &(2 ** offset) <= smt_emod_total x &(2 ** SUC offset) then 1w else 0w
Proof
  simp [CART_EQ, int_word_slice_def, FCP_BETA] >>
  Cases_on ‘&(2 ** offset) <= smt_emod_total x &(2 ** SUC offset)’ >> simp []
QED

Theorem int_to_bv_slice_concat:
  FINITE univ(:'b) /\ FINITE univ(:'c) /\
  dimindex(:'a) = dimindex(:'c) + dimindex(:'b) ==>
  (int_word_slice offset x:'a word) =
    (((int_word_slice (dimindex(:'b) + offset) x:'c word) @@
      (int_word_slice offset x:'b word)):'a word)
Proof
  strip_tac >> simp [CART_EQ] >> rpt strip_tac >>
  ‘dimindex(:'a) <= dimindex(:'c) + dimindex(:'b)’ by decide_tac >>
  ‘i < dimindex(:'a)’ by decide_tac >>
  asm_simp_tac std_ss [word_concat_index] >>
  Cases_on ‘i < dimindex(:'b)’ >-
    simp [int_word_slice_def, FCP_BETA] >>
  ‘i - dimindex(:'b) < dimindex(:'c)’ by decide_tac >>
  ‘i - dimindex(:'b) + (offset + dimindex(:'b)) = i + offset’ by decide_tac >>
  simp [int_word_slice_def, FCP_BETA]
QED

Definition high_bit_pair_def:
  high_bit_pair (n:num) f g <=>
    ?i j. i < n /\ j < n /\ n <= i + j /\ g i /\ f j
End

Definition bit_pair_scan_def:
  (bit_pair_scan 0 i n f g p = F) /\
  (bit_pair_scan (SUC count) i n f g p =
     ((g i /\ p) \/ bit_pair_scan count (SUC i) n f g (f (n - SUC i) \/ p)))
End

Theorem high_bit_prefix_step[local]:
  i < n ==>
  ((?j. j < n /\ n <= SUC i + j /\ f j) <=>
   f (n - SUC i) \/ (?j. j < n /\ n <= i + j /\ f j))
Proof
  strip_tac >>
  ‘!j. j < n ==> (n <= SUC i + j <=> j = n - SUC i \/ n <= i + j)’
    by decide_tac >>
  ‘n - SUC i < n’ by decide_tac >>
  metis_tac []
QED

Theorem bit_pair_scan_prefix[local]:
  !count i n f g.
    i + count = n ==>
    (bit_pair_scan count i n f g (?j. j < n /\ n <= i + j /\ f j) <=>
     ?h j. i <= h /\ h < n /\ j < n /\ n <= h + j /\ g h /\ f j)
Proof
  Induct >- (simp [bit_pair_scan_def] >> metis_tac [NOT_LESS_EQUAL]) >>
  rpt gen_tac >> strip_tac >>
  ‘i < n /\ SUC i + count' = n’ by decide_tac >>
  ‘(f (n - SUC i) \/ (?j. j < n /\ n <= i + j /\ f j)) <=>
   (?j. j < n /\ n <= SUC i + j /\ f j)’ by
    metis_tac [high_bit_prefix_step] >>
  asm_simp_tac std_ss [bit_pair_scan_def] >>
  metis_tac [DECIDE “(i:num) <= h <=> h = i \/ SUC i <= h”]
QED

Theorem high_bit_pair_scan:
  high_bit_pair n f g = bit_pair_scan n 0 n f g F
Proof
  ‘~(?j. j < n /\ n <= j /\ f j)’ by
    (rpt strip_tac >> decide_tac) >>
  qspecl_then [‘n’, ‘0’, ‘n’, ‘f’, ‘g’] mp_tac bit_pair_scan_prefix >>
  simp [high_bit_pair_def]
QED

Theorem high_bit_pair_lower_bound[local]:
  high_bit_pair n (\j. BIT j a) (\i. BIT i b) ==> 2 ** n <= a * b
Proof
  simp [high_bit_pair_def] >> rpt strip_tac >>
  ‘2 ** (i + j) <= b * a’ by
    metis_tac [EXP_ADD, BIT_IMP_GE_TWOEXP, LESS_MONO_MULT2] >>
  metis_tac [TWOEXP_MONO2, LESS_EQ_TRANS, MULT_COMM]
QED

(* The highest set bits bound even the magnitudes rounded up by one. *)
Theorem no_high_bit_pair_upper_bound[local]:
  a < 2 ** n /\ b < 2 ** n /\
  ~high_bit_pair n (\j. BIT j a) (\i. BIT i b) ==>
  (a + 1) * (b + 1) <= 2 ** SUC n
Proof
  strip_tac >>
  ‘(2:num) ** n <= 2 ** SUC n’ by simp [TWOEXP_MONO2] >>
  Cases_on ‘a = 0’ >-
    (PURE_ASM_REWRITE_TAC [ADD_CLAUSES, MULT_LEFT_1] >>
     metis_tac [DECIDE “b < p /\ p <= q ==> b + 1 <= q:num”]) >>
  Cases_on ‘b = 0’ >-
    (PURE_ASM_REWRITE_TAC [ADD_CLAUSES, MULT_RIGHT_1] >>
     metis_tac [DECIDE “a < p /\ p <= q ==> a + 1 <= q:num”]) >>
  ‘LOG2 a < n /\ LOG2 b < n’ by metis_tac [LT_TWOEXP] >>
  ‘LOG2 b + LOG2 a < n’ by
    (spose_not_then assume_tac >>
     qpat_x_assum ‘~high_bit_pair _ _ _’ mp_tac >>
     simp [high_bit_pair_def] >>
     qexistsl [‘LOG2 b’, ‘LOG2 a’] >> simp [BIT_LOG2]) >>
  ‘a < 2 ** SUC (LOG2 a) /\ b < 2 ** SUC (LOG2 b)’ by simp [LT_TWOEXP] >>
  ‘(a + 1) * (b + 1) <= 2 ** (SUC (LOG2 a) + SUC (LOG2 b))’ by
    (rewrite_tac [EXP_ADD] >> irule LESS_MONO_MULT2 >> decide_tac) >>
  ‘SUC (LOG2 a) + SUC (LOG2 b) <= SUC n’ by decide_tac >>
  metis_tac [TWOEXP_MONO2, LESS_EQ_TRANS]
QED

Theorem unsigned_mul_overflow_bits:
  a < 2 ** n /\ b < 2 ** n ==>
  (2 ** n <= a * b <=>
   high_bit_pair n (\j. BIT j a) (\i. BIT i b) \/ BIT n (a * b))
Proof
  strip_tac >>
  Cases_on ‘high_bit_pair n (\j. BIT j a) (\i. BIT i b)’ >-
    metis_tac [high_bit_pair_lower_bound] >>
  ‘(a + 1) * (b + 1) <= 2 ** SUC n’ by
    metis_tac [no_high_bit_pair_upper_bound] >>
  ‘a * b < (a + 1) * (b + 1)’ by
    (simp [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >> decide_tac) >>
  ‘a * b < 2 ** SUC n’ by decide_tac >>
  simp [bit_mod_threshold, LESS_MOD]
QED

Theorem w2n_unsigned_extend[local]:
  dimindex(:'a) <= dimindex(:'b) ==> w2n (w2w (a:'a word):'b word) = w2n a
Proof
  strip_tac >>
  ‘dimword(:'a) <= dimword(:'b)’ by simp [dimword_def, TWOEXP_MONO2] >>
  ‘w2n (a:'a word) < dimword(:'b)’ by metis_tac [w2n_lt, LESS_LESS_EQ_TRANS] >>
  simp [w2w_def, w2n_n2w, LESS_MOD]
QED

Theorem zero_concat_extend[local]:
  (0w:word1) @@ (a:'a word) = (w2w a:'b word)
Proof
  ‘(((0w:word1) @@ (n2w (w2n a):'a word)):'b word) =
   (n2w (w2n a):'b word)’ by
    (irule word_concat_0 >> simp [w2n_lt]) >>
  fs [GSYM w2w_def]
QED

Theorem bv_umulo_bits:
  dimindex(:'b) = SUC (dimindex(:'a)) ==>
  (w2n (a:'a word) * w2n (b:'a word) >= dimword(:'a) <=>
   high_bit_pair (dimindex(:'a)) (\i. word_bit i a) (\i. word_bit i b) \/
   word_bit (dimindex(:'a))
     ((((0w:word1) @@ a):'b word) * (((0w:word1) @@ b):'b word)))
Proof
  strip_tac >>
  ‘dimindex(:'a) <= dimindex(:'b)’ by simp [] >>
  ‘w2n (a:'a word) < 2 ** dimindex(:'a) /\ w2n b < 2 ** dimindex(:'a)’
    by simp [GSYM dimword_def, w2n_lt] >>
  ‘word_bit (dimindex(:'a)) ((w2w a * w2w b):'b word) =
   BIT (dimindex(:'a)) (w2n a * w2n b)’ by
    simp [word_mul_def, word_bit_n2w, w2n_unsigned_extend] >>
  ASM_REWRITE_TAC [zero_concat_extend] >>
  simp [GSYM bit_w2n, dimword_def, GREATER_EQ, unsigned_mul_overflow_bits]
QED

Theorem bv_umulo_one:
  (w2n (a:word1) * w2n (b:word1) >= dimword(:1)) <=> F
Proof
  ‘dimword(:1) = 2’ by EVAL_TAC >>
  ‘w2n (a:word1) < 2 /\ w2n (b:word1) < 2’ by metis_tac [w2n_lt] >>
  ‘w2n a * w2n b <= 1 * 1’ by (irule LESS_MONO_MULT2 >> decide_tac) >>
  fs []
QED

(* The two high bits also distinguish positive overflow at x = 2 * p,
   where the widened signed product wraps to its minimum value. *)
Theorem signed_mul_bits_in_range[local]:
  0 < (p:int) /\ -(2 * p) <= x /\ x <= 2 * p ==>
  ((x < -p \/ p <= x) <=>
   (2 * p <= x % (4 * p)) <> (p <= x % (2 * p)))
Proof
  strip_tac >>
  ‘0 < (2 * p:int) /\ 0 < 4 * p’ by intLib.ARITH_TAC >>
  ‘~(2 * p < 0:int) /\ ~(4 * p < 0:int)’ by intLib.ARITH_TAC >>
  Cases_on ‘x < 0’ >-
    (‘x % (4 * p) = x + 4 * p’ by
       (irule INT_MOD_UNIQUE >> qexists ‘-1’ >> simp [INT_MUL_LNEG] >>
        intLib.ARITH_TAC) >>
     ‘x % (2 * p) = x + 2 * p’ by
       (irule INT_MOD_UNIQUE >> qexists ‘-1’ >> simp [INT_MUL_LNEG] >>
        intLib.ARITH_TAC) >>
     asm_rewrite_tac [] >> intLib.ARITH_TAC) >>
  ‘x % (4 * p) = x’ by
    (irule INT_MOD_UNIQUE >> qexists ‘0’ >> simp [] >> intLib.ARITH_TAC) >>
  Cases_on ‘x = 2 * p’ >-
    (‘(2 * p:int) <> 0’ by intLib.ARITH_TAC >>
     ‘x % (2 * p) = 0’ by metis_tac [INT_MOD_ID] >>
     asm_rewrite_tac [] >> intLib.ARITH_TAC) >>
  ‘x % (2 * p) = x’ by
    (irule INT_MOD_UNIQUE >> qexists ‘0’ >> simp [] >> intLib.ARITH_TAC) >>
  asm_rewrite_tac [] >> intLib.ARITH_TAC
QED

Theorem signed_mul_high_pair[local]:
  high_bit_pair n (\j. BIT j a) (\i. BIT i b) ==>
  !s t. let (x:int) = if s then -&(a + 1) else &a;
      (y:int) = if t then -&(b + 1) else &b
  in x * y < -&(2 ** n) \/ &(2 ** n) <= x * y
Proof
  strip_tac >> rpt gen_tac >>
  ‘2 ** n <= a * b’ by metis_tac [high_bit_pair_lower_bound] >>
  ‘0 < (2:num) ** n’ by simp [] >>
  ‘0 < a /\ 0 < b’ by (Cases_on ‘a’ >> Cases_on ‘b’ >> fs [MULT]) >>
  ‘2 ** n < (a + 1) * b /\ 2 ** n < a * (b + 1) /\
   2 ** n <= (a + 1) * (b + 1)’ by
    (simp [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >> decide_tac) >>
  Cases_on ‘s’ >> Cases_on ‘t’ >>
  simp [INT_MUL_LNEG, INT_MUL_RNEG, INT_MUL, INT_LT_NEG] >>
  intLib.ARITH_TAC
QED

Theorem signed_mul_no_high_pair[local]:
  a < 2 ** n /\ b < 2 ** n /\
  ~high_bit_pair n (\j. BIT j a) (\i. BIT i b) ==>
  !s t. let (x:int) = if s then -&(a + 1) else &a;
      (y:int) = if t then -&(b + 1) else &b
  in -(2 * &(2 ** n)) <= x * y /\ x * y <= 2 * &(2 ** n)
Proof
  strip_tac >> rpt gen_tac >>
  ‘(a + 1) * (b + 1) <= 2 * 2 ** n’ by
    metis_tac [no_high_bit_pair_upper_bound, EXP] >>
  ‘a * b <= (a + 1) * (b + 1) /\
   (a + 1) * b <= (a + 1) * (b + 1) /\
   a * (b + 1) <= (a + 1) * (b + 1)’ by
    (rpt conj_tac >> irule LESS_MONO_MULT2 >> decide_tac) >>
  Cases_on ‘s’ >> Cases_on ‘t’ >>
  simp [INT_MUL_LNEG, INT_MUL_RNEG, INT_MUL, INT_LE_NEG] >>
  intLib.ARITH_TAC
QED

Definition ones_magnitude_def:
  ones_magnitude (a:'a word) = w2n (if word_msb a then ~a else a)
End

Theorem word_msb_w2n[local]:
  word_msb (a:'a word) <=> words$INT_MIN(:'a) <= w2n a
Proof
  Cases_on ‘a’ >> simp [word_msb_n2w_numeric, w2n_n2w, LESS_MOD]
QED

Theorem w2n_ones_comp[local]:
  w2n (~a:'a word) = dimword(:'a) - 1 - w2n a
Proof
  Cases_on ‘a’ >> simp [word_1comp_n2w, w2n_n2w] >>
  irule LESS_MOD >> assume_tac (INST_TYPE [alpha |-> “:'a”] ZERO_LT_dimword) >>
  decide_tac
QED

Theorem w2i_ones_magnitude[local]:
  w2i (a:'a word) =
    if word_msb a then -&(ones_magnitude a + 1) else &(ones_magnitude a)
Proof
  Cases_on ‘word_msb (a:'a word)’ >>
  ASM_REWRITE_TAC [w2i_def, ones_magnitude_def] >>
  ‘0 < w2n a’ by
    metis_tac [word_msb_w2n, wordsTheory.ZERO_LT_INT_MIN,
               LESS_LESS_EQ_TRANS] >>
  ‘w2n a < dimword(:'a)’ by simp [w2n_lt] >>
  ‘dimword(:'a) - w2n a < dimword(:'a)’ by decide_tac >>
  ‘w2n (-a) = dimword(:'a) - w2n a’ by
    ASM_SIMP_TAC std_ss [word_2comp_def, w2n_n2w, LESS_MOD] >>
  ASM_REWRITE_TAC [w2n_ones_comp] >>
  simp [] >> decide_tac
QED

Theorem ones_magnitude_bound[local]:
  ones_magnitude (a:'a word) < 2 ** (dimindex(:'a) - 1)
Proof
  Cases_on ‘word_msb (a:'a word)’ >>
  fs [ones_magnitude_def, w2n_ones_comp, word_msb_w2n,
      dimword_IS_TWICE_INT_MIN, wordsTheory.INT_MIN_def] >>
  decide_tac
QED

Theorem ones_magnitude_bit[local]:
  i < dimindex(:'a) ==>
  (BIT i (ones_magnitude (a:'a word)) <=> word_bit i a <> word_msb a)
Proof
  strip_tac >>
  Cases_on ‘word_msb (a:'a word)’ >>
  simp [ones_magnitude_def, bit_w2n, word_bit_thm, word_1comp_def, FCP_BETA]
QED

Theorem bv_smulo_bits:
  dimindex(:'b) = SUC (dimindex(:'a)) ==>
  (w2i (a:'a word) * w2i (b:'a word) < integer_word$INT_MIN(:'a) \/
   w2i a * w2i b > integer_word$INT_MAX(:'a) <=>
   high_bit_pair (dimindex(:'a) - 1)
     (\i. word_bit i a <> word_msb a) (\i. word_bit i b <> word_msb b) \/
   word_bit (dimindex(:'a)) ((sw2sw a * sw2sw b):'b word) <>
   word_bit (dimindex(:'a) - 1) ((sw2sw a * sw2sw b):'b word))
Proof
  strip_tac >>
  ‘dimindex(:'a) - 1 < dimindex(:'a)’ by
    (assume_tac (INST_TYPE [alpha |-> “:'a”] DIMINDEX_GT_0) >> decide_tac) >>
  ‘dimindex(:'a) = SUC (dimindex(:'a) - 1)’ by decide_tac >>
  ‘dimindex(:'a) <= dimindex(:'b)’ by decide_tac >>
  ‘(sw2sw (a:'a word):'b word) = i2w (w2i a) /\
   (sw2sw (b:'a word):'b word) = i2w (w2i b)’ by
    metis_tac [sw2sw_i2w, w2i_ge, w2i_le, i2w_w2i] >>
  ‘dimindex(:'a) < dimindex(:'b) /\
   dimindex(:'a) - 1 < dimindex(:'b)’ by decide_tac >>
  ASM_SIMP_TAC std_ss [word_i2w_mul, word_bit_i2w_threshold] >>
  PURE_REWRITE_TAC [integer_wordTheory.INT_MIN, integer_wordTheory.INT_MAX_def,
             wordsTheory.INT_MIN_def, int_gt] >>
  Q.ABBREV_TAC ‘n = dimindex(:'a) - 1’ >>
  ‘dimindex(:'a) = SUC n’ by fs [Abbr ‘n’] >>
  ‘high_bit_pair n (\i. word_bit i a <> word_msb a)
                   (\i. word_bit i b <> word_msb b) =
   high_bit_pair n (\i. BIT i (ones_magnitude a))
                   (\i. BIT i (ones_magnitude b))’ by
     (simp [high_bit_pair_def] >>
      ‘!i. i < n ==> i < dimindex(:'a)’ by decide_tac >>
      metis_tac [ones_magnitude_bit]) >>
  ‘(2:num) ** SUC n = 2 * 2 ** n’ by rewrite_tac [EXP] >>
  ‘(2:num) ** SUC (SUC n) = 4 * 2 ** n’ by simp [EXP, MULT_ASSOC] >>
  ASM_REWRITE_TAC [GSYM INT_MUL,
    intLib.ARITH_PROVE “p - 1 < x <=> p <= (x:int)”] >>
  Cases_on ‘high_bit_pair n (\i. BIT i (ones_magnitude a))
                           (\i. BIT i (ones_magnitude b))’ >-
    (drule_then (qspecl_then [‘word_msb a’, ‘word_msb b’] mp_tac)
       signed_mul_high_pair >>
     ASM_SIMP_TAC bool_ss [LET_THM, w2i_ones_magnitude] >> tautLib.TAUT_TAC) >>
  ‘ones_magnitude a < 2 ** n /\ ones_magnitude b < 2 ** n’ by
    simp [ones_magnitude_bound, Abbr ‘n’] >>
  ‘-(2 * &(2 ** n)) <= w2i a * w2i b /\ w2i a * w2i b <= 2 * &(2 ** n)’ by
    (drule_all_then (qspecl_then [‘word_msb a’, ‘word_msb b’] mp_tac)
       signed_mul_no_high_pair >>
     ASM_SIMP_TAC bool_ss [LET_THM, w2i_ones_magnitude] >> tautLib.TAUT_TAC) >>
  ‘0 < (&(2 ** n):int)’ by simp [] >>
  drule_all_then mp_tac signed_mul_bits_in_range >>
  ASM_REWRITE_TAC [] >> tautLib.TAUT_TAC
QED

Theorem bv_smulo_one:
  (w2i (a:word1) * w2i (b:word1) < integer_word$INT_MIN(:1) \/
   w2i a * w2i b > integer_word$INT_MAX(:1)) <=> (a && b = 1w)
Proof
  ‘!w:word1. w = 0w \/ w = 1w’ by wordsLib.WORD_DECIDE_TAC >>
  qpat_x_assum ‘!w:word1. _’ (fn th =>
    qspec_then ‘a’ strip_assume_tac th >>
    qspec_then ‘b’ strip_assume_tac th) >>
  ASM_REWRITE_TAC [] >> EVAL_TAC
QED
