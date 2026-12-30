structure intLinarith :> intLinarith =
struct

open HolKernel Conv Drule

(* Moscow ML's [Arbint.rem] has the quotient's sign, not the dividend's. *)
fun remainder (m, n) = Arbint.- (m, Arbint.* (Arbint.quot (m, n), n))

val operator_value =
  linarithData.operator_value
    {literal = intSyntax.int_of_term,
     operands =
       {unary = [(intSyntax.negate_tm, Arbint.~)],
        binary = [(intSyntax.plus_tm, Arbint.+),
                  (intSyntax.minus_tm, Arbint.-),
                  (intSyntax.mult_tm, Arbint.* )]},
     operators =
       {unary = [(intSyntax.absval_tm, Arbint.abs)],
        binary = [(intSyntax.min_tm, Arbint.min),
                  (intSyntax.max_tm, Arbint.max)]},
     quotients = [(intSyntax.div_tm, Arbint.div),
                  (intSyntax.mod_tm, Arbint.mod),
                  (intSyntax.quot_tm, Arbint.quot),
                  (intSyntax.rem_tm, remainder)]}

fun dest_lit tm =
  Arbrat.fromAInt
    (intSyntax.int_of_term tm handle HOL_ERR _ => operator_value tm)

fun mk_lit value = intSyntax.term_of_int (Arbrat.toAInt value)

val ac_ops : linarithCancel.ac_ops =
  {dest_less = intSyntax.dest_less,
   dest_leq = intSyntax.dest_leq,
   strip_plus = intSyntax.strip_plus,
   mk_plus = intSyntax.mk_plus,
   assoc = integerTheory.INT_ADD_ASSOC,
   comm = integerTheory.INT_ADD_COMM,
   rid = integerTheory.INT_ADD_RID,
   ac_fallback = NONE}

(* intReduce leaves zero divided by a negative literal. *)
val evaluate_conv =
  computeLib.CBV_CONV
    (computeLib.add_thms [linarithInstTheory.INT_ZERO_QUOTIENTS]
       (intReduce.add_int_compset reduceLib.num_compset))

(* Turns into a literal whatever dest_lit reads as one, wherever the
   search meets it: under the operators it takes apart, and in the base
   of a power, which INT_POLY_CONV evaluates only between literals.  What
   the search takes for an atom must have one form in every row, or rows
   do not cancel, so nothing else is evaluated. *)
fun literals_conv tm =
  if intSyntax.is_plus tm orelse intSyntax.is_minus tm orelse
     intSyntax.is_mult tm
  then BINOP_CONV literals_conv tm
  else if intSyntax.is_negated tm then
    (RAND_CONV literals_conv THENC
     TRY_CONV (REWR_CONV integerTheory.INT_NEGNEG ORELSEC
               REWR_CONV integerTheory.INT_NEG_0)) tm
  else if intSyntax.is_exp tm then LAND_CONV literals_conv tm
  else if Lib.can operator_value tm then evaluate_conv tm
  else raise UNCHANGED

val expression_conv =
  linarithCancel.mk_expression_conv intSyntax.int_ty
    [literals_conv,
     TRY_CONV intLib.INT_POLY_CONV,
     TRY_CONV intSimps.ADDR_CANON_CONV]

val norm_conv =
  linarithCancel.mk_norm_conv
    {ac = ac_ops,
     ty = intSyntax.int_ty,
     leq_cancel = integerTheory.INT_LE_LADD,
     less_cancel = integerTheory.INT_LT_LADD,
     eq_cancel = integerTheory.INT_EQ_LADD,
     expression_conv = expression_conv,
     reduce_conv = intReduce.RED_CONV,
     refl_thms =
       [integerTheory.INT_LT_REFL, integerTheory.INT_LE_REFL]}

fun nonzero_literal divisor =
  if not (intSyntax.is_int_literal divisor) then NONE
  else
    SOME
      (EQT_ELIM
        (intReduce.REDUCE_CONV
          (boolSyntax.mk_neg
            (boolSyntax.mk_eq (divisor, intSyntax.zero_tm)))))
    handle HOL_ERR _ => NONE

val dest_divmod =
  linarithData.dest_divmod
    {dest_div=intSyntax.dest_div,dest_mod=intSyntax.dest_mod}

(* INT_DIVISION exposes directly the quotient/remainder facts represented
   existentially by INT_DIV_P and INT_MOD_P, without adding split cases. *)
fun division_facts dividend divisor nonzero =
  let
    val division =
      Thm.SPEC dividend
        (Thm.MP
          (Thm.SPEC divisor integerTheory.INT_DIVISION)
          nonzero)
    val sign =
      intReduce.REDUCE_CONV
        (intSyntax.mk_less (divisor, intSyntax.zero_tm))
  in
    CONJUNCTS
      (simpLib.SIMP_RULE boolSimps.bool_ss [sign] division)
  end

val nonneg =
  linarithData.injected_nonneg intSyntax.dest_injected integerTheory.INT_POS

(* atom_facts sees every atom of every carrier.  The Num arm deliberately
   fires on natural-number atoms; the divmod arm declines everything
   outside the integers. *)
fun atom_facts tm =
  case Lib.total intSyntax.dest_Num tm of
      SOME i => [Thm.SPEC i integerTheory.INT_OF_NUM]
    | NONE =>
        case dest_divmod tm of
            NONE => []
          | SOME (dividend, divisor) =>
              case nonzero_literal divisor of
                  NONE => []
                | SOME nonzero =>
                    division_facts dividend divisor nonzero

val instance : linarithData.linarith_instance =
  {ty = intSyntax.int_ty,
   discrete = SOME {lessD = [integerTheory.INT_LT_LE1]},
   dest =
     {dest_plus = intSyntax.dest_plus,
      dest_minus = SOME intSyntax.dest_minus,
      dest_neg = SOME intSyntax.dest_negated,
      dest_mult = intSyntax.dest_mult,
      dest_div = NONE,
      dest_suc = NONE,
      dest_lit = dest_lit,
      mk_lit = mk_lit,
      dest_less = intSyntax.dest_less,
      dest_leq = intSyntax.dest_leq},
   kit =
     {add_mono =
        [integerTheory.INT_LE_ADD2,
         integerTheory.INT_LT_ADD2,
         integerTheory.INT_LET_ADD2,
         integerTheory.INT_LTE_ADD2],
      mult_mono =
        [linarithInstTheory.INT_LE_LMUL_POS,
         linarithInstTheory.INT_LT_LMUL_POS],
      not_less = integerTheory.INT_NOT_LT,
      not_le = integerTheory.INT_NOT_LE,
      neqE = linarithInstTheory.INT_NEQ_E,
      nonneg = nonneg},
   norm_conv = norm_conv,
   nnf_rules = [],
   pre_split =
     [linarithInstTheory.INT_MIN_SPLIT,
      linarithInstTheory.INT_MAX_SPLIT,
      linarithInstTheory.INT_ABS_SPLIT],
   atom_facts = atom_facts}

(* Reflect the comparison, then read the round trip through Num as
   absolute value. Keep the original reading under nested operators. *)
val comparisons =
  let
    val n = Term.mk_var ("n",numSyntax.num)
    val i = Term.mk_var ("i",intSyntax.int_ty)
    val v = intSyntax.mk_Num i
    fun project args =
      GEN_ALL (Rewrite.PURE_REWRITE_RULE [integerTheory.Num_EQ_ABS]
                 (SYM (SPECL args integerTheory.INT_LE)))
  in map project [[n,v],[v,n]] end

fun register () =
  linarithPost.register_order_neutral
    [intReduce.INT_REDUCE_ss] comparisons instance

val _ = register ()

val _ =
  linarithData.register_order_neutral_injection
    {from_ty = numSyntax.num,
     to_ty = intSyntax.int_ty,
     inj = intSyntax.int_injection,
     hom =
       {le = integerTheory.INT_LE,
        lt = integerTheory.INT_LT,
        eq = integerTheory.INT_INJ,
        add = integerTheory.INT_ADD,
        mul = integerTheory.INT_MUL}}

end
