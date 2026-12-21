(* Exact fixed legacy provider; no arbitrary theorem catalogue. *)
structure SmtLib_NumericStock :> SmtLib_NumericStock =
struct
  val exp_one_rewrites =
  let
    val th = Drule.SPEC_ALL arithmeticTheory.EXP_1
  in
    List.map Drule.GEN_ALL [Thm.CONJUNCT1 th, Thm.CONJUNCT2 th]
  end

  val INT_EXP_1 = HolSmtTheory.INT_EXP_1
  val INT_EXP_BASE_1 = HolSmtTheory.INT_EXP_BASE_1
  val INT_EXP_2 = HolSmtTheory.INT_EXP_2
  val INT_EXP_3 = HolSmtTheory.INT_EXP_3

  val int_add = Conv.GSYM integerTheory.INT_ADD
  val int_mul = Conv.GSYM integerTheory.INT_MUL
  val int_num_sub = int_arithTheory.INT_NUM_SUB
  val int_num_ediv = HolSmtTheory.INT_NUM_EDIV
  val int_num_emod = HolSmtTheory.INT_NUM_EMOD

  val residual_image_rewrites =
    [int_add, int_mul, int_num_sub, int_num_ediv, int_num_emod]

  val num_transfer_rewrites = [
    HolSmtTheory.int_num_floor_total,
    HolSmtTheory.int_num_ceiling_total,
    HolSmtTheory.num_floor_to_int_eq,
    HolSmtTheory.num_ceiling_to_int_eq,
    HolSmtTheory.num_floor_nonpos,
    HolSmtTheory.num_sub_assoc,
    integerTheory.NUM_OF_INT,
    integerTheory.Num_EQ_ABS,
    integerTheory.INT_ABS,
    (* Prefer the guarded cancellation when a transferred natural has its
       standard non-negativity hypothesis; Num_EQ_ABS remains the total
       fallback for genuinely unguarded integer-to-natural conversions. *)
    HolSmtTheory.NUM_TO_INT_GUARDED,
    intrealTheory.INT_NUM_FLOOR,
    intrealTheory.INT_NUM_CEILING,
    realTheory.NUM_CEILING_BASE,
    (* Eliminate symbolic natural exponents whenever their real base makes
       the result independent of the exponent or establishes its sign. *)
    realTheory.POW_ONE,
    realTheory.REAL_POW_LT,
    (* These definitions can be introduced by ADD_THEOREMS_TAC after the
       first transfer pass.  Keep the final pass in the SMT-LIB fragment
       rather than serializing their quantified HOL definitions. *)
    integerTheory.INT_MAX,
    integerTheory.INT_MIN,
    HolSmtTheory.real_div_smt_rdiv,
    integerTheory.INT_POS,
    Conv.GSYM integerTheory.INT_INJ,
    Conv.GSYM integerTheory.INT_LE,
    Conv.GSYM integerTheory.INT_LT,
    int_add,
    int_mul
  ] @ exp_one_rewrites @
    (* These equations only match syntactic numerals.  Keeping both base and
       step equations lets SIMP unfold every literal exponent, rather than
       the historical 1/2/3 subset, while leaving symbolic exponents alone. *)
    [Thm.CONJUNCT1 arithmeticTheory.EXP,
     Thm.CONJUNCT2 arithmeticTheory.EXP,
     Thm.CONJUNCT1 integerTheory.int_exp,
     Thm.CONJUNCT2 integerTheory.int_exp] @ [
    arithmeticTheory.ZERO_LT_EXP,
    Conv.GSYM integerTheory.INT_EXP,
    INT_EXP_1,
    INT_EXP_BASE_1,
    INT_EXP_2,
    INT_EXP_3,
    integerTheory.INT,
    int_num_sub,
    int_num_ediv,
    int_num_emod,
    Conv.GSYM int_arithTheory.INT_NUM_DIVIDES,
    int_arithTheory.INT_NUM_COND,
    arithmeticTheory.GREATER_DEF,
    arithmeticTheory.GREATER_EQ,
    (* Rewrite inequalities against MAX before num-to-int transfer.  This
       keeps tautological bounds such as [y <= MAX x y] out of the much more
       expensive integer/absolute-value encoding. *)
    Thm.CONJUNCT1 (Drule.SPEC_ALL arithmeticTheory.MAX_LE),
    arithmeticTheory.MAX_DEF,
    arithmeticTheory.MIN_DEF,
    Drule.GEN_ALL (Thm.SYM intrealTheory.real_of_int_num)
  ]

  datatype residual_cast_range =
      SkipCast | OrdinaryCast | RetainSpecializedCast

  fun residual_int_of_num_range_thms
        {classify,opaque_image,has_universal} roots =
    let
      val ordinary = ref Term.empty_tmset
      val retained = ref Term.empty_tmset
      val needs_universal = ref false
      fun is_cast tm = Term.is_const tm andalso
        Term.same_const tm intSyntax.int_injection
      (* The second term has the emitter's scoped binders. Only specialize
         the theorem with the original operand, preserving its syntax. *)
      fun collect bound =
        let
          val seen = SmtPointerTable.new
            {hint = SmtReplayImport.pointer_code 4, initial = 2039,
             plateau = Array.maxLen}
          fun captures_bound tm =
            not (List.null bound) andalso
            let val free = SmtReplayImport.free_variables_dag tm in
              List.exists (fn v => HOLset.member (free, v)) bound
            end
          fun record_cast tm operand original =
            let val captured = captures_bound operand in
              case classify (tm, operand, captured) of
                SkipCast => ()
              | OrdinaryCast =>
                  if captured then needs_universal := true
                  else ordinary := HOLset.add (!ordinary, original)
              | RetainSpecializedCast =>
                  if captured then ()
                  else retained := HOLset.add (!retained, original)
            end
          fun visit (original, tm) =
            if Term.is_comb tm then
              SmtPointerTable.memo seen tm (fn () =>
                let
                  val (operator, operand) = Term.dest_comb tm
                  val (orig_operator, orig_operand) =
                    if Portable.pointer_eq (original, tm) then
                      (operator, operand)
                    else Term.dest_comb original
                in
                  if is_cast operator then
                    if numSyntax.is_numeral operand then ()
                    else (record_cast tm operand orig_operand;
                          visit (orig_operand, operand))
                  else if opaque_image (operator, operand, captures_bound)
                  then ()
                  else (visit (orig_operator, operator);
                        visit (orig_operand, operand))
                end)
            else if Term.is_abs tm then
              SmtPointerTable.memo seen tm (fn () =>
                let
                  val (v, body) = Term.dest_abs tm
                  val orig_body =
                    if Portable.pointer_eq (original, tm) then body
                    else #2 (Term.dest_abs original)
                in collect (v :: bound) (orig_body, body) end)
            else if is_cast tm then needs_universal := true
            else ()
        in visit end
      val () = List.app (collect []) roots
      val range = integerTheory.INT_POS
      val selected =
        if has_universal orelse !needs_universal then !retained
        else HOLset.union (!ordinary, !retained)
      val ground = List.map (fn tm => Thm.SPEC tm range)
        (HOLset.listItems selected)
      val facts =
        if !needs_universal andalso not has_universal then range :: ground
        else ground

      (* Only the arithmetic pass's generated positivity theorems may be
         omitted. It can generalize an instance over its enclosing binders. *)
      fun covers (original, scoped) =
        (has_universal orelse !needs_universal) andalso
        let
          val (bound, body) = boolSyntax.strip_forall scoped
        in
          intSyntax.is_leq body andalso
          let val (left, cast) = intSyntax.dest_leq body in
            Term.aconv left intSyntax.zero_tm andalso
            intSyntax.is_injected cast andalso
            let
              val operand = intSyntax.dest_injected cast
              val free = SmtReplayImport.free_variables_dag operand
              val captured = List.exists
                (fn v => HOLset.member (free, v)) bound
            in
              not (numSyntax.is_numeral operand) andalso
              classify (cast, operand, captured) = OrdinaryCast andalso
              (captured orelse
               let
                 val (_, orig_body) = boolSyntax.strip_forall original
                 val orig_cast = #2 (intSyntax.dest_leq orig_body)
                 val orig_operand = intSyntax.dest_injected orig_cast
               in
                 HOLset.member (!ordinary, orig_operand) andalso
                 not (HOLset.member (!retained, orig_operand))
               end)
            end
          end
        end
    in
      {facts=facts, covers=covers}
    end

  local
    structure A = arithmeticTheory
    structure I = integerTheory
    structure IR = intrealTheory
    structure R = realTheory
    structure RA = realaxTheory
  in
    fun thms_per_const preserve_num const =
    let
      val { Thy, Name, Ty } = Term.dest_thy_const const
      val bool = Type.bool
      val num = numSyntax.num
      val op--> = Type.-->
      infixr 3 -->
    in
      (* NOTE: when adding a theorem to the list below, make sure that it
         doesn't have any free var -- otherwise, ASSUME_TAC will specialize
         the theorem to any free var in the goal that happens to have the same
         name, which very often is not what is desired. As an example,
         integerTheory's `INT_POW` should not be added -- instead, add
         `int_exp`. If no appropriate quantified theorem is available,
         `Drule.GEN_ALL` can be used to quantify all free vars in a theorem.

         Also, make sure the theorem is really needed -- some theorems seem to
         cause an explosion in the time needed to solve some goals, often
         making Z3 unable to solve them -- and it's not always easy to tell a
         priori which ones do. As an example, arithmeticTheory.EXP_1 doesn't
         seem to cause issues, but EXP_2 prevents Z3 from solving
         ``x DIV 42 <= x``. *)
      case (Thy, Name) of
        ("arithmetic", "*") =>
          if preserve_num then [I.NUM_INT_MUL] else []
      | ("arithmetic", "+") => if preserve_num then [I.INT_ADD] else []
      | ("arithmetic", "-") =>
          if preserve_num then [int_arithTheory.INT_NUM_SUB] else []
      | ("arithmetic", "<=") => if preserve_num then [I.INT_LE] else []
      | ("arithmetic", ">") => if preserve_num then [A.GREATER_DEF] else []
      | ("arithmetic", ">=") => if preserve_num then [A.GREATER_EQ] else []
      | ("arithmetic", "DIV") =>
          if preserve_num then [I.NUM_INT_EDIV] else []
      | ("arithmetic", "EXP") =>
          if preserve_num then [A.EXP, A.EXP_1, A.EXP_POS] else []
      | ("arithmetic", "MAX") => if preserve_num then [A.MAX_DEF] else []
      | ("arithmetic", "MIN") => if preserve_num then [A.MIN_DEF] else []
      | ("arithmetic", "MOD") =>
          if preserve_num then [I.NUM_INT_EMOD] else []
      | ("integer", "Num") =>
          if preserve_num then [I.INT_OF_NUM, I.NUM_OF_INT] else []
      | ("integer", "int_div") => [ I.INT_DIV_EDIV ]
      | ("integer", "int_exp") => [ I.int_exp ]
      | ("integer", "int_max") => [ I.INT_MAX ]
      | ("integer", "int_min") => [ I.INT_MIN ]
      | ("integer", "int_mod") => [ I.INT_MOD_EMOD ]
      | ("integer", "int_of_num") =>
          if preserve_num then [I.INT_OF_NUM, I.INT_POS, I.NUM_OF_INT]
          else []
      | ("integer", "int_quot") => [ I.INT_QUOT_EDIV ]
      | ("integer", "int_rem") => [ I.INT_REM_EMOD ]
      | ("intreal", "INT_CEILING") => []
      | ("marker", "Abbrev") => [ markerTheory.Abbrev_def ]
      | ("min", "=") =>
          if preserve_num andalso
             Type.compare (Ty, num --> num --> bool) = EQUAL then
            [I.INT_INJ]
          else
            []
      | ("num", "SUC") => if preserve_num then [I.INT] else []
      | ("prim_rec", "<") => if preserve_num then [I.INT_LT] else []
      | ("realax", "/") => [ HolSmtTheory.real_div_smt_rdiv ]
      | ("realax", "NUM_CEILING") => [ IR.INT_NUM_CEILING, R.NUM_CEILING_BASE ]
      | ("realax", "NUM_FLOOR") => [ IR.INT_NUM_FLOOR, R.NUM_FLOOR_BASE ]
      | ("realax", "abs") => [ R.abs ]
      | ("realax", "inv") => [ R.REAL_INV_1OVER ]
      | ("realax", "max") => [ RA.real_max ]
      | ("realax", "min") => [ RA.real_min ]
      | ("realax", "pow") => [ R.POW_2, R.POW_ONE, R.REAL_POW_LT, RA.real_pow ]
      | ("realax", "real_of_num") =>
          [ Drule.GEN_ALL (Thm.SYM IR.real_of_int_num) ]
      | _ => []
    end
  end

  val bag_count_rewrites =
    [integerTheory.Num_EQ_ABS, int_arithTheory.INT_NUM_SUB,
     int_arithTheory.INT_NUM_COND]

  val rewrites = num_transfer_rewrites
  val for_head_preserving_num = thms_per_const
end
