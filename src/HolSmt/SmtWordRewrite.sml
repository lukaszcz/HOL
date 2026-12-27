(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtWordRewrite : sig
  val word_muldiv_laws : Thm.thm list
  val prove : Term.term -> Thm.thm
end =
struct
  open boolSyntax wordsSyntax
  infix 8 ++
  val op ++ = simpLib.++

  val ERR = Feedback.mk_HOL_ERR "SmtWordRewrite"
  val word_muldiv_laws = Drule.CONJUNCTS cpcRewriteTheory.word_muldiv_laws
  val normalized_laws =
    [cpcRewriteTheory.lsl_concat_width, cpcRewriteTheory.neg_lsl_concat_width,
     cpcRewriteTheory.highest_lsl_concat_width,
     cpcRewriteTheory.lsr_concat_width, cpcRewriteTheory.word_low_concat]

  (* Index both complete equations and the sides that determine every
     variable and type of a rewrite. A complete equation can determine
     extraction widths that are absent from its left side. *)
  fun indexed pattern laws =
    List.foldl (fn (law, net) =>
      let
        val theorem = Drule.SPEC_ALL law
        val result = #2 (strip_imp (Thm.concl theorem))
      in
        case pattern (Thm.concl theorem, result) of
          SOME tm => Net.insert (tm, (tm, theorem)) net
        | NONE => net
      end) Net.empty laws
  val equations = indexed (SOME o #2) (word_muldiv_laws @ normalized_laws)
  val rewrites = indexed (fn (law, result) =>
    let val source = lhs result in
      if List.all (fn x => Term.free_in x source) (Term.free_vars law) andalso
         List.all (fn ty => Lib.mem ty (Term.type_vars_in_term source))
           (Term.type_vars_in_term law)
      then SOME source else NONE
    end) word_muldiv_laws

  val log2 = Term.prim_mk_const {Thy = "bit", Name = "LOG2"}
  fun log2_literal tm =
    let
      val operand = Term.rand tm
      val n = numSyntax.dest_numeral operand
      val _ = if n = Arbnum.zero then raise Conv.UNCHANGED else ()
      val k = numSyntax.mk_numeral (Arbnum.log2 n)
      val law = Drule.SPECL [operand, k] bitTheory.LOG2_UNIQUE
      val condition = #1 (dest_imp (Thm.concl law))
    in
      Thm.MP law
        (Drule.EQT_ELIM (SmtReplayCanon.ground_evaluate_conv condition))
    end
  val log2_ss =
    let val input = Term.genvar (#1 (Type.dom_rng (Term.type_of log2))) in
      simpLib.std_conv_ss
        {name = "LOG2_LITERAL", pats = [Term.mk_comb (log2, input)],
         conv = log2_literal}
    end

  val guard_ss = boolSimps.bool_ss ++ wordsLib.SIZES_ss ++
    numSimps.REDUCE_ss ++ intReduce.INT_REDUCE_ss ++ log2_ss
  val guard_defs = [HolSmtTheory.smt_int_ispow2_def,
                    HolSmtTheory.smt_int_log2_def, fcpTheory.finite_one,
                    fcpTheory.index_one]

  val reduce_guard = simpLib.SIMP_CONV guard_ss guard_defs

  fun guard context tm =
    let
      val reduced = reduce_guard tm
      val remaining = rhs (Thm.concl reduced)
      fun evaluate () =
        if SmtReplayImport.has_free_variables_dag remaining orelse
           not (null (Term.type_vars_in_term remaining)) then
          raise ERR "guard" "side condition is symbolic"
        else Drule.EQT_ELIM (SmtReplayCanon.ground_evaluate_conv remaining)
      fun assume () =
        let val assumptions = Susp.force context in
          case List.find (fn th =>
                 Library.same_term remaining (Thm.concl th)) assumptions of
            SOME th => th
          | NONE => Drule.EQT_ELIM
              (simpLib.SIMP_CONV guard_ss assumptions remaining)
        end
    in
      if Term.aconv remaining T then Drule.EQT_ELIM reduced
      else Thm.EQ_MP (Thm.SYM reduced)
        (evaluate () handle Feedback.HOL_ERR _ => assume ()
                          | Conv.UNCHANGED => assume ())
    end

  fun first_match net assumptions tm =
    let
      fun candidate (pattern, theorem) =
        let
          val instance =
            Drule.INST_TY_TERM (Term.match_term pattern tm) theorem
          val (prems, _) = strip_imp (Thm.concl instance)
        in
          SOME (Drule.LIST_MP (List.map (guard assumptions) prems) instance)
        end
        handle Feedback.HOL_ERR _ => NONE
             | Conv.UNCHANGED => NONE
      fun first [] = NONE
        | first (item :: rest) =
            case candidate item of NONE => first rest | success => success
    in
      first (Net.match tm net)
    end

  fun exact assumptions tm =
    if not (is_eq tm) then NONE
    else
      case first_match equations assumptions tm of
        NONE => Option.map Thm.SYM
          (first_match equations assumptions (mk_eq (rhs tm, lhs tm)))
      | some => some

  fun holsmt name = Term.prim_mk_const {Thy = "HolSmt", Name = name}
  val smt_div = holsmt "smt_bvudiv"
  val unary_heads =
    [w2n_tm, integer_wordSyntax.i2w_tm, integer_wordSyntax.w2i_tm]
  val binary_heads =
    [word_mul_tm, word_div_tm, word_mod_tm, word_rem_tm, word_quot_tm,
     integer_wordSyntax.word_smod_tm, smt_div, holsmt "smt_bvsdiv",
     holsmt "smt_bvsmod"]

  fun power n =
    if n = Arbnum.zero then NONE
    else let val k = Arbnum.log2 n in
      if Arbnum.pow (Arbnum.two, k) = n then SOME k else NONE
    end

  fun literal_power negative literal =
    case Lib.total dest_mod_word_literal literal of
      NONE => NONE
    | SOME (n, width) =>
        case power n of
          SOME k => SOME (false, numSyntax.mk_numeral k)
        | NONE =>
            if negative andalso n <> Arbnum.zero andalso
               Arbnum.plus1 (Arbnum.log2 n) = width
            then Option.map (fn k => (true, numSyntax.mk_numeral k))
              (power (Arbnum.- (Arbnum.pow (Arbnum.two, width), n)))
            else NONE

  val mul_shift = Conv.GSYM wordsTheory.WORD_MUL_LSL
  val neg_mul_shift = cpcRewriteTheory.mul_neg_pow2_shift

  fun reduce_operand path theorem =
    Conv.CONV_RULE (Conv.LAND_CONV (path wordsLib.WORD_EVAL_CONV)) theorem

  fun binary tm =
    if Term.is_comb tm andalso Term.is_comb (Term.rator tm) then
      let val (operator, b) = Term.dest_comb tm
          val (head, a) = Term.dest_comb operator
      in SOME (head, a, b) end
    else NONE

  fun normalize_power assumptions tm =
    (case binary tm of
        SOME (head, a, b) =>
          if Term.same_const head word_mul_tm then
            (case literal_power true a of
              NONE => NONE
            | SOME (negative, k) =>
                SOME (reduce_operand Conv.LAND_CONV
                  (Drule.ISPECL [b, k]
                    (if negative then neg_mul_shift else mul_shift))))
          else
            (case if Term.same_const head smt_div then
                    SOME cpcRewriteTheory.udiv_pow2_shift
                  else if Term.same_const head word_div_tm then
                    SOME (Conv.GSYM wordsTheory.WORD_DIV_LSR)
                  else if Term.same_const head word_mod_tm then
                    SOME cpcRewriteTheory.urem_pow2_extract
                  else NONE of
               NONE => NONE
             | SOME law =>
                 case literal_power false b of
                   SOME (_, k) =>
                     let
                       val instance = Drule.ISPECL [a, k] law
                       val (prems, _) = strip_imp (Thm.concl instance)
                     in
                       SOME (reduce_operand Conv.RAND_CONV
                         (Drule.LIST_MP (List.map (guard assumptions) prems)
                           instance))
                     end
                 | NONE => NONE)
      | NONE => NONE)
    handle Feedback.HOL_ERR _ => NONE
         | Conv.UNCHANGED => NONE

  val product_units = Conv.FIRST_CONV (List.map Conv.REWR_CONV
    (List.take
       (Drule.CONJUNCTS (Drule.SPEC_ALL wordsTheory.WORD_MULT_CLAUSES), 4)))
  val factor_product =
    Conv.REWR_CONV cpcRewriteTheory.word_product_coefficients

  fun multiply (left, right) =
    let
      val head = Term.rator (Term.rator
        (mk_word_mul (lhs (Thm.concl left), lhs (Thm.concl right))))
    in Thm.MK_COMB (Thm.MK_COMB (Thm.REFL head, left), right) end

  (* Pull coefficients out as each product is rebuilt from its operands.
     The payload keeps the source product's sharing and order. *)
  fun gather_product tm =
    let
      val (left, right) = dest_word_mul tm
      fun coefficient operand =
        if is_word_literal operand then SOME (operand, NONE)
        else if is_word_mul operand then
          let val (a, b) = dest_word_mul operand in
            if is_word_literal a then SOME (a, SOME b) else NONE
          end
        else NONE
      val l = coefficient left
      val r = coefficient right
    in
      case (l, r) of
        (NONE, NONE) => NONE
      | (SOME (_, NONE), NONE) => NONE
      | _ =>
          let
            val one = mk_n2w (numSyntax.term_of_int 1, dim_of tm)
            fun factored (operand, NONE) =
                  Thm.SYM (product_units (mk_word_mul (one, operand)))
              | factored (_, SOME (literal, NONE)) =
                  Thm.SYM (product_units (mk_word_mul (literal, one)))
              | factored (operand, SOME (_, SOME _)) = Thm.REFL operand
            val congruence = multiply
              (factored (left, l), factored (right, r))
            val regrouped = Conv.CONV_RULE (Conv.RAND_CONV factor_product)
              congruence
            val clean = Conv.THENC
              (Conv.LAND_CONV wordsLib.WORD_EVAL_CONV,
               Conv.THENC (Conv.RAND_CONV (Conv.TRY_CONV product_units),
                           Conv.TRY_CONV product_units))
          in SOME (Conv.CONV_RULE (Conv.RAND_CONV clean) regrouped) end
    end
    handle Feedback.HOL_ERR _ => NONE
         | Conv.UNCHANGED => NONE

  datatype factors =
      Unit of Term.term
    | Factor of {atom : Term.term, power : Term.term,
                 tail : factors, term : Term.term}

  fun product_term (Unit one) = one
    | product_term (Factor {term, ...}) = term

  fun factor atom power tail = Factor
    {atom = atom, power = power, tail = tail,
     term = mk_word_mul (power, product_term tail)}


  val associate = Conv.REWR_CONV (Conv.GSYM wordsTheory.WORD_MULT_ASSOC)
  val commute = Conv.REWR_CONV wordsTheory.WORD_MULT_COMM
  val add_powers = Conv.THENC
    (Conv.REWR_CONV cpcRewriteTheory.word_factor_power_mul,
     Conv.RAND_CONV (Conv.RAND_CONV numLib.REDUCE_CONV))
  val power_one = Conv.REWR_CONV cpcRewriteTheory.word_factor_power_one
  val one_num = numSyntax.term_of_int 1

  (* Merge sorted products with one exponent per factor. In particular,
     multiplying two occurrences of a shared product adds exponents in
     its proof without expanding either occurrence into a factor tree. *)
  fun merge_factors (left, right) =
    let val source = mk_word_mul (product_term left, product_term right) in
      case (left, right) of
        (Unit _, _) => (right, product_units source)
      | (_, Unit _) => (left, product_units source)
      | (Factor l, Factor r) =>
          case Term.compare (#atom l, #atom r) of
            LESS =>
              let
                val (rest, proof) = merge_factors (#tail l, right)
              in
                (factor (#atom l) (#power l) rest,
                 Conv.CONV_RULE (Conv.RAND_CONV (Conv.RAND_CONV (Lib.K proof)))
                   (associate source))
              end
          | GREATER =>
              let val (sorted, proof) = merge_factors (right, left) in
                (sorted, Thm.TRANS (commute source) proof)
              end
          | EQUAL =>
              let
                val power = add_powers (mk_word_mul (#power l, #power r))
                val (rest, proof) = merge_factors (#tail l, #tail r)
              in
                (factor (#atom l) (rhs (Thm.concl power)) rest,
                 Thm.TRANS (factor_product source) (multiply (power, proof)))
              end
    end

  fun canonical_products root =
    let
      val products = SmtReplayCanon.new_pointer_table ()
      fun normalized visit tm = SmtPointerTable.memo products tm (fn () =>
        if is_word_mul tm then
          let
            val (a, b) = dest_word_mul tm
            val (left, lp) = normalized visit a
            val (right, rp) = normalized visit b
            val (sorted, proof) = merge_factors (left, right)
          in (sorted, Thm.TRANS (multiply (lp, rp)) proof) end
        else
          let
            val reduced = visit tm
            val atom = case reduced of
                SOME theorem => rhs (Thm.concl theorem)
              | NONE => tm
            val one = mk_n2w (one_num, dim_of atom)
            fun original theorem =
              case reduced of
                SOME earlier => Thm.TRANS earlier theorem
              | NONE => theorem
          in
            if Term.aconv atom one then (Unit one, original (Thm.REFL atom))
            else
              let
                val power =
                  mk_n2w (numSyntax.mk_exp (mk_w2n atom, one_num), dim_of atom)
                val entry = factor atom power (Unit one)
                val proof =
                  Thm.TRANS (product_units (product_term entry))
                    (power_one power)
              in (entry, original (Thm.SYM proof)) end
          end)
      fun whole visit tm =
        if is_word_mul tm then SOME (SOME (#2 (normalized visit tm)))
        else if Term.is_abs tm then SOME NONE else NONE
    in
      SmtReplayCanon.shared_rewriter (Lib.K Lib.I)
        {whole = whole, node = fn _ => NONE} root
    end

  val finish_rules = SmtSharedSimp.rules (boolSimps.bool_ss ++
    wordsLib.SIZES_ss ++ numSimps.REDUCE_ss ++
    simpLib.rewrites [wordsTheory.WORD_ADD_0, wordsTheory.WORD_SUB_RZERO,
                      wordsTheory.WORD_2COMP_LSL, wordsTheory.SHIFT_ZERO,
                      wordsTheory.EXTRACT_ALL_BITS, wordsTheory.w2w_id])

  fun relevant tm =
    Term.is_comb tm andalso
    let val operator = Term.rator tm in
      if Term.is_comb operator then
        List.exists (Term.same_const (Term.rator operator)) binary_heads
      else List.exists (Term.same_const operator) unary_heads
    end

  fun prove target =
    let
      val (variables, body) =
        if is_forall target then strip_forall target else ([], target)
      val (hypotheses, conclusion) =
        if is_imp body then strip_imp body else ([], body)
      val assumptions = Susp.delay (fn () =>
        List.mapPartial (fn th =>
          let val equation = reduce_guard (Thm.concl th) in
            if Term.aconv (rhs (Thm.concl equation)) T then NONE
            else SOME (Thm.EQ_MP equation th)
          end) (List.concat (List.map
            (Drule.CONJUNCTS o Thm.ASSUME) hypotheses)))
      fun no_proof () = raise ERR "prove" "word rewrite did not prove the goal"
      fun finish theorem =
        List.foldr (Lib.uncurry Thm.GEN)
          (List.foldr (Lib.uncurry Thm.DISCH) theorem hypotheses) variables
      fun by_rewriting () =
        let
          val matched = SmtReplayCanon.new_pointer_table ()
          val _ = SmtPointerTable.insert matched conclusion NONE
          fun equation tm =
            if is_eq tm then
              SmtPointerTable.memo matched tm (fn () => exact assumptions tm)
            else NONE
          fun rewrite tm =
            case equation tm of
              SOME theorem => SOME (Drule.EQT_INTRO theorem)
            | NONE =>
                case normalize_power assumptions tm of
                  SOME theorem => SOME theorem
                | NONE => first_match rewrites assumptions tm
          fun compose (NONE, equation) = equation
            | compose (equation, NONE) = equation
            | compose (SOME first, SOME next) = SOME (Thm.TRANS first next)
          fun current NONE = conclusion
            | current (SOME th) = rhs (Thm.concl th)
          fun apply conversion theorem =
            compose (theorem, conversion (current theorem))
          val saw_product = ref false
          fun coefficients_at tm =
            if is_word_mul tm then
              (saw_product := true; gather_product tm)
            else NONE
          val coefficients = SmtReplayCanon.rewrite_shared
            {whole = fn tm => if Term.is_abs tm then SOME NONE else NONE,
             node = coefficients_at} conclusion
          val law_rewrite = SmtReplayCanon.new_shared_rewriter (Lib.K Lib.I)
            {whole = fn tm =>
               if Term.is_abs tm then SOME NONE
               else Option.map (SOME o Drule.EQT_INTRO) (equation tm),
             node = rewrite}
          val rewritten = apply law_rewrite coefficients
          fun finish NONE = NONE
            | finish proof =
                apply (SmtSharedSimp.normal_form finish_rules hypotheses)
                  proof
          fun conclude NONE = NONE
            | conclude (SOME theorem) =
                let val remaining = rhs (Thm.concl theorem) in
                  if Term.aconv remaining T then SOME (Drule.EQT_ELIM theorem)
                  else if is_eq remaining then
                    Lib.total (Thm.EQ_MP (Thm.SYM theorem))
                      (Thm.REFL (lhs remaining))
                  else NONE
                end
          val result = finish rewritten
        in
          case conclude result of
            SOME theorem => theorem
          | NONE =>
              if not (!saw_product) then no_proof ()
              else
                case canonical_products (current result) of
                  NONE => no_proof ()
                | SOME canonical =>
                    let
                      val canon = compose (result, SOME canonical)
                      val reduced = finish (apply law_rewrite canon)
                    in
                      case conclude reduced of
                        SOME theorem => theorem
                      | NONE => no_proof ()
                    end
        end
    in
      case exact assumptions conclusion of
        SOME theorem => finish theorem
      | NONE => if SmtResource.exists_dag relevant conclusion
                then finish (by_rewriting ()) else no_proof ()
    end
end
