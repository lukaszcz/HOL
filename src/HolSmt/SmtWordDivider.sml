(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtWordDivider :> SmtWordDivider =
struct
  open HolKernel boolSyntax wordsSyntax

  val ERR = Feedback.mk_HOL_ERR "SmtWordDivider"
  fun holsmt name = Term.prim_mk_const {Thy="HolSmt", Name=name}
  val udiv = holsmt "smt_bvudiv"
  val sdiv = holsmt "smt_bvsdiv"
  val smod = holsmt "smt_bvsmod"

  fun binary operator (a, b) =
    list_mk_comb
      (Term.inst [Type.alpha |-> dim_of a] operator, [a, b])

  fun numeral n = numSyntax.term_of_int n
  val left = lhs o concl
  val right = rhs o concl

  val let_conv = Conv.THENC (Conv.REWR_CONV boolTheory.LET_THM, BETA_CONV)
  val open_let = Conv.CONV_RULE (Conv.RAND_CONV let_conv)

  fun attach variable proof =
    let val equation = mk_eq (variable, right proof)
    in (equation, TRANS proof (SYM (ASSUME equation))) end

  (* Rewrite only the right side, keeping the arithmetic interpretation
     of the left side intact. The proof here is over schematic operands. *)
  fun on_right changes proof =
    let val target = right proof
        val equations = List.map (fn th => left th |-> th) changes
    in TRANS proof (Drule.SUBST_CONV equations target target) end

  type divider =
    {definitions : (term * thm) list, quotient : term, remainder : term}
  type compiled =
    {divider : divider, quotient_proof : thm, remainder_proof : thm}

  fun word_operand term =
    is_var term orelse is_word_literal term orelse
    (bitstringSyntax.is_v2w term andalso
     listSyntax.is_list (#1 (bitstringSyntax.dest_v2w term)))

  fun operand term =
    if word_operand term then (term, [], REFL term)
    else
      let val variable = genvar (type_of term)
          val (eq, proof) = attach variable (REFL term)
      in (variable, [(eq, REFL term)], proof) end

  fun compile (dividend, divisor) : compiled =
    let
      val ty = type_of dividend
      val dimension = dim_of dividend
      val width = SmtWordGraph.word_width
        (SmtWordGraph.new_type_admission ()) ty
      val size = Arbnum.toInt width
      val dim = fcpLib.DIMINDEX width
      val a = genvar ty
      val b = genvar ty
      fun localize thm = INST_TYPE [Type.alpha |-> dimension] thm

      val highest = Drule.SPECL [a, numeral size]
        (localize wordsTheory.LSR_LIMIT)
      val bound = Drule.EQT_ELIM
        (Conv.THENC (Conv.LAND_CONV (Conv.REWR_CONV dim),
          numLib.REDUCE_CONV) (#1 (dest_imp (concl highest))))
      val top = MP highest bound
      fun base operator law =
        let val head = rator (rator (binary operator (a,b)))
            val theorem = TRANS (AP_THM (AP_TERM head top) b)
              (SPEC b (localize law))
            val theorem =
              if same_const operator udiv then
                Conv.CONV_RULE (Conv.RAND_CONV
                  (Conv.RATOR_CONV (Conv.RAND_CONV wordsLib.WORD_EVAL_CONV)))
                  theorem
              else theorem
            val (eq, proof) = attach (genvar ty) theorem
        in ((eq, theorem), proof) end

      val (rbase, remainder) = base word_mod_tm HolSmtTheory.WORD_MOD_ZERO
      val (qbase, quotient) = base udiv HolSmtTheory.SMT_BVUDIV_ZERO
      val law = localize HolSmtTheory.WORD_DIVMOD_LEVEL

      fun levels k remainder quotient definitions =
        if k < 0 then (List.rev definitions, remainder, quotient)
        else
          let
            val index = numeral k
            val instance = Drule.SPECL [index, a, b] law
            val guard = #1 (dest_imp (concl instance))
            val level = MP instance (Drule.EQT_ELIM
              (Conv.THENC (Conv.RAND_CONV (Conv.REWR_CONV dim),
                numLib.REDUCE_CONV) guard))
            val successor = numLib.REDUCE_CONV
              (numSyntax.mk_plus (index, numeral 1))
            val level = Rewrite.PURE_REWRITE_RULE
              (if k = 0 then [successor, wordsTheory.SHIFT_ZERO]
               else [successor]) level
            val (r, q) = Drule.CONJ_PAIR level
            val partial = rand (right r)
            val (seq, sproof) = attach (genvar ty)
              (on_right [remainder] (REFL partial))
            val r = open_let r
            val q = open_let q
            val (req, rproof) = attach (genvar ty) (on_right [sproof] r)
            val (qeq, qproof) = attach (genvar ty)
              (on_right [sproof, quotient] q)
          in
            levels (k - 1) rproof qproof
              ((qeq, q) :: (req, r) :: (seq, REFL partial) :: definitions)
          end
      val (equations, remainder, quotient) =
        levels (size - 1) remainder quotient [qbase, rbase]

      val (above, adefs, aproof) = operand dividend
      val (below, bdefs, bproof) = operand divisor
      val circuit = [a |-> above, b |-> below]
      val arithmetic = [a |-> dividend, b |-> divisor]
      fun instantiate (eq, theorem) =
        (Term.subst circuit eq, Thm.INST arithmetic theorem)
      fun finish theorem =
        let val head = rator (rator (left theorem))
            val input = MK_COMB (MK_COMB (REFL head, aproof), bproof)
        in TRANS input (Thm.INST circuit theorem) end
    in
      {divider = {definitions = adefs @ bdefs @ List.map instantiate equations,
                  quotient = right quotient, remainder = right remainder},
       quotient_proof = finish quotient, remainder_proof = finish remainder}
    end

  val divider = #divider o compile
  type cache = {lookup : term * term -> compiled,
                equations : term HOLset.set ref,
                decide : (term -> SmtWordGraph.outcome) -> bool ->
                         term -> thm}

  datatype miss = Timed_out | Declined of exn

  fun new_cache () =
    let
      val compare = SmtSkeletonProve.new_semantic_order ()
      val cache = ref
        (Redblackmap.mkDict (Lib.pair_compare (compare, compare)))
      val equations = ref Term.empty_tmset
      val known = ref (Redblackmap.mkDict compare)
      val misses = ref (Redblackmap.mkDict (Lib.pair_compare
        (Lib.pair_compare (Lib.pair_compare (Lib.bool_compare,
                                            Lib.bool_compare), IntInf.compare),
         compare)))
      fun lookup operands =
        case Redblackmap.peek (!cache, operands) of
          SOME compiled => compiled
        | NONE =>
            let
              val compiled = compile operands
              val definitions = List.map #1 (#definitions (#divider compiled))
              val _ = equations := HOLset.addList (!equations, definitions)
            in cache := Redblackmap.insert (!cache, operands, compiled);
               compiled
            end
      (* The implication contains every equation used by the proof. A
         checked result applies at any allowance. Record an inconclusive
         attempt only in the mode and replay round that ran it. *)
      fun decide prove retained target =
        let
          val scoped = SmtResource.current_budget () = SmtResource.Budgeted
          val key = (((retained, scoped), SmtResource.step_factor ()), target)
          fun finish (SmtWordGraph.Proved theorem) =
                SmtSkeletonProve.exact_conclusion target theorem
            | finish SmtWordGraph.Refuted = Library.sat_counterexample ()
          fun save result =
            (known := Redblackmap.insert (!known, target, result);
             finish result)
          fun record outcome =
            misses := Redblackmap.insert (!misses, key, outcome)
          fun exhausted () =
            (SmtResource.budget_breached ();
             SmtResource.raise_limit "word-divider" "whole-divider SAT budget")
          fun attempt target = Exn.Res (prove target)
            handle error as Feedback.HOL_ERR _ => Exn.Exn error
          fun work target = SmtResource.track_local_limits
            (SmtResource.track_step_breach attempt) target
          fun run () =
            case if scoped then
                   SmtResource.try_resource_step_time "Skeleton"
                     "word-divider" work target
                 else SOME (work target) of
              SOME ((Exn.Res result, _), _) => save result
            | SOME ((Exn.Exn error, step_limit), local_limit) =>
                (if step_limit orelse local_limit then ()
                 else record (Declined error);
                 raise error)
            | NONE => (record Timed_out; exhausted ())
        in
          case Redblackmap.peek (!known, target) of
            SOME result => finish result
          | NONE =>
              case Redblackmap.peek (!misses, key) of
                SOME Timed_out => exhausted ()
              | SOME (Declined error) => raise error
              | NONE => run ()
        end
    in {lookup=lookup, equations=equations, decide=decide} end

  fun hypotheses ({equations, ...} : cache) theorem =
    if HOLset.isEmpty (!equations) then []
    else HOLset.listItems (HOLset.intersection (!equations, hypset theorem))

  fun binary_parts term =
    if is_comb term andalso is_comb (rator term) then
      SOME (rator (rator term), rand (rator term), rand term)
    else NONE

  val signed_laws =
    [sdiv, word_rem_tm, smod, word_quot_tm, integer_wordSyntax.word_smod_tm,
     integer_wordSyntax.word_sdiv_tm]
  val division_heads = [word_div_tm, udiv, word_mod_tm] @ signed_laws
  fun contains_division goal =
    SmtResource.exists_dag (fn term =>
      case binary_parts term of
        SOME (head, _, _) =>
          List.exists (same_const head) division_heads
      | NONE => false) goal

  val default_laws = List.map
    (fn (operator, law) => (operator, Library.specialised_law law))
    [(word_div_tm, HolSmtTheory.word_div_smt_bvudiv),
     (word_quot_tm, HolSmtTheory.word_quot_smt_bvsdiv),
     (integer_wordSyntax.word_smod_tm, HolSmtTheory.word_smod_smt_bvsmod),
     (integer_wordSyntax.word_sdiv_tm, HolSmtTheory.word_sdiv_smt_bvsdiv)]

  val normalized_signed_laws =
    List.map (fn (operator, law) =>
      let val (variables, body) = Library.specialised_law law
      in (operator, (variables, open_let body)) end)
    [(sdiv, HolSmtTheory.SMT_BVSDIV_UNSIGNED),
     (word_rem_tm, HolSmtTheory.WORD_REM_UNSIGNED),
     (smod, HolSmtTheory.SMT_BVSMOD_UNSIGNED)]

  val nonzero_division = Library.specialised_law
    cpcRewriteTheory.word_div_nonzero

  val one_division = Conv.REWR_CONV cpcRewriteTheory.bv_udiv_one
  val zero_division = Conv.REWR_CONV cpcRewriteTheory.bv_udiv_zero
  val one_remainder = Conv.REWR_CONV cpcRewriteTheory.bv_urem_one
  val unsigned_self = Library.specialised_law HolSmtTheory.SMT_BVUDIV_SELF
  val signed_self = Library.specialised_law HolSmtTheory.SMT_BVSDIV_SELF

  fun unsigned_factor term a b =
    case Lib.total dest_mod_word_literal b of
      NONE => raise Conv.UNCHANGED
    | SOME (n, _) =>
        if n = Arbnum.zero orelse Arbnum.mod2 n = Arbnum.one then
          raise Conv.UNCHANGED
        else
          let
            fun factor k n = if Arbnum.mod2 n = Arbnum.one then (k, n)
              else factor (k + 1) (Arbnum.div2 n)
            val (k, odd) = factor 0 n
            val operand = genvar (type_of a)
            val theorem = INST_TYPE [Type.alpha |-> dim_of a]
              (if same_const (rator (rator term)) word_mod_tm then
                 HolSmtTheory.WORD_MOD_ODD_FACTOR
               else HolSmtTheory.SMT_BVUDIV_ODD_FACTOR)
            val theorem = Drule.SPECL
              [operand, numeral k, numSyntax.mk_numeral odd] theorem
            val theorem = MP theorem (Drule.EQT_ELIM
              (computeLib.EVAL_CONV (#1 (dest_imp (concl theorem)))))
            val theorem = Conv.CONV_RULE
              (Conv.LAND_CONV (Conv.RAND_CONV computeLib.EVAL_CONV)) theorem
          in Thm.INST [operand |-> a] theorem end

  (* Z3 also writes a right shift as a zero prefix and a slice. Use the
     same operand for both spellings before looking up its divider. *)
  fun shift_from_slice term =
    let
      val (prefix, slice) = dest_word_concat term
      val _ = #1 (dest_mod_word_literal prefix) = Arbnum.zero orelse
        raise Conv.UNCHANGED
      val (high, low, source, _) = dest_word_extract slice
      val _ = numSyntax.is_numeral high andalso numSyntax.is_numeral low
              andalso type_of source = type_of term orelse
        raise Conv.UNCHANGED
      val operand = genvar (type_of source)
      val concat = mk_comb (rator term,
        mk_word_extract (high, low, operand, dim_of slice))
      val shift = mk_word_lsr (operand, low)
      val law = SmtWordRewrite.prove (mk_eq (concat, shift))
    in INST [operand |-> source] law end
    handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED

  type elimination = {goal : term, dividers : divider list, bridge : thm}

  fun eliminate_cached ({lookup, ...} : cache) rules target : elimination =
    let
      val used = ref Term.empty_tmset
      val dividers = ref []
      fun register {divider as {quotient, ...}, quotient_proof,
                    remainder_proof} use_quotient =
        let
          val _ = if HOLset.member (!used, quotient) then () else
            (used := HOLset.add (!used, quotient);
             dividers := divider :: !dividers)
        in if use_quotient then quotient_proof else remainder_proof end

      val apply_law = Conv.FIRST_CONV (List.map Conv.REWR_CONV rules)
      fun signed_instance law a b =
        if is_word_literal b then
          let
            (* Settle the absolute value of a literal divisor on the
               schematic body before lowering its unsigned division. *)
            val operand = genvar (type_of a)
            val theorem = Library.law_specl law [operand, b]
            val sign = wordsLib.WORD_EVAL_CONV (mk_word_msb b)
            fun literal_negation tm =
              if is_word_2comp tm andalso is_word_literal (dest_word_2comp tm)
              then wordsLib.WORD_EVAL_CONV tm else raise Conv.UNCHANGED
            val simplify = Conv.THENC
              (Rewrite.PURE_REWRITE_CONV [sign, boolTheory.COND_CLAUSES],
               Conv.TRY_CONV (Conv.DEPTH_CONV literal_negation))
          in INST [operand |-> a]
            (Conv.CONV_RULE (Conv.RAND_CONV simplify) theorem) end
        else Library.law_specl law [a, b]
      fun default head a b =
        case List.find (same_const head o #1) normalized_signed_laws of
          SOME (_, law) => signed_instance law a b
        | NONE =>
            case List.find (same_const head o #1) default_laws of
              SOME (_, law) => Library.law_specl law [a, b]
            | NONE => raise Conv.UNCHANGED

      fun literal_value b =
        Option.map #1 (Lib.total dest_mod_word_literal b)

      (* The DAG conversion revisits a changed divisor before lowering
         the operation. Only the literal receives numeric evaluation. *)
      fun wrapped_divisor b =
        case literal_value b of
          SOME n => n <> dest_word_literal b
        | NONE => false

      fun lower tm =
        if is_word_concat tm then shift_from_slice tm
        else case binary_parts tm of
          SOME (head, a, b) =>
            if List.exists (same_const head) division_heads andalso
               wrapped_divisor b then
              Conv.RAND_CONV SmtReplayCanon.word_literal_conv tm
            else if (same_const head udiv orelse same_const head sdiv) andalso
                    SmtReplayCanon.equality_operands_alpha_equal
                      (mk_eq (a, b)) then
              Library.law_specl
                (if same_const head udiv then unsigned_self else signed_self)
                [a]
            else if same_const head udiv orelse
                    same_const head word_mod_tm then
              let val quotient = same_const head udiv in
                case literal_value b of
                  SOME n =>
                    if n = Arbnum.one then
                      (if quotient then one_division else one_remainder) tm
                    else if quotient andalso n = Arbnum.zero then
                      zero_division tm
                    else (unsigned_factor tm a b handle Conv.UNCHANGED =>
                      register (lookup (a, b)) quotient)
                | NONE => register (lookup (a, b)) quotient
              end
            else if same_const head word_div_tm then
              (case literal_value b of
                 SOME n =>
                   if n = Arbnum.zero then default head a b
                   else let val law = Library.law_specl nonzero_division [a, b]
                        in MP law (Drule.EQT_ELIM
                          (computeLib.EVAL_CONV (#1 (dest_imp (concl law)))))
                        end
               | NONE => default head a b)
            else if List.exists (same_const head) signed_laws then
              if (same_const head integer_wordSyntax.word_smod_tm orelse
                  same_const head integer_wordSyntax.word_sdiv_tm) andalso
                 literal_value b = SOME Arbnum.zero
              then raise Conv.UNCHANGED
              else Conv.ORELSEC (apply_law, fn _ => default head a b) tm
            else raise Conv.UNCHANGED
          | NONE => raise Conv.UNCHANGED

      val _ = if contains_division target then ()
              else raise ERR "eliminate" "no word division"
      val bridge = SmtReplayCanon.dag_rewrite_conv lower target
      val _ = if Portable.pointer_eq (target, right bridge) then
          raise ERR "eliminate" "no division reduced"
        else ()
    in {goal=right bridge, dividers=List.rev (!dividers), bridge=bridge} end

  fun eliminate rules target = eliminate_cached (new_cache ()) rules target

  fun prove word_prove ({goal, dividers, bridge} : elimination) =
    let
      val active = hypset bridge
      val equations = List.filter (fn eq => HOLset.member (active, eq))
        (List.concat (List.map (List.map #1 o #definitions)
          (Listsort.sort (fn (a : divider, b : divider) =>
            Term.compare (#quotient a, #quotient b)) dividers)))
      val proof =
        if null equations then word_prove goal
        else
          let val premise = list_mk_conj equations
              val proof = word_prove (mk_imp (premise, goal))
          in MP proof (Drule.LIST_CONJ (List.map ASSUME equations)) end
    in EQ_MP (SYM bridge) proof end

  fun prove_cached ({decide, ...} : cache) word_prove retained =
    prove (decide word_prove retained)

  fun discharge_native definitions theorem =
    let
      fun prepare ((eq, witness), (substitution, facts)) =
        let val witness = Thm.INST substitution witness
        in ((lhs eq |-> left witness) :: substitution, witness :: facts) end
      val (substitution, facts) = List.foldl prepare ([], []) definitions
    in
      List.foldl (fn (proof, th) => Drule.PROVE_HYP proof th)
        (Thm.INST substitution theorem) facts
    end

  fun discharge [] theorem = theorem
    | discharge dividers theorem =
        if HOLset.isEmpty (hypset theorem) then theorem
        else
          let
            val definitions =
              List.concat (List.map #definitions (dividers : divider list))
            val owners = List.foldl
              (fn ((eq,_), index) => Redblackmap.insert (index, lhs eq, []))
              (Redblackmap.mkDict Term.var_compare) definitions
            (* Index only the variable heads. Compare complete equations
               when deciding whether that variable's definition was used. *)
            fun remember (premise, index) =
              if is_eq premise andalso Term.is_var (lhs premise) then
                let val head = lhs premise in
                  case Redblackmap.peek (index, head) of
                    NONE => index
                  | SOME possible =>
                      Redblackmap.insert (index, head, premise :: possible)
                end
              else index
            val candidates = List.foldl remember owners (hyp theorem)
            val order = SmtSkeletonProve.new_semantic_order ()
            fun active (eq,_) =
              List.exists (fn premise => order (eq,premise) = EQUAL)
                (Redblackmap.find (candidates, lhs eq))
            val used = List.filter active definitions
          in
            if null used then theorem
            else
              SmtResource.with_word_tree_limit
                (fn limit => fn proof =>
                  List.all (SmtResource.word_tree_within limit)
                    (concl proof :: hyp proof))
                "word-divider-discharge"
                "unfolded term exceeds instantiation limit"
                (discharge_native used) theorem
          end
end
