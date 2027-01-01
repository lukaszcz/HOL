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
    {divider : divider, quotient_proof : thm, remainder_proof : thm,
     outputs : (term * int option) list}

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

      fun levels k remainder quotient definitions outputs =
        if k < 0 then (List.rev definitions,remainder,quotient,outputs)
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
              ((lhs qeq,SOME 0) :: (lhs req,NONE) :: outputs)
          end
      val (equations,remainder,quotient,outputs) =
        levels (size - 1) remainder quotient [qbase,rbase] []

      val (above, adefs, aproof) = operand dividend
      val (below,bdefs,bproof) =
        if null adefs orelse not (SmtReplayCanon.equality_operands_alpha_equal
             (mk_eq (dividend,divisor))) then operand divisor
        else (above,[],SmtSkeletonProve.exact_equality divisor above aproof)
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
       quotient_proof = finish quotient,remainder_proof = finish remainder,
       outputs=outputs}
    end

  val divider = #divider o compile
  type circuit_goal = {definitions : term list, goal : term}
  type cache = {lookup : term * term -> compiled,
                equations : term HOLset.set ref,
                equations_rev : term list ref,
                decide : (term -> SmtWordGraph.outcome) -> bool -> bool ->
                         term -> thm,
                match : (SmtCircuitMatch.context -> circuit_goal -> thm) ->
                        circuit_goal -> thm,
                score : circuit_goal -> int}

  datatype miss = Timed_out | Declined of exn

  fun new_cache () =
    let
      val compare = SmtSkeletonProve.new_semantic_order ()
      val cache = ref
        (Redblackmap.mkDict (Lib.pair_compare (compare, compare)))
      val equations = ref Term.empty_tmset
      val equations_rev = ref []
      val level_outputs = ref (Redblackmap.mkDict Term.compare)
      val known = ref (Redblackmap.mkDict compare)
      val mode_order = Lib.pair_compare
        (Lib.pair_compare (Lib.bool_compare,Lib.bool_compare),Lib.bool_compare)
      val allowance_order = Lib.pair_compare (mode_order,IntInf.compare)
      val misses = ref (Redblackmap.mkDict
        (Lib.pair_compare (allowance_order,compare)))
      fun lookup operands =
        case Redblackmap.peek (!cache, operands) of
          SOME compiled => compiled
        | NONE =>
            let
              val compiled = compile operands
              val definitions = List.map #1 (#definitions (#divider compiled))
              val _ = equations := HOLset.addList (!equations, definitions)
              val _ =
                equations_rev := List.revAppend (definitions,!equations_rev)
              val _ = level_outputs := List.foldl (fn ((owner,index),table) =>
                Redblackmap.insert (table,owner,index)) (!level_outputs)
                (#outputs compiled)
            in cache := Redblackmap.insert (!cache, operands, compiled);
               compiled
            end
      (* The implication contains every equation used by the proof. A
         checked result applies at any allowance. Record an inconclusive
         attempt only in the mode and replay round that ran it. *)
      fun decide prove retained has_levels target =
        let
          val scoped = SmtResource.current_budget () = SmtResource.Budgeted
          val key = ((((retained,scoped),has_levels),
            SmtResource.step_factor ()),target)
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
            case if not scoped then SOME (work target)
                 else if has_levels orelse SmtResource.dag_nodes_up_to
                   SmtResource.max_skeleton_replay_dag_nodes target >
                   SmtResource.max_skeleton_replay_dag_nodes then
                   SmtResource.try_cpu_slice SmtResource.speculative_word_time
                     work target
                 else SmtResource.try_resource_step_time "Skeleton"
                     "word-divider" work target of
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
      fun circuit_order ((left,left_eqs),(right,right_eqs)) =
        Lib.pair_compare (compare,List.collate compare)
          ((left,left_eqs),(right,right_eqs))
      val matcher = Susp.delay SmtCircuitMatch.new_context
      val matches =
        Susp.delay (fn () => ref (Redblackmap.mkDict circuit_order))
      val scores = Susp.delay (fn () => ref (Redblackmap.mkDict circuit_order))
      fun circuit_key ({definitions,goal} : circuit_goal) = (goal,definitions)
      fun remember entries calculate input =
        let val entries = Susp.force entries
            val key = circuit_key input
        in case Redblackmap.peek (!entries,key) of
             SOME answer => answer
           | NONE =>
               let val answer = calculate input
               in entries := Redblackmap.insert (!entries,key,answer);
                  answer end
        end
      fun match prove input =
        remember matches (prove (Susp.force matcher)) input
      fun select (owner,index) =
        case Redblackmap.peek (!level_outputs,owner) of
          SOME NONE => true
        | SOME (SOME output) => index = output
        | NONE => false
      fun score input =
        remember scores
          (SmtCircuitMatch.unmatched_selected_in (Susp.force matcher) select)
          input
    in {lookup=lookup,equations=equations,equations_rev=equations_rev,
        decide=decide,
        match=match,score=score} end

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
  val remainder_self = Library.specialised_law cpcRewriteTheory.bv_urem_self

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

  fun compose_signed_divisors target =
    let
      val admission = Susp.delay SmtWordGraph.new_type_admission
      fun split term =
        case binary_parts term of
          SOME (head, operand, divisor) =>
            if same_const head sdiv andalso is_word_literal divisor then
              SOME (operand, dest_word_literal divisor)
            else NONE
        | NONE => NONE
      fun instance (source,m,n) =
        let
          val _ = SmtWordGraph.word_width (Susp.force admission)
            (type_of source)
          val operand = genvar (type_of source)
          val law = INST_TYPE [Type.alpha |-> dim_of source]
            HolSmtTheory.SMT_BVSDIV_COMPOSE_POS
          val theorem = Drule.SPECL
            [operand,numSyntax.mk_numeral m,numSyntax.mk_numeral n] law
          val guard = computeLib.EVAL_CONV (#1 (dest_imp (concl theorem)))
        in
          if not (Teq (right guard)) then NONE
          else
            let
              val result = MP theorem (Drule.EQT_ELIM guard)
              val literal = Conv.RAND_CONV computeLib.EVAL_CONV
              val result = Conv.CONV_RULE (Conv.RAND_CONV literal) result
            in SOME (INST [operand |-> source] result) end
        end
        handle Conv.UNCHANGED => NONE | Feedback.HOL_ERR _ => NONE
      fun compose outer =
        case split outer of
          SOME (inner,n) =>
            (case split inner of
               SOME (source,m) => instance (source,m,n)
             | NONE => NONE)
        | NONE => NONE
    in SmtReplayCanon.rewrite_shared {whole=Lib.K NONE,node=compose} target end
    handle Feedback.HOL_ERR _ => NONE

  type elimination = {goal : term, dividers : divider list, bridge : thm}

  fun eliminate_using reduce_self ({lookup, ...} : cache) rules target
      : elimination =
    let
      val used = ref Term.empty_tmset
      val dividers = ref []
      fun register ({divider as {quotient, ...}, quotient_proof,
                     remainder_proof, ...} : compiled) use_quotient =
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
            else if reduce_self andalso
                    (same_const head udiv orelse same_const head sdiv orelse
                     same_const head word_mod_tm) andalso
                    SmtReplayCanon.equality_operands_alpha_equal
                      (mk_eq (a, b)) then
              Library.law_specl
                (if same_const head udiv then unsigned_self
                 else if same_const head sdiv then signed_self
                 else remainder_self)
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

  val eliminate_cached = eliminate_using true
  val eliminate_for_matching = eliminate_using false

  fun eliminate rules target = eliminate_cached (new_cache ()) rules target

  fun ordered_equations ({goal,dividers,bridge} : elimination) =
    let val active = hypset bridge in
      List.filter (fn eq => HOLset.member (active,eq))
        (List.concat (List.map (List.map #1 o #definitions) dividers))
    end

  fun matching_goal (elimination as {goal,...} : elimination) =
    {goal=goal,definitions=ordered_equations elimination}

  fun unmatched (cache : cache) target =
    #score cache (matching_goal (eliminate_for_matching cache [] target))

  fun prove_matched ({match,...} : cache) words
      (elimination as {bridge,...} : elimination) =
    EQ_MP (SYM bridge)
      (match (fn memory => SmtCircuitMatch.prove_with_context memory words)
        (matching_goal elimination))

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

  fun prove_cached ({decide,...} : cache) word_prove retained
      (elimination as {dividers,...} : elimination) =
    prove (decide word_prove retained (not (null dividers))) elimination

  fun reflexive_goal goal =
    let
      val changed = ref false
      fun reflexive term =
        let val equation = SmtReplayCanon.reflexive_equality_conv term
        in changed := true; equation end
      val conversion = SmtReplayCanon.dag_orientation_conv reflexive goal
    in if !changed then SOME conversion else NONE end

  (* Composition can leave a closed Boolean claim about the native bits.
     In that case the checked proof needs no restoring definitions. *)
  fun close_composed equation budget =
    let
      fun close () =
        let
          val simplified = case reflexive_goal (right equation) of
              SOME conversion => conversion
            | NONE => raise ERR "close_composed" "no reflexive equality"
          val goal = right simplified
          val _ = if contains_division goal then
              raise ERR "close_composed" "division remains" else ()
          val bridge = TRANS equation simplified
          val theorem = SmtSkeletonProve.propositional_prove goal
        in ({goal=goal,dividers=[],bridge=bridge} : elimination,
            EQ_MP (SYM bridge) theorem) end
    in
      SmtResource.limited_wall_rung SmtResource.max_skeleton_replay_step_time
        (Profile.profile_with_exn_name "word-divider/reflexive-closure" close)
        () budget
    end

  fun division_rungs cache words retained target =
    let
      val ordinary = Susp.delay (fn () => eliminate_cached cache [] target)
      fun word_prove residue =
        if retained then SmtWordGraph.Proved
          (SmtWordGraph.prove_with_retained_in words residue)
        else SmtWordGraph.prove_outcome_in words residue
      fun prove_whole () = Profile.profile_with_exn_name "word-divider/whole"
        (fn () =>
           let
             val elimination as {goal,bridge,...} = Susp.force ordinary
             fun check_reflexive () =
               Option.map (fn conversion =>
                 let val proof = SmtSkeletonProve.propositional_prove
                   (right conversion) in
                   EQ_MP (SYM bridge) (EQ_MP (SYM conversion) proof)
                 end) (reflexive_goal goal)
               handle Feedback.HOL_ERR _ => NONE
             val quick = if null (#dividers elimination) then NONE else
               SmtResource.try_cpu_slice SmtResource.speculative_word_time
                 check_reflexive ()
             val proof =
               case quick of
                 SOME (SOME proof) => proof
               | _ => prove_cached cache word_prove retained elimination
           in (elimination,proof) end) ()
      fun whole budget =
        case (budget, SmtResource.current_scope ()) of
          (SmtResource.Unbudgeted,SOME (SmtResource.Budgeted,_)) =>
            (SmtResource.budget_breached ();
             SmtResource.raise_limit "word-divider" "whole-divider SAT budget")
        | _ => SmtResource.budget_rung prove_whole budget
      fun matched _ = Profile.profile_with_exn_name "word-divider/matched"
        (fn () =>
           let
             val elimination = eliminate_for_matching cache [] target
             val _ = if null (ordered_equations elimination) then
               raise ERR "prove_matched" "no restoring levels" else ()
           in SOME (elimination,prove_matched cache words elimination) end) ()
    in (whole,matched) end

  fun prove_division cache words retained target =
    let
      val (whole,matched) = division_rungs cache words retained target
      fun transport equation rung budget =
        Option.map (fn (({goal,dividers,bridge} : elimination),theorem) =>
          ({goal=goal,dividers=dividers,bridge=TRANS equation bridge},
           EQ_MP (SYM equation) theorem)) (rung budget)
    in
      case compose_signed_divisors target of
        NONE => SmtResource.budget_ladder whole [matched]
      | SOME equation =>
          let val (combined_whole,combined_match) =
            division_rungs cache words retained (right equation)
          in
            SmtResource.budget_ladder (close_composed equation)
              [transport equation combined_whole,
               transport equation combined_match,whole,matched]
          end
    end

  fun discharge_using _ [] _ theorem = theorem
    | discharge_using equation_of entries close theorem =
    let
      val owners = List.foldl
        (fn (entry, index) =>
          Redblackmap.insert (index, lhs (equation_of entry), (entry,[])))
        (Redblackmap.mkDict Term.var_compare) entries
      fun remember (premise, index) =
        if is_eq premise andalso Term.is_var (lhs premise) then
          let val head = lhs premise in
            case Redblackmap.peek (index, head) of
              NONE => index
            | SOME (entry,possible) =>
                Redblackmap.insert (index, head, (entry,premise :: possible))
          end
        else index
      val candidates = List.foldl remember owners (hyp theorem)
      val order = SmtSkeletonProve.new_semantic_order ()
      fun active entry =
        let val eq = equation_of entry
        in Option.map (fn premise => (premise,entry))
          (List.find (fn premise => order (eq,premise) = EQUAL)
            (#2 (Redblackmap.find (candidates,lhs eq))))
        end
      val used = List.mapPartial active entries
    in
      if null used then theorem
      else SmtResource.with_word_tree_limit
        (fn limit => fn proof => List.all (SmtResource.word_tree_within limit)
          (concl proof :: hyp proof))
        "word-divider-discharge" "unfolded term exceeds discharge limit"
        (close (Option.map #1 o (fn owner => Redblackmap.peek (owners,owner)))
          used) theorem
    end

  (* Existential elimination removes each owner after its dependents. *)
  fun choose_definition (equation,proof) =
    let val (owner,rhs) = dest_eq equation
        val exists = EXISTS (mk_exists (owner,equation),rhs) (REFL rhs)
    in CHOOSE (owner,exists) proof end

  fun choose_definitions used proof =
    List.foldl (fn ((premise,_),th) => choose_definition (premise,th))
      proof used

  (* A witness can refer to an earlier circuit equation that is absent
     from the proof hypotheses. Follow only the needed owner definitions. *)
  fun instantiate_definitions lookup used theorem =
    let
      val operation = "word-divider-discharge"
      val limit = SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      fun admit term =
        (if Option.isSome (SmtReplayImport.bounded_tree_size_with_type_check
             SmtReplayTermBridge.admit_count_type limit term) then ()
         else SmtResource.node_limit operation limit;
         SmtReplayTermBridge.admit_type (Term.type_of term))
      val order = Term.var_compare
      val seen = ref (HOLset.empty order)
      val path = ref (HOLset.empty order)
      val substitution = ref []
      fun visit (equation,witness) =
        let val (owner,rhs) = dest_eq equation in
          if HOLset.member (!seen,owner) then ()
          else if HOLset.member (!path,owner) then
            raise ERR operation "cyclic divider definitions"
          else
            let
              val _ = path := HOLset.add (!path,owner)
              fun dependencies term =
                (admit term;
                 HOLset.foldl (fn (variable,()) =>
                   (SmtReplayTermBridge.admit_type (Term.type_of variable);
                    Option.app visit (lookup variable))) ()
                   (SmtReplayImport.free_variables_dag_ordered admit order term))
              val _ = dependencies rhs
              val _ = List.app dependencies (concl witness :: hyp witness)
              val value = Term.subst (!substitution) (left witness)
              val _ = admit value
            in
              substitution := (owner |-> value) :: !substitution;
              path := HOLset.delete (!path,owner);
              seen := HOLset.add (!seen,owner)
            end
        end
      val _ = List.app (visit o #2) (List.rev used)
      fun close ((premise,(_,witness)),(proof,proved)) =
        let
          val expected = Term.subst (!substitution) premise
          val _ = admit expected
          val fact = Thm.INST (!substitution) witness
          val _ = if Term.aconv expected (concl fact) then ()
                  else raise ERR operation "divider witness mismatch"
        in
          if HOLset.member (proved,expected) then (proof,proved)
          else if HOLset.member (hypset proof,expected) then
            let val result = Drule.PROVE_HYP fact proof in
              if HOLset.member (hypset result,expected) then
                raise ERR operation "divider premise was not discharged"
              else (result,HOLset.add (proved,expected))
            end
          else raise ERR operation "substituted divider premise missing"
        end
      val proof = Thm.INST (!substitution) theorem
    in #1 (List.foldl close (proof,Term.empty_tmset) (List.rev used)) end

  fun discharge dividers theorem =
    let
      val definitions_rev = List.foldl (fn (divider : divider, definitions) =>
        List.revAppend (#definitions divider,definitions)) [] dividers
      fun close lookup used proof =
        choose_definitions used proof
        handle error as Feedback.HOL_ERR details =>
          if top_structure_of details = "Thm" andalso
             top_function_of details = "CHOOSE" then
            SmtResource.with_resource_step_time "BitVector"
              "word-divider-discharge" (instantiate_definitions lookup used)
              proof
          else raise error
    in discharge_using #1 definitions_rev close theorem end

  fun discharge_registered ({equations_rev,...} : cache) theorem =
    discharge_using (fn equation => equation) (!equations_rev)
      (fn _ => choose_definitions) theorem
end
