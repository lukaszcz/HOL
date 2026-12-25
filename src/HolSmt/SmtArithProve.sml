(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtArithProve :> SmtArithProve =
struct

  open boolLib

  val ERR = Feedback.mk_HOL_ERR "SmtArithProve"

  val op ++ = bossLib.++
  val op >> = Tactical.>>

  fun profile name f x =
    Profile.profile_with_exn_name name f x

  (* RW_TAC case-splits every conditional and case expression of its goal:
     exponentially many subgoals on a large Boolean/datatype rewrite whose
     arithmetic sits in a few atoms.  Polynomial normalization splits only
     targets up to this many nodes and normalizes larger ones unsplit. *)
  val arith_split_max_target_nodes = 1000

  val INT_LE_MUL2 = HolSmtTheory.INT_LE_MUL2

  fun int_product_bound_tac (asl, w) =
  let
    fun dest_not_leq_mult tm =
      let
        val (_, product) = intSyntax.dest_leq (boolSyntax.dest_neg tm)
        val (x, y) = intSyntax.dest_mult product
      in
        (x, y)
      end
    fun dest_lower_bound tm = SOME (intSyntax.dest_leq tm)
      handle Feedback.HOL_ERR _ => NONE
    fun lower_bounds_for x =
      List.mapPartial (fn tm =>
        case dest_lower_bound tm of
          SOME (lower, upper) => if upper ~~ x then SOME lower else NONE
        | NONE => NONE) asl
    fun candidate_tacs (x, y) =
      List.concat (map (fn x_lower =>
        map (fn y_lower =>
          Tactic.MP_TAC (Drule.SPECL [x_lower, x, y_lower, y] INT_LE_MUL2) THEN
          bossLib.FULL_SIMP_TAC
            (bossLib.arith_ss ++ intSimps.INT_RWTS_ss ++
             intSimps.INT_ARITH_ss) [] THEN
          intLib.ARITH_TAC) (lower_bounds_for y)) (lower_bounds_for x))
    val tacs = List.concat (List.mapPartial (fn tm =>
      SOME (candidate_tacs (dest_not_leq_mult tm))
      handle Feedback.HOL_ERR _ => NONE) asl)
    fun first [] _ = raise ERR "int_product_bound_tac"
      ("failed: " ^ Library.term_to_string w)
      | first (tac :: tacs) goal =
          tac goal handle Feedback.HOL_ERR _ => first tacs goal
  in
    first tacs (asl, w)
  end

  fun int_product_prove t =
    Tactical.TAC_PROOF (([], t),
      PURE_REWRITE_TAC [integerTheory.INT_GE] THEN
      ((if SmtDatatypeProve.metis_admits t then
          metisLib.METIS_TAC
            [integerTheory.INT_LE_MUL, integerTheory.INT_LE_SQUARE,
             INT_LE_MUL2]
        else Tactical.NO_TAC)
       ORELSE
       REPEAT STRIP_TAC THEN int_product_bound_tac))
  val REAL_ZERO_FACTOR_NONNEG_CLAUSE =
    HolSmtTheory.REAL_ZERO_FACTOR_NONNEG_CLAUSE

  fun real_zero_factor_clause_prove t =
  let
    fun strip_disj tm =
      let val (l, r) = boolSyntax.dest_disj tm
      in l :: strip_disj r end
      handle Feedback.HOL_ERR _ => [tm]

    fun is_real_zero tm = tm ~~ realSyntax.zero_tm

    fun dest_nonneg_product lit =
      let
        val (l, r) = realSyntax.dest_leq lit
      in
        if is_real_zero l then realSyntax.dest_mult r
        else raise ERR "dest_nonneg_product" ""
      end
      handle Feedback.HOL_ERR _ =>
      let
        val (l, r) = realSyntax.dest_geq lit
      in
        if is_real_zero r then realSyntax.dest_mult l
        else raise ERR "dest_nonneg_product" ""
      end

    fun dest_neg_le_zero lit =
      let
        val (l, r) = realSyntax.dest_leq (boolSyntax.dest_neg lit)
      in
        if is_real_zero r then SOME l else NONE
      end
      handle Feedback.HOL_ERR _ =>
      let
        val (l, r) = realSyntax.dest_geq (boolSyntax.dest_neg lit)
      in
        if is_real_zero l then SOME r else NONE
      end
      handle Feedback.HOL_ERR _ => NONE

    fun dest_neg_ge_zero lit =
      let
        val (l, r) = realSyntax.dest_geq (boolSyntax.dest_neg lit)
      in
        if is_real_zero r then SOME l else NONE
      end
      handle Feedback.HOL_ERR _ =>
      let
        val (l, r) = realSyntax.dest_leq (boolSyntax.dest_neg lit)
      in
        if is_real_zero l then SOME r else NONE
      end
      handle Feedback.HOL_ERR _ => NONE

    val lits = strip_disj t
    val le_zero_vars = List.mapPartial dest_neg_le_zero lits
    val ge_zero_vars = List.mapPartial dest_neg_ge_zero lits

    fun find_bound_pair x =
      List.exists (fn y => x ~~ y) le_zero_vars andalso
      List.exists (fn y => x ~~ y) ge_zero_vars

    fun prove_for_factor (x, y) =
      if find_bound_pair x then
        let
          val thm = Drule.SPECL [x, y] REAL_ZERO_FACTOR_NONNEG_CLAUSE
        in
          Tactical.TAC_PROOF (([], t), metisLib.METIS_TAC
            [thm, realTheory.real_ge, realTheory.REAL_MUL_COMM])
        end
      else
        raise ERR "real_zero_factor_clause_prove" ""

    fun prove_from_lit lit =
      let
        val (l, r) = dest_nonneg_product lit
      in
        prove_for_factor (l, r)
        handle Feedback.HOL_ERR _ => prove_for_factor (r, l)
      end
  in
    Lib.tryfind prove_from_lit lits
  end

  val ediv_tm = Term.prim_mk_const {Thy = "integer", Name = "ediv"}
  val emod_tm = Term.prim_mk_const {Thy = "integer", Name = "emod"}

  (* Collect the (dividend, divisor) operands of the whole integer div/mod
     family.  Canonical totalization may expose raw [ediv]/[emod], so this is
     deliberately keyed by operation identity and arity rather than by a
     recorded clause shape. *)
  fun ediv_emod_operations target =
    let
      fun operation term =
        case boolSyntax.strip_comb term of
          (head, [numerator, denominator]) =>
            if List.exists (Term.same_const head)
                 [ediv_tm, emod_tm,
                  SmtReplayCanon.smt_ediv_total_tm,
                  SmtReplayCanon.smt_emod_total_tm] then
              SOME (numerator, denominator)
            else NONE
        | _ => NONE
      fun same (n, d) (n', d') = Term.aconv n n' andalso Term.aconv d d'
      fun add (operands, operations) =
        if List.exists (same operands) operations then operations
        else operands :: operations
    in
      List.foldl add []
        (List.mapPartial operation (Library.subterms target))
    end

  val SMT_RDIV_CANCEL_CLAUSE = HolSmtTheory.SMT_RDIV_CANCEL_CLAUSE
  val SMT_RDIV_INTRO_CANCEL_CLAUSE = HolSmtTheory.SMT_RDIV_INTRO_CANCEL_CLAUSE

  val ground_subterm_eval_max_nodes = 4096
  val ground_subterm_eval_max_calls = 8
  val ground_subterm_eval_steps_per_call = 100000

  (* [with_eval_steps n f x]: [f x] in which this thread's EVAL stops
     rewriting after [n] rewrites in all, as bossLib.EVALn does, keeping
     what it has rewritten.
     EVALn installs its counting stopper in computeLib.stoppers, one ref
     for the whole process, for the extent of the call: every other
     thread's evaluation is cut at the same count meanwhile, and two
     interleaved calls can leave a spent stopper installed.  This one is
     installed once, when this structure loads, counts per thread, and
     defers to the stopper found there. *)
  local
    val steps_left : int ref Thread_Data.var = Thread_Data.var ()
    val previous = !computeLib.stoppers
    fun previous_stop head =
      case previous of SOME f => f head | NONE => false
    fun stop head =
      case Thread_Data.get steps_left of
          SOME left =>
            if !left <= 0 then true
            else (left := !left - 1; previous_stop head)
        | NONE => previous_stop head
    val () = computeLib.stoppers := SOME stop
  in
    fun with_eval_steps n f x =
      Thread_Data.setmp steps_left (SOME (ref n)) f x
  end

  (* One bounded pass over an arithmetic obligation.  At an open node the
     conversion visits each immediate child once.  At a closed compound it
     spends one EVAL budget: a changed compound is selected and its children
     are not visited; an unchanged compound is not selected and the pass
     continues once through its children.  Thus every node is attempted at
     most once and maximal closed compounds changed by bounded EVAL are never
     revisited.  The 4096-node preflight and eight-attempt guard are hard:
     exceeding either raises without returning a rewrite.  Each EVAL call
     instead has a soft 100000-step stopper.  Reaching it may return a
     partially changed kernel theorem, and the conversion accepts that proved
     partial rewrite.  Wholly unchanged inputs raise without manufacturing a
     rewrite. *)
  fun ground_subterm_eval_conv target =
    let
      val nodes = SmtResource.term_nodes_up_to
        ground_subterm_eval_max_nodes target
      val _ = nodes <= ground_subterm_eval_max_nodes orelse
        raise ERR "ground_subterm_eval_conv"
          ("resource limit: input exceeds " ^
           Int.toString ground_subterm_eval_max_nodes ^
           " syntax nodes")
      val calls = ref 0
      fun eval_closed tm =
        let
          val _ = !calls < ground_subterm_eval_max_calls orelse
            raise ERR "ground_subterm_eval_conv"
              ("resource limit: more than " ^
               Int.toString ground_subterm_eval_max_calls ^
               " closed-compound attempts")
          val _ = calls := !calls + 1
          val th = with_eval_steps ground_subterm_eval_steps_per_call
            bossLib.EVAL tm
          val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl th)
        in
          if lhs ~~ rhs then raise Conv.UNCHANGED else th
        end
      fun one_pass tm =
        if List.null (Term.free_vars tm) then
          if Term.is_comb tm orelse Term.is_abs tm then
            (eval_closed tm
             handle Conv.UNCHANGED =>
               descend tm)
          else raise Conv.UNCHANGED
        else
          descend tm
      and descend tm =
        if Term.is_comb tm then
          let
            val (rator, rand) = Term.dest_comb tm
            val rator_thm = SOME (one_pass rator)
              handle Conv.UNCHANGED => NONE
            val rand_thm = SOME (one_pass rand)
              handle Conv.UNCHANGED => NONE
          in
            case (rator_thm, rand_thm) of
              (SOME rator_thm, SOME rand_thm) =>
                Thm.MK_COMB (rator_thm, rand_thm)
            | (SOME rator_thm, NONE) => Thm.AP_THM rator_thm rand
            | (NONE, SOME rand_thm) => Thm.AP_TERM rator rand_thm
            | (NONE, NONE) => raise Conv.UNCHANGED
          end
        else if Term.is_abs tm then
          let
            val (binder, body) = Term.dest_abs tm
          in
            Thm.ABS binder (one_pass body)
          end
        else raise Conv.UNCHANGED
    in
      Conv.CHANGED_CONV one_pass target
    end

  fun profiled_ground_subterm_eval_conv target =
    profile "arith-linear(5)(ground-subterm-eval)"
      ground_subterm_eval_conv target

  fun arith_prove_linear t =
    let
      fun profile_tactic name tac goal ctxt =
        let
          val (goals, validate) = profile name (fn () => tac goal ctxt) ()
        in
          (goals, if Library.arith_profile_details () then
             profile (name ^ "/validation") validate else validate)
        end
      fun arith_tactic rung (goal as (_, term)) =
        if Library.term_contains_real_ty term then
          profile_tactic ("arith-linear(" ^ rung ^ ")(real)")
            RealField.REAL_ARITH_TAC goal
        else
          profile_tactic ("arith-linear(" ^ rung ^ ")(int)")
            intLib.ARITH_TAC goal
      fun arith_opaque_conditionals (goal as (_, term)) ctxt =
        let
          fun prove abstract =
            if Library.term_contains_real_ty abstract
            then RealField.REAL_ARITH abstract
            else intLib.ARITH_PROVE abstract
          fun attempt target =
            let
              val atoms =
                if Library.is_nonlinear target
                then Library.arith_conditional_atoms target else []
            in
              case atoms of
                [] => NONE
              | _ => SOME (profile "arith-linear(opaque-conditionals)"
                  (Library.prove_abstracting_atoms prove atoms) target)
            end
          val result =
            if SmtResource.contains boolSyntax.is_cond term then
              SmtResource.with_resource_step_time "Arithmetic"
                "z3-opaque-conditionals" attempt term
            else NONE
        in
          case result of
            NONE => Tactical.ALL_TAC goal ctxt
          | SOME theorem => Tactic.ACCEPT_TAC theorem goal ctxt
        end
      (* With no arithmetic assumptions, either sign of an inequality
         can be made false by varying a free variable absent from the
         other side. The original Omega reducer tries both signs. *)
      fun independent variable term =
        let
          val seen = SmtReplayCanon.new_pointer_table ()
          fun visit node =
            not (SmtPointerTable.mark seen node) orelse
            (if Term.is_var node then not (Term.term_eq variable node)
             else if intSyntax.is_plus node then
               let val (left,right) = intSyntax.dest_plus node
               in visit left andalso visit right end
             else intSyntax.is_int_literal node)
        in visit term end
      fun unconstrained term =
        let
          fun unmatched (left,right) =
            Term.is_var right andalso independent right left
          val sides =
            if intSyntax.is_less term then SOME (intSyntax.dest_less term)
            else if intSyntax.is_leq term then SOME (intSyntax.dest_leq term)
            else NONE
        in
          case sides of NONE => false
            | SOME (left,right) =>
                unmatched (left,right) orelse unmatched (right,left)
        end
      fun omit_unconditional_failure
            (Traverse.REDUCER {name,initial,addcontext,apply}) =
        let
          exception Context of {underlying : exn, assumptions : bool}
          fun unpack context = (raise context) handle Context fields => fields
          fun add (context,theorems) =
            let val {underlying,assumptions} = unpack context in
              Context {underlying=addcontext (underlying,theorems),
                assumptions=assumptions orelse
                  List.exists (not o null o Thm.hyp) theorems}
            end
          fun reduce {solver,conv,context,stack,relation} term =
            let val {underlying,assumptions} = unpack context in
              if not assumptions andalso unconstrained term then
                Conv.NO_CONV term
              else
                apply {solver=solver,conv=conv,context=underlying,stack=stack,
                  relation=relation} term
            end
        in
          Traverse.REDUCER {name=name,initial=Context
            {underlying=initial,assumptions=false},addcontext=add,apply=reduce}
        end
        | omit_unconditional_failure reducer = reducer
      fun inequality t =
        if intSyntax.is_less t then SOME (intSyntax.dest_less t, true)
        else if intSyntax.is_leq t then SOME (intSyntax.dest_leq t, false)
        else NONE
      val difference = SmtSkeletonDispatch.affine_difference 10
      fun evaluate valuation (offset,coefficients) =
        List.foldl (fn ((variable,coefficient),sum) =>
          Arbint.+ (sum, Arbint.* (coefficient, valuation variable))) offset
          (Redblackmap.listItems coefficients)
      fun holds assignment (comparison,strict) =
        let val n = evaluate assignment comparison in
          Arbint.< (n,Arbint.zero) orelse
          (not strict andalso Arbint.compare (n,Arbint.zero) = EQUAL)
        end
      (* Omit only the failed decision. Both assignments satisfy every
         premise the integer reducer received, and they disagree on the
         comparison. Unsupported expressions still use the original
         reducer with all its premises. *)
      fun finite_models (comparison as (_,coefficients),strict) premises =
        let
          val active = Redblackmap.listItems coefficients
          val true_seen = ref false and false_seen = ref false
          fun consider assignment =
            if List.all (holds assignment) premises then
              (if holds assignment (comparison,strict) then true_seen := true
               else false_seen := true;
               !true_seen andalso !false_seen)
            else false
          fun assign [] bindings =
                consider (fn variable =>
                  case List.find (fn (key,_) => Term.term_eq key variable)
                         bindings of
                    NONE => Arbint.zero
                  | SOME (_,value) => value)
            | assign ((variable,_) :: rest) bindings =
                List.exists (fn value => assign rest
                  ((variable,Arbint.fromInt value) :: bindings)) [0,1,~1,2,~2]
        in length active <= 2 andalso assign active [] end
      fun has_both_models (variables,premises) term =
        let
          fun unmatched (left,right) =
            Term.is_var right andalso not (HOLset.member (variables,right))
            andalso independent right left
          fun free (variable, coefficient) =
            Arbint.compare (coefficient, Arbint.zero) <> EQUAL andalso
            not (HOLset.member (variables,variable))
        in
          case inequality term of NONE => false
            | SOME ((left,right),strict) =>
                unmatched (left,right) orelse unmatched (right,left) orelse
                (case difference left right of
                   SOME (comparison as (_,coefficients)) =>
                     List.exists free (Redblackmap.listItems coefficients)
                     orelse finite_models (comparison,strict) premises
                 | NONE => false)
        end
      (* The zero assignment satisfies every retained comparison. A
         variable absent from the premises remains free in that model. *)
      fun extend_variables (theorem, (variables,premises)) =
        if null (Thm.hyp theorem) then SOME (variables,premises)
        else
          let val proposition = Thm.concl theorem in
            (* The integer reducer ignores propositions whose only atom
               is a Boolean variable, including the condition of a split. *)
            if Term.is_var proposition orelse
               (boolSyntax.is_neg proposition andalso
                Term.is_var (boolSyntax.dest_neg proposition))
            then SOME (variables,premises)
            else case inequality proposition of NONE => NONE
            | SOME ((left,right),strict) =>
                (case difference left right of NONE => NONE
                 | SOME (comparison as (offset,coefficients)) =>
                     if Arbint.< (offset, Arbint.zero) orelse
                        (not strict andalso
                         Arbint.compare (offset, Arbint.zero) = EQUAL)
                     then SOME (List.foldl (fn ((var,_),set) =>
                            HOLset.add (set,var)) variables
                            (Redblackmap.listItems coefficients),
                            (comparison,strict) :: premises)
                     else NONE)
          end
      fun add_variables (theorem, variables) =
        Option.mapPartial (fn set => extend_variables (theorem,set)) variables
      fun omit_failed_search
            (Traverse.REDUCER {name,initial,addcontext,apply}) =
        let
          type model = Term.term HOLset.set *
            ((Arbint.int * (Term.term, Arbint.int) Redblackmap.dict) * bool)
              list
          exception Context of {underlying : exn, variables : model option}
          fun unpack context = (raise context) handle Context fields => fields
          fun add (context,theorems) =
            let val {underlying,variables} = unpack context in
              Context {underlying=addcontext (underlying,theorems),
                variables=List.foldl add_variables variables theorems}
            end
          fun reduce {solver,conv,context,stack,relation} term =
            let val {underlying,variables} = unpack context
                val skip = case variables of NONE => false
                  | SOME variables => has_both_models variables term
            in
              if skip then Conv.NO_CONV term
              else apply {solver=solver,conv=conv,context=underlying,
                  stack=stack,relation=relation} term
            end
        in
          Traverse.REDUCER {name=name,initial=Context
            {underlying=initial,variables=SOME (Term.empty_tmset,[])},
            addcontext=add,apply=reduce}
        end
        | omit_failed_search reducer = reducer
      fun guarded_arithmetic reduce =
        let
          val {name,rewrs,congs,ac,filter,dprocs,...} =
            simpLib.dest_ssfrag intSimps.INT_ARITH_ss
        in
          simpLib.SSFRAG {name=name,rewrs=rewrs,ac=ac,filter=filter,
            congs=congs,convs=[],dprocs=List.map reduce dprocs}
        end
      val TRY = Tactical.TRY
      fun arithmetic tm =
        let val ty = Term.type_of tm
        in ty = intSyntax.int_ty orelse ty = realSyntax.real_ty end
      val nodes = SmtResource.term_nodes_up_to arith_split_max_target_nodes t
      val small = nodes <= arith_split_max_target_nodes
      val normalize_tac =
        if small andalso SmtResource.contains arithmetic t
        then bossLib.RW_TAC else simpLib.SIMP_TAC
      fun has_prefix 0 _ = true
        | has_prefix count term =
            boolSyntax.is_imp_only term andalso
            has_prefix (count - 1) (Term.rand term)
      val int_arith =
        if nodes > 192 andalso has_prefix 24 t then
          guarded_arithmetic omit_failed_search
        else if small then intSimps.INT_ARITH_ss
        else guarded_arithmetic omit_unconditional_failure
    in
      Tactical.TAC_PROOF (([], t),
        (* Proved unfolding normalizes the integer div/mod syntax. *)
        (* rewrite the `ediv` and `emod` symbols so that the arithmetic
           decision procedures can solve terms containing these functions *)
        profile_tactic "arith-linear(1)(unfold-div-mod)"
          (PURE_REWRITE_TAC[integerTheory.EDIV_DEF, integerTheory.EMOD_DEF])
        (* the next rewrites are a workaround for this issue:
           https://github.com/HOL-Theorem-Prover/HOL/issues/1207 *)
        (* Proved alias rewriting preserves the linear fragment. *)
        >> profile_tactic "arith-linear(2)(normalize-aliases)"
          (PURE_REWRITE_TAC
            [integerTheory.INT_ABS, integerTheory.NUM_OF_INT])
        >> TRY arith_opaque_conditionals
        (* ARITH decides the normalized linear int/real fragment. *)
        >> TRY (arith_tactic "3")
        (* The arithmetic simpsets decide polynomial normalization,
           case-splitting small targets only. *)
        >> profile_tactic "arith-linear(4)(polynomial-normalize)"
          (normalize_tac
            (bossLib.arith_ss ++ intSimps.INT_RWTS_ss ++
             int_arith ++ realSimps.REAL_ARITH_ss)
            [Conv.GSYM integerTheory.INT_NEG_MINUS1])
        (* Bounded evaluation decides closed arithmetic subterms. *)
        >> TRY (Tactic.CONV_TAC profiled_ground_subterm_eval_conv)
        (* The final ARITH pass decides the remaining linear goal. *)
        >> TRY (arith_tactic "6"))
    end

  fun arith_prove_after_simp t =
    (* Preserve the generic simplifier fallback for small non-real goals;
       real division itself benefits from normalization before arithmetic. *)
    if not (SmtResource.contains
        (fn tm => Term.type_of tm = realSyntax.real_ty) t) andalso
       SmtResource.term_nodes_up_to arith_split_max_target_nodes t >
         arith_split_max_target_nodes then
      raise ERR "arith_prove_after_simp" "large target without reals"
    else
    let
      val t_eq_t' =
        simpLib.SIMP_CONV (bossLib.srw_ss())
          [HolSmtTheory.smt_rdiv_eq_div] t
        handle Conv.UNCHANGED => Thm.REFL t
      val t' = boolSyntax.rhs (Thm.concl t_eq_t')
    in
      if Term.aconv t t' then
        raise ERR "arith_prove_after_simp" "simplification made no progress"
      else
        Thm.EQ_MP (Thm.SYM t_eq_t') (arith_prove_linear t')
    end

  fun arith_prove_ediv_emod t =
    let
      (* Unfold totalized div/mod before the shared alias canonicalizer: its
         canonical emod spelling is an ediv polynomial, while Z3 conclusions
         can compare a totalized operation with the corresponding raw one.
         Keeping both raw operations aligned after the proved zero/nonzero
         definition split lets the arithmetic ladder handle any dividend. *)
      val unfold_total_conv = Rewrite.PURE_REWRITE_CONV
        [HolSmtTheory.smt_ediv_total_def,
         HolSmtTheory.smt_emod_total_def]
      val totalization = unfold_total_conv t
        handle Conv.UNCHANGED => Thm.REFL t
      val unfolded = boolSyntax.rhs (Thm.concl totalization)
      val aliases = SmtReplayCanon.cpc_term_canon_conv unfolded
      val normalization = Thm.TRANS totalization aliases
      val normalized = boolSyntax.rhs (Thm.concl normalization)
      val operations = ediv_emod_operations normalized
      fun add_divisor ((_, denominator), denominators) =
        if List.exists (Term.aconv denominator) denominators then denominators
        else denominator :: denominators
      val divisors = List.foldr add_divisor [] operations
      val _ = not (List.null divisors) orelse
        raise ERR "arith_prove_ediv_emod" "no integer div/mod operation"
      (* Three sign branches are complete for each divisor but multiply
         across unrelated divisors.  This rung is the bounded two-divisor
         fragment; larger formulas fail closed and continue down the replay
         ladder instead of starting exponential case expansion.  Dividend
         and denominator expressions themselves remain unrestricted. *)
      val _ = List.length divisors <= 2 orelse
        raise ERR "arith_prove_ediv_emod"
          "outside bounded two-divisor integer div/mod arithmetic"
      val simplify = bossLib.ASM_SIMP_TAC intLib.int_ss
        [integerTheory.EDIV_DEF, integerTheory.EMOD_DEF,
         integerTheory.INT_ABS, integerTheory.INT_DIV_0,
         integerTheory.INT_MOD0]
      fun finish () =
        Tactical.TRY intLib.ARITH_TAC
        THEN simplify
        THEN Tactical.TRY intLib.ARITH_TAC
      fun split [] = finish ()
        | split (denominator :: rest) =
            let
              val zero = boolSyntax.mk_eq
                (denominator, intSyntax.zero_tm)
              val positive = intSyntax.mk_less
                (intSyntax.zero_tm, denominator)
              val negative = intSyntax.mk_less
                (denominator, intSyntax.zero_tm)
            in
              (* Split zero first so both sign branches retain the explicit
                 nonzero fact needed by INT_DIV_0 and INT_MOD0. *)
              Tactic.ASM_CASES_TAC zero THENL
                [Tactical.TRY intLib.ARITH_TAC THEN split rest,
                 Tactic.ASM_CASES_TAC positive THENL
                   [Tactical.TRY intLib.ARITH_TAC THEN split rest,
                    SUBGOAL_THEN negative ASSUME_TAC THENL
                      [intLib.ARITH_TAC,
                       Tactical.TRY intLib.ARITH_TAC THEN split rest]]]
            end
      (* The decision procedures treat each operation with a symbolic
         divisor as an opaque atom; its division identity and remainder
         bounds are what Z3's arithmetic lemmas rely on. *)
      fun division_fact (numerator, denominator) =
        Tactic.MP_TAC (Drule.SPECL [numerator, denominator]
          HolSmtTheory.smt_ediv_emod_division)
      val proof = Tactical.TAC_PROOF (([], normalized),
        Tactical.MAP_EVERY division_fact operations THEN split divisors)
    in
      Thm.EQ_MP (Thm.SYM normalization) proof
    end

  datatype reading = Decides | Partly | Unread

  local
    fun int name = Term.prim_mk_const {Thy = "integer", Name = name}
    val injections =
      [int "int_of_num",
       Term.prim_mk_const {Thy = "realax", Name = "real_of_num"},
       intrealSyntax.real_of_int_tm]
    val linear =
      let open numSyntax in
        [plus_tm, minus_tm, less_tm, leq_tm, greater_tm, geq_tm, suc_tm,
         pre_tm, min_tm, max_tm, numeral_tm, bit1_tm, bit2_tm]
      end @
      let open intSyntax in
        [negate_tm, absval_tm, plus_tm, minus_tm, less_tm, leq_tm,
         greater_tm, geq_tm, min_tm, max_tm, Num_tm]
      end @
      let open realSyntax in
        [negate_tm, absval_tm, plus_tm, minus_tm, less_tm, leq_tm,
         greater_tm, geq_tm, min_tm, max_tm]
      end @ injections
    val products =
      [numSyntax.mult_tm, intSyntax.mult_tm, realSyntax.mult_tm]
    (* the second operand is the divisor *)
    val divisions =
      [numSyntax.div_tm, numSyntax.mod_tm, intSyntax.div_tm,
       intSyntax.mod_tm, intSyntax.quot_tm, intSyntax.rem_tm,
       realSyntax.div_tm, int "ediv", int "emod",
       SmtReplayCanon.smt_ediv_total_tm, SmtReplayCanon.smt_emod_total_tm,
       SmtReplayCanon.smt_rdiv_tm]
    val powers =
      [numSyntax.exp_tm, intSyntax.exp_tm, realSyntax.exp_tm]
    val zeros = [numSyntax.zero_tm, intSyntax.zero_tm, realSyntax.zero_tm]
    val partial =
      [numSyntax.even_tm, numSyntax.odd_tm, realSyntax.inv_tm,
       realSyntax.NUM_FLOOR_tm, realSyntax.NUM_CEILING_tm,
       intrealSyntax.INT_FLOOR_tm, intrealSyntax.INT_CEILING_tm,
       intrealSyntax.is_int_tm]
    fun among constants head =
      List.exists (Term.same_const head) constants
    val literal = SmtCongruence.literal_value
    fun is_literal t = Option.isSome (literal t)
    fun first_literal arguments =
      case arguments of
        a :: _ => is_literal a
      | [] => false
  in
    fun reading t =
      let val (head, arguments) = boolSyntax.strip_comb t in
        if not (Term.is_const head) then Unread
        else if among linear head then Decides
        else if among products head then
          if List.exists is_literal arguments then Decides else Partly
        else if among divisions head then
          (case arguments of
             [_, divisor] =>
               if List.exists (Term.aconv divisor) zeros then Unread
               else if is_literal divisor then Decides
               else Partly
           | _ => Partly)
        else if Term.same_const head intSyntax.divides_tm then
          if first_literal arguments then Decides else Partly
        else if among powers head then
          (case arguments of
             [base, exponent] =>
               if not (is_literal exponent) then Unread
               else if is_literal base then Decides
               else Partly
           | _ => Unread)
        else if among partial head then Partly
        else Unread
      end
  end

  (* A truth value that the decision procedures take apart, or an atom of
     theirs. *)
  fun is_connective t =
    Term.aconv t boolSyntax.T orelse Term.aconv t boolSyntax.F orelse
    boolSyntax.is_neg t orelse boolSyntax.is_conj t orelse
    boolSyntax.is_disj t orelse boolSyntax.is_imp_only t orelse
    boolSyntax.is_forall t orelse boolSyntax.is_exists t orelse
    boolSyntax.is_cond t orelse
    (boolSyntax.is_eq t andalso
     Term.type_of (boolSyntax.lhs t) = Type.bool)

  fun is_atom t =
    if boolSyntax.is_eq t then
      Library.is_number_type (Term.type_of (boolSyntax.lhs t))
    else reading t <> Unread

  (* The largest truth values of [t] that are neither a connective nor an
     arithmetic atom, those that are a premise of [t] or the negation of one
     first.  [] if [t] has no arithmetic atom.  A value with a variable that
     [t] binds is none of them. *)
  fun other_atoms t =
    let
      val bound = ref Term.empty_tmset
      val arithmetic = ref false
      val found = ref []
      val seen = ref (HOLset.empty Term.compare)
      fun binds s =
        not (HOLset.isEmpty (!bound)) andalso
        List.exists (fn v => HOLset.member (!bound, v)) (Term.free_vars s)
      fun add s =
        if HOLset.member (!seen, s) orelse binds s then ()
        else (seen := HOLset.add (!seen, s); found := s :: !found)
      fun whole s =
        if Term.is_abs s then
          (bound := HOLset.add (!bound, #1 (Term.dest_abs s)); NONE)
        else if Term.type_of s <> Type.bool orelse is_connective s then NONE
        else if is_atom s then (arithmetic := true; NONE)
        else (add s; NONE)
      val _ =
        SmtReplayCanon.rewrite_shared {whole = whole, node = fn _ => NONE} t
      fun premises s =
        case Lib.total boolSyntax.dest_imp_only s of
          SOME (premise, rest) =>
            Option.getOpt (Lib.total boolSyntax.dest_neg premise, premise)
            :: premises rest
        | NONE => []
      val assumed = HOLset.fromList Term.compare (premises t)
      val (units, others) =
        List.partition (fn a => HOLset.member (assumed, a))
          (List.rev (!found))
    in
      if !arithmetic then units @ others else []
    end

  (* Returns a proof of `t` using arithmetic decision procedures. *)
  fun decide t =
    (* Exact instantiation decides the rdiv intro-cancel clause. *)
    profile "arith(1)(rdiv-intro-cancel)"
      (Library.exact_inst SMT_RDIV_INTRO_CANCEL_CLAUSE) t
    handle Feedback.HOL_ERR _ =>
    (* Exact instantiation decides the rdiv cancel clause. *)
    profile "arith(2)(rdiv-cancel)"
      (Library.exact_inst SMT_RDIV_CANCEL_CLAUSE) t
    handle Feedback.HOL_ERR _ =>
    (* Proved normalization followed by linear arithmetic.
       A failed diagnostic classification must not skip this rung. *)
    profile (if (Library.contains_const SmtReplayCanon.smt_rdiv_tm t
                 handle Feedback.HOL_ERR _ => false)
             then "arith(3)(rdiv-normalize)"
             else "arith(3)(srw-normalize)") arith_prove_after_simp t
    handle Feedback.HOL_ERR _ =>
    (* The nested procedure decides linear int/real arithmetic. *)
    profile "arith(4)(linear)" arith_prove_linear t
    handle Feedback.HOL_ERR _ =>
    (* Div/mod replay is general with a loud two-divisor boundary. *)
    profile "arith(5)(ediv-emod)" arith_prove_ediv_emod t
    handle Feedback.HOL_ERR _ =>
    (* This handles general matched nonlinear integer products. *)
    profile "arith(6)(integer-product-bounds)" int_product_prove t
    handle Feedback.HOL_ERR _ =>
    (* This handles the real zero-factor clause family. *)
    profile "arith(7)(real-zero-factor)" real_zero_factor_clause_prove t
    handle Feedback.HOL_ERR _ =>
      (* nonlinear fallback: only after linear tactics fail, to avoid
         expensive SOS certificate search on goals linear tactics handle *)
      if Library.is_nonlinear t andalso
         not (Library.contains_nonpolynomial_arithmetic t) then
        (* The general NLA procedure fails loudly at its boundary. *)
        profile "arith(8)(nla)" Library.nla_prove t
      else raise ERR "prove" (Library.term_to_string t)

  (* [decide] on each case of [atoms]; it stops at the first case that it
     declines. *)
  fun by_cases atoms t =
    if Term.aconv t boolSyntax.T then boolTheory.TRUTH
    else
      case atoms of
        [] => decide t
      | atom :: rest =>
          let
            fun branch value =
              let
                val assumed =
                  Thm.ASSUME (boolSyntax.mk_eq (atom, value))
                val equation =
                  Conv.QCONV (Rewrite.REWRITE_CONV [assumed]) t
              in
                Thm.EQ_MP (Thm.SYM equation)
                  (by_cases rest (boolSyntax.rhs (Thm.concl equation)))
              end
          in
            Thm.DISJ_CASES (Thm.SPEC atom boolTheory.BOOL_CASES_AX)
              (branch boolSyntax.T) (branch boolSyntax.F)
          end

  fun prove t =
    decide t
    handle failure as Feedback.HOL_ERR _ =>
      case other_atoms t of
        [] => raise failure
      | atoms => by_cases atoms t

end
