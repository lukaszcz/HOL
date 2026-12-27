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
      ((if SmtResource.metis_admits t then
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

  (* Inspect small affine comparisons as well as native variable
     comparisons. Rewrites often put both variables on the left. *)
  fun affine_difference limit left right =
    let
      val remaining = ref limit
      exception NonAffine
      fun add variable weight (offset, coefficients) =
        let
          val previous = Option.getOpt (Redblackmap.peek
            (coefficients, variable), Arbint.zero)
        in (offset, Redblackmap.insert (coefficients, variable,
              Arbint.+ (weight, previous))) end
      fun atom sign term (state as (offset, coefficients)) =
        let
          val _ = remaining := !remaining - 1
          val _ = if !remaining < 0 then raise NonAffine else ()
          fun add_children (left,right) =
            atom sign right (atom sign left state)
          fun scale (left,right) =
            if intSyntax.is_int_literal left then
              atom (Arbint.* (sign,intSyntax.int_of_term left)) right state
            else if intSyntax.is_int_literal right then
              atom (Arbint.* (sign,intSyntax.int_of_term right)) left state
            else raise NonAffine
        in
          if Term.is_var term then add term sign state
          else if intSyntax.is_int_literal term then
            (Arbint.+ (offset, Arbint.* (sign,intSyntax.int_of_term term)),
             coefficients)
          else if intSyntax.is_plus term then
            add_children (intSyntax.dest_plus term)
          else if intSyntax.is_minus term then
            let val (left,right) = intSyntax.dest_minus term in
              atom (Arbint.~ sign) right (atom sign left state)
            end
          else if intSyntax.is_negated term then
            atom (Arbint.~ sign) (intSyntax.dest_negated term) state
          else if intSyntax.is_mult term then
            scale (intSyntax.dest_mult term)
          else raise NonAffine
        end
      val start = (Arbint.zero, Redblackmap.mkDict Term.compare)
    in
      SOME (atom (Arbint.~ Arbint.one) right (atom Arbint.one left start))
      handle NonAffine => NONE
    end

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
      val difference = affine_difference 10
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

  val ediv_tm = Term.prim_mk_const {Thy = "integer", Name = "ediv"}
  val emod_tm = Term.prim_mk_const {Thy = "integer", Name = "emod"}

  (* A false goal is declined before the rungs that search.  The goal is
     evaluated at a few values of its variables; the values only filter, and
     never enter a proof. *)
  local
    datatype value = Number of Arbrat.rat | Truth of bool

    (* A term has no value at a point: an operator or a binder that is not
       evaluated, or a division by zero, whose result is unspecified. *)
    exception No_value

    val zero = Arbrat.zero
    fun is_zero q = Arbrat.compare (q, zero) = EQUAL
    fun number (Number q) = q
      | number (Truth _) = raise No_value
    fun truth (Truth b) = b
      | truth (Number _) = raise No_value
    fun quotient (a, b) =
      if is_zero b then raise No_value else Arbrat./ (a, b)
    (* Euclidean division of integers: the remainder is not negative *)
    fun ediv (a, b) =
      let val q = quotient (a, b) in
        Arbrat.fromAInt (if Arbrat.< (zero, b) then Arbrat.floor q
                         else Arbrat.ceil q)
      end
    fun emod (a, b) = Arbrat.- (a, Arbrat.* (b, ediv (a, b)))
    fun power (a, n) =
      if n = 0 then Arbrat.one else Arbrat.* (a, power (a, n - 1))

    val binary_operators =
      [(intSyntax.plus_tm, fn (a, b) =>
          Number (Arbrat.+ (number a, number b))),
       (intSyntax.minus_tm, fn (a, b) =>
          Number (Arbrat.- (number a, number b))),
       (intSyntax.mult_tm, fn (a, b) =>
          Number (Arbrat.* (number a, number b))),
       (realSyntax.plus_tm, fn (a, b) =>
          Number (Arbrat.+ (number a, number b))),
       (realSyntax.minus_tm, fn (a, b) =>
          Number (Arbrat.- (number a, number b))),
       (realSyntax.mult_tm, fn (a, b) =>
          Number (Arbrat.* (number a, number b))),
       (realSyntax.div_tm, fn (a, b) =>
          Number (quotient (number a, number b))),
       (SmtReplayCanon.smt_rdiv_tm, fn (a, b) =>
          Number (quotient (number a, number b))),
       (ediv_tm, fn (a, b) =>
          Number (ediv (number a, number b))),
       (emod_tm, fn (a, b) =>
          Number (emod (number a, number b))),
       (SmtReplayCanon.smt_ediv_total_tm, fn (a, b) =>
          if is_zero (number b) then Number zero
          else Number (ediv (number a, number b))),
       (SmtReplayCanon.smt_emod_total_tm, fn (a, b) =>
          if is_zero (number b) then a
          else Number (emod (number a, number b))),
       (intSyntax.leq_tm, fn (a, b) =>
          Truth (Arbrat.<= (number a, number b))),
       (intSyntax.less_tm, fn (a, b) =>
          Truth (Arbrat.< (number a, number b))),
       (intSyntax.geq_tm, fn (a, b) =>
          Truth (Arbrat.>= (number a, number b))),
       (intSyntax.greater_tm, fn (a, b) =>
          Truth (Arbrat.> (number a, number b))),
       (realSyntax.leq_tm, fn (a, b) =>
          Truth (Arbrat.<= (number a, number b))),
       (realSyntax.less_tm, fn (a, b) =>
          Truth (Arbrat.< (number a, number b))),
       (realSyntax.geq_tm, fn (a, b) =>
          Truth (Arbrat.>= (number a, number b))),
       (realSyntax.greater_tm, fn (a, b) =>
          Truth (Arbrat.> (number a, number b)))]

    val unary_operators =
      [(intSyntax.negate_tm, Arbrat.negate),
       (realSyntax.negate_tm, Arbrat.negate),
       (intSyntax.absval_tm, Arbrat.abs),
       (realSyntax.absval_tm, Arbrat.abs),
       (realSyntax.inv_tm, fn a => quotient (Arbrat.one, a)),
       (intrealSyntax.real_of_int_tm, Lib.I),
       (intrealSyntax.INT_FLOOR_tm, Arbrat.fromAInt o Arbrat.floor)]

    val exponentials = [intSyntax.exp_tm, realSyntax.exp_tm]

    fun find operators head =
      Option.map #2
        (List.find (fn (c, _) => Term.same_const c head) operators)

    fun unary f a = SOME (f (Option.valOf a))
      handle No_value => NONE | Option.Option => NONE
    fun binary f (a, b) = SOME (f (Option.valOf a, Option.valOf b))
      handle No_value => NONE | Option.Option => NONE

    (* A connective has a value if one operand decides it. *)
    fun connective decisive (a, b) =
      let
        val decides = Option.getOpt (Option.map truth a, not decisive) =
          decisive orelse
          Option.getOpt (Option.map truth b, not decisive) = decisive
      in
        if decides then SOME (Truth decisive)
        else if Option.isSome a andalso Option.isSome b then
          SOME (Truth (not decisive))
        else NONE
      end

    fun negate a = unary (Truth o not o truth) a

    (* The values of [goal] at [count] points, where [variable v] holds
       those of [v].  One walk of the shared term serves all points. *)
    fun evaluate evaluate_power count variable goal =
      let
        val seen = SmtReplayCanon.new_pointer_table ()
        val indices = Vector.tabulate (count, Lib.I)
        fun column f = Vector.map f indices
        fun constant v = column (fn _ => SOME v)
        val undefined = column (fn _ => NONE)
        fun map1 f a = column (fn i => f (Vector.sub (a, i)))
        fun map2 f (a, b) =
          column (fn i => f (Vector.sub (a, i), Vector.sub (b, i)))
        fun value tm =
          case SmtPointerTable.probe seen tm of
            SmtPointerTable.Bound v => v
          | SmtPointerTable.Unbound place =>
              let val v = compute tm
              in SmtPointerTable.settle seen place tm v; v end
        and compute tm =
          if Term.is_var tm then variable tm
          else if intSyntax.is_int_literal tm then
            constant (Number (Arbrat.fromAInt (intSyntax.int_of_term tm)))
          else if realSyntax.is_real_literal tm then
            constant (Number (Arbrat.fromAInt (realSyntax.int_of_term tm)))
          else if Term.aconv tm boolSyntax.T then constant (Truth true)
          else if Term.aconv tm boolSyntax.F then constant (Truth false)
          else
            case boolSyntax.strip_comb tm of
              (head, [a]) =>
                if Term.same_const head boolSyntax.negation then
                  map1 negate (value a)
                else
                  (case find unary_operators head of
                     SOME f => map1 (unary (Number o f o number)) (value a)
                   | NONE => undefined)
            | (head, [a, b]) =>
                if Term.same_const head boolSyntax.conjunction then
                  map2 (connective false) (value a, value b)
                else if Term.same_const head boolSyntax.disjunction then
                  map2 (connective true) (value a, value b)
                else if Term.same_const head boolSyntax.implication then
                  map2 (fn (x, y) => connective true (negate x, y))
                    (value a, value b)
                else if Term.same_const head boolSyntax.equality then
                  map2 (binary (fn operands =>
                    Truth (case operands of
                             (Number x, Number y) =>
                               Arbrat.compare (x, y) = EQUAL
                           | (Truth x, Truth y) => x = y
                           | _ => raise No_value))) (value a, value b)
                else if evaluate_power andalso
                        List.exists (Term.same_const head) exponentials then
                  (case Lib.total numSyntax.dest_numeral b of
                     SOME n =>
                       map1 (unary (fn v =>
                         Number (power (number v, Arbnum.toInt n))))
                         (value a)
                   | NONE => undefined)
                else
                  (case find binary_operators head of
                     SOME f => map2 (binary f) (value a, value b)
                   | NONE => undefined)
            | (head, [c, a, b]) =>
                if Term.same_const head boolSyntax.conditional then
                  let val condition = value c
                      val yes = value a
                      val no = value b
                  in
                    column (fn i =>
                      case Vector.sub (condition, i) of
                        SOME (Truth true) => Vector.sub (yes, i)
                      | SOME (Truth false) => Vector.sub (no, i)
                      | _ => NONE)
                  end
                else undefined
            | _ => undefined
      in
        value goal
      end

    (* The variables of [goal], if they are all of types with values. *)
    fun variables_of goal =
      let
        val types = [intSyntax.int_ty, realSyntax.real_ty, Type.bool]
        val seen = SmtReplayCanon.new_pointer_table ()
        val found = ref (HOLset.empty Term.compare)
        fun walk tm =
          not (SmtPointerTable.mark seen tm) orelse
          (if Term.is_var tm then
             List.exists (fn ty => Term.type_of tm = ty) types andalso
             (found := HOLset.add (!found, tm); true)
           else List.all walk (SmtResource.term_children tm))
      in
        if walk goal then SOME (HOLset.listItems (!found)) else NONE
      end

    val number_of_points = 40

    (* A point of distinct values, then assignments of 0, 1, -1 and 2 to
       [variables]: all of them if they are few, otherwise the constant ones,
       those that vary one variable, and a fixed pseudo-random selection. *)
    fun points variables =
      let
        val values = [0, 1, ~1, 2]
        val count = List.length variables
        val distinct = List.tabulate (count, fn i => i + 2)
        fun all 0 = [[]]
          | all n =
              let val rest = all (n - 1) in
                List.concat (List.map (fn v =>
                  List.map (fn point => v :: point) rest) values)
              end
        fun constant v = List.tabulate (count, fn _ => v)
        fun single i v =
          List.tabulate (count, fn j => if i = j then v else 0)
        (* a linear congruential sequence; its low bits are poor *)
        fun mixed 0 _ = []
          | mixed n seed =
              let
                fun next (_, (state, point)) =
                  let val state = (state * 75 + 74) mod 65537 in
                    (state, List.nth (values, state div 64 mod 4) :: point)
                  end
                val (seed, point) =
                  List.foldl next (seed, []) variables
              in
                point :: mixed (n - 1) seed
              end
        val chosen =
          if count <= 2 then distinct :: all count
          else
            let
              val regular =
                distinct :: List.map constant values @
                List.concat (List.tabulate (count, fn i =>
                  List.map (single i) (List.tl values)))
              val room = number_of_points - List.length regular
            in
              if room <= 0 then List.take (regular, number_of_points)
              else regular @ mixed room 1
            end
        fun assign (variable, n) =
          (variable,
           if Term.type_of variable = Type.bool then Truth (n mod 2 <> 0)
           else Number (Arbrat.fromInt n))
      in
        List.map (fn point =>
          List.map assign (ListPair.zip (variables, point)))
          chosen
      end
  in
    fun false_at_a_point goal =
      case variables_of goal of
        NONE => false
      | SOME variables =>
          let
            val chosen = Vector.fromList (points variables)
            fun variable v =
              Vector.map (fn point =>
                Option.map #2
                  (List.find (fn (w, _) => Term.term_eq v w) point)) chosen
          in
            Vector.exists (fn SOME (Truth false) => true | _ => false)
              (evaluate true (Vector.length chosen) variable goal)
          end

    (* Try distinct values, ordered by premises that compare variables.
       Variables without such premises still get values.  The evaluator
       checks the entire goal.
       A type variable can be instantiated to [int]; unsupported ground
       types and operations remain unknown. *)
    fun ordered_counterexample goal =
      let
        val comes_before = [intSyntax.leq_tm, intSyntax.less_tm,
                            realSyntax.leq_tm, realSyntax.less_tm]
        val comes_after = [intSyntax.geq_tm, intSyntax.greater_tm,
                           realSyntax.geq_tm, realSyntax.greater_tm]
        fun edge premise =
          case boolSyntax.strip_comb premise of
            (head, [a, b]) =>
              if not (Term.is_var a andalso Term.is_var b) then NONE
              else if List.exists (Term.same_const head) comes_before
              then SOME (a, b)
              else if List.exists (Term.same_const head) comes_after
              then SOME (b, a)
              else NONE
          | _ => NONE
        val edges = List.mapPartial edge (#1 (boolSyntax.strip_imp_only goal))

        fun neighbours graph v =
          Option.getOpt (Redblackmap.peek (graph, v), [])
        val graph = List.foldl (fn ((a, b), graph) =>
            Redblackmap.insert (graph, a, b :: neighbours graph a))
          (Redblackmap.mkDict Term.compare) edges
        val seen = ref Term.empty_tmset
        fun visit (v, ordered) =
          if HOLset.member (!seen, v) then ordered
          else (seen := HOLset.add (!seen, v);
                v :: List.foldl visit ordered (neighbours graph v))
        val variables = SmtReplayImport.free_variables_dag goal
        val ordered = HOLset.foldl (fn (v, ordered) => visit (v, ordered))
          [] variables
        fun assign (v, (n, table)) =
          let
            val ty = Term.type_of v
            val value =
              if ty = Type.bool then SOME (Truth true)
              else if SmtReplayCanon.is_arith_type ty orelse
                      Type.is_vartype ty then
                SOME (Number (Arbrat.fromInt n))
              else NONE
          in
            (n + 1, Redblackmap.insert (table, v, value))
          end
        val (_, table) = List.foldl assign
          (0, Redblackmap.mkDict Term.compare) ordered
        fun variable v =
          Vector.fromList [Option.join (Redblackmap.peek (table, v))]
      in
        case Vector.sub (evaluate false 1 variable goal, 0) of
          SOME (Truth false) => true
        | _ => false
      end
  end

  val division_operators =
    [ediv_tm, emod_tm, SmtReplayCanon.smt_ediv_total_tm,
     SmtReplayCanon.smt_emod_total_tm]

  fun is_division tm =
    case boolSyntax.strip_comb tm of
      (f, [_, _]) => List.exists (Term.same_const f) division_operators
    | _ => false

  val has_division = SmtResource.exists_dag is_division

  (* Normalize a remainder under sums and products for the same divisor.
     Each theorem relates two dividends modulo that divisor. *)
  fun modular_normalization () =
    let
      val [absorb, add_left, add_right, mult_left, mult_right] =
        List.map Library.specialised_law
          (Drule.CONJUNCTS HolSmtTheory.smt_emod_total_congruence)
      val remainder = SmtReplayCanon.smt_emod_total_tm
      fun dest term =
        let val (operator, b) = Term.dest_comb term
            val (head, a) = Term.dest_comb operator
        in if Term.same_const head remainder then (a, b)
           else raise ERR "dest_remainder" "not a total remainder" end
      val order = SmtSkeletonProve.new_semantic_order ()
      val tables = ref (Redblackmap.mkDict order)
      fun table divisor =
        case Redblackmap.peek (!tables, divisor) of
          SOME memo => memo
        | NONE =>
            let val memo = SmtReplayCanon.new_pointer_table () in
              tables := Redblackmap.insert (!tables, divisor, memo);
              memo
            end
      fun normalize divisor =
        let
          val memo = table divisor
          fun lift law sibling theorem =
            let
              val (left, right) = boolSyntax.dest_eq (Thm.concl theorem)
              val (a, _) = dest left
              val (b, _) = dest right
            in Thm.MP (Library.law_specl law [divisor, a, b, sibling])
                      theorem
            end
          fun trans (SOME a, SOME b) = SOME (Thm.TRANS a b)
            | trans (SOME a, NONE) = SOME a
            | trans (NONE, b) = b
          fun visit term =
            case SmtPointerTable.probe memo term of
              SmtPointerTable.Bound result => result
            | SmtPointerTable.Unbound place =>
                let val result = norm term in
                  SmtPointerTable.settle memo place term result;
                  result
                end
          and binary (left, right) (left_law, right_law) =
            let
              val first = visit left
              val normalized_left = case first of
                  NONE => left
                | SOME th => #1 (dest (boolSyntax.rhs (Thm.concl th)))
            in
              trans (Option.map (lift left_law right) first,
                     Option.map (lift right_law normalized_left)
                       (visit right))
            end
          and norm term =
            if intSyntax.is_plus term then
              binary (intSyntax.dest_plus term) (add_left, add_right)
            else if intSyntax.is_mult term then
              binary (intSyntax.dest_mult term) (mult_left, mult_right)
            else
              case Lib.total dest term of
                SOME (value, inner) =>
                  if order (inner, divisor) = EQUAL then
                    trans (SOME (Library.law_specl absorb [divisor, value]),
                           visit value)
                  else NONE
              | NONE => NONE
        in visit end
    in fn term =>
      case Lib.total dest term of
        SOME (value, divisor) => normalize divisor value
      | NONE => NONE
    end

  val cast = intrealSyntax.real_of_int_tm

  local
    val is_int = intrealSyntax.is_int_tm
    val floor = intrealSyntax.INT_FLOOR_tm
    val floor_cast = Conv.REWR_CONV real_of_ratTheory.INT_FLOOR_REAL_OF_INT
    val check_integrality = Conv.REWR_CONV intrealTheory.is_int_def
    val fold_integrality = Conv.REWR_CONV
      (Drule.GEN_ALL (Thm.SYM (Drule.SPEC_ALL intrealTheory.is_int_def)))
    val unpack_cast = Conv.REWR_CONV HolSmtTheory.real_of_int_eq_floor
    val cast_order = Conv.REWR_CONV HolSmtTheory.real_of_int_ge_ceiling
    val cast_leq = Conv.THENC (Conv.REWR_CONV
      (Thm.SYM (Drule.SPEC_ALL realTheory.real_ge)), cast_order)
    fun applies head term =
      Term.is_comb term andalso Term.same_const (Term.rator term) head
    fun cast_equality term =
      let
        val (left, right) = boolSyntax.dest_eq term
      in
        if applies cast left andalso applies cast right then
          Conv.REWR_CONV intrealTheory.real_of_int_11 term
        else if applies cast left then
          fold_integrality term
          handle Feedback.HOL_ERR _ =>
            (Conv.THENC (Conv.REWR_CONV boolTheory.EQ_SYM_EQ, fold_integrality)
                 term
             handle Feedback.HOL_ERR _ => unpack_cast term)
        else if applies cast right then
          fold_integrality term
          handle Feedback.HOL_ERR _ =>
            Conv.THENC (Conv.REWR_CONV boolTheory.EQ_SYM_EQ, unpack_cast) term
        else Conv.NO_CONV term
      end
    fun literal_integrality term =
      if applies is_int term andalso
         HOLset.isEmpty (SmtReplayImport.free_variables_dag term) then
        Conv.THENC (check_integrality, SmtReplayCanon.ground_evaluate_conv)
          term
      else raise Conv.UNCHANGED
    fun cast_rewrite term =
      Conv.FIRST_CONV
        [floor_cast, cast_equality, cast_order, cast_leq, literal_integrality]
        term
    val total_rewrites = [
      HolSmtTheory.smt_ediv_total_eq_ediv,
      HolSmtTheory.smt_emod_total_eq_emod,
      HolSmtTheory.smt_ediv_total_one, HolSmtTheory.smt_ediv_total_zero,
      HolSmtTheory.smt_emod_total_one, HolSmtTheory.smt_emod_total_zero,
      HolSmtTheory.smt_ediv_total_neg, HolSmtTheory.smt_emod_total_neg,
      HolSmtTheory.smt_emod_total_divides]
    val rules = SmtSharedSimp.rules (bossLib.srw_ss () ++
      simpLib.rewrites
        (intrealTheory.is_int_def :: intrealTheory.INT_CEILING_INT_FLOOR ::
         total_rewrites))
  in
    (* Only the operators that require additional arithmetic normalization
       trigger this pass.  Its output is decided by the usual provers. *)
    fun normalise_arithmetic t =
      if not (SmtResource.exists_dag
                (fn term => List.exists (Term.same_const term)
                  [cast, floor, SmtReplayCanon.smt_ediv_total_tm,
                   SmtReplayCanon.smt_emod_total_tm]) t)
      then raise ERR "normalise_arithmetic" "no mixed casts or total division"
      else
        let
          val reduce_mod = modular_normalization ()
          fun node term =
            case reduce_mod term of
              SOME theorem => SOME theorem
            | NONE => SOME (cast_rewrite term)
                handle Feedback.HOL_ERR _ => NONE | Conv.UNCHANGED => NONE
          val structural =
            case SmtReplayCanon.rewrite_shared {whole = fn _ => NONE,
                                                  node = node} t of
              SOME theorem => theorem
            | NONE => Thm.REFL t
          val normalized =
            case SmtSharedSimp.normal_form rules []
                   (boolSyntax.rhs (Thm.concl structural)) of
              SOME theorem => Thm.TRANS structural theorem
            | NONE => structural
        in
          if SmtReplayCanon.equality_operands_alpha_equal
               (Thm.concl normalized)
          then raise ERR "normalise_arithmetic"
            "normalization made no progress"
          else normalized
        end
  end

  (* An equivalence is proved as two implications, up to the first that
     [prover] declines. *)
  fun by_directions prover t =
    if boolSyntax.is_eq t andalso
       Term.type_of (boolSyntax.lhs t) = Type.bool then
      let
        val (l, r) = boolSyntax.dest_eq t
        val left = prover (boolSyntax.mk_imp (l, r))
        val right = prover (boolSyntax.mk_imp (r, l))
      in
        Drule.IMP_ANTISYM_RULE left right
      end
    else prover t

  exception Counterexample

  fun check_at_points t =
    if profile "arith(points)" false_at_a_point t then
      raise Counterexample
    else ()

  fun nonlinear_method t =
    profile "arith(nonlinear)" (by_directions SmtNonlinearProve.prove) t

  fun linear_rungs t =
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
    (* This handles general matched nonlinear integer products. *)
    profile "arith(5)(integer-product-bounds)" int_product_prove t
    handle Feedback.HOL_ERR _ =>
    (* This handles the real zero-factor clause family. *)
    profile "arith(6)(real-zero-factor)" real_zero_factor_clause_prove t

  (* SOS certificate search, which is expensive on goals that the other
     rungs handle; it fails loudly at its boundary. *)
  fun nla_rung t =
    if Library.is_nonlinear t andalso
       not (Library.contains_nonpolynomial_arithmetic t) then
      profile "arith(7)(nla)" (by_directions Library.nla_prove) t
    else raise ERR "prove" (Library.term_to_string t)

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

  (* Maximal opaque truth values, with the unit premises first.  An atom
     that mentions a variable bound at its occurrence cannot be split. *)
  fun other_atoms order t =
    let
      val arithmetic = ref false
      val found = ref []
      val atoms = ref (HOLset.empty order)
      fun add bound s =
        if HOLset.member (!atoms, s) orelse
           (not (HOLset.isEmpty bound) andalso
            not (HOLset.isEmpty (HOLset.intersection
              (bound, SmtReplayImport.free_variables_dag s)))) then ()
        else (atoms := HOLset.add (!atoms, s); found := s :: !found)
      fun visit bound seen s =
        if not (SmtPointerTable.mark seen s) then ()
        else if Term.is_abs s then
          let
            val _ = SmtResource.term_children_under
              (not (HOLset.isEmpty bound)) s
            val (v, body) = Term.dest_abs s
          in
            visit (HOLset.add (bound, v)) (SmtReplayCanon.new_pointer_table ())
              body
          end
        else if Term.type_of s = Type.bool andalso not (is_connective s) then
          if is_atom s then (arithmetic := true; descend bound seen s)
          else add bound s
        else descend bound seen s
      and descend bound seen s =
        let val (head, arguments) = boolSyntax.strip_comb s in
          if Term.is_abs head then visit bound seen head else ();
          List.app (visit bound seen) arguments
        end
      val () = visit Term.empty_tmset (SmtReplayCanon.new_pointer_table ()) t
    in
      if not (!arithmetic) then []
      else
        let
          val (premises, _) = boolSyntax.strip_imp_only t
          fun strip_neg p = Option.getOpt (Lib.total boolSyntax.dest_neg p, p)
          val assumed = HOLset.fromList order (List.map strip_neg premises)
          val (units, others) =
            List.partition (fn a => HOLset.member (assumed, a))
              (List.rev (!found))
        in units @ others end
    end

  fun normalized_prove t =
    let
      val equality = normalise_arithmetic t
      val target = boolSyntax.rhs (Thm.concl equality)
      val theorem =
        if Term.aconv target boolSyntax.T then boolTheory.TRUTH
        else linear_rungs target
    in Thm.EQ_MP (Thm.SYM equality) theorem end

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
    profile "arith(total-and-casts)" normalized_prove t
    handle Feedback.HOL_ERR _ =>
    (* The remaining rungs search. *)
    (check_at_points t;
     (* The case splits of the linear rungs need not end on goals with
        products, so the method for them comes first there. *)
     if Library.is_nonlinear t then
       nonlinear_method t
       handle Feedback.HOL_ERR _ =>
         linear_rungs t handle Feedback.HOL_ERR _ => nla_rung t
     else
       linear_rungs t
       handle failure as Feedback.HOL_ERR _ =>
         if has_division t then nonlinear_method t else raise failure)

  (* A case is simplified once per shared node.  The equation is later
     used to transport the proof of the residual goal and its hypotheses. *)
  val bool_simplify = Conv.REPEATC (Rewrite.REWRITES_CONV Rewrite.bool_rewrites)

  fun simplify_case atom value t =
    let
      val assumed = Thm.ASSUME (boolSyntax.mk_eq (atom, value))
      val free = Susp.delay (fn () => SmtReplayImport.free_variables_dag atom)
      fun whole s =
        if Term.aconv s atom then SOME (SOME (Thm.TRANS
          (Thm.ALPHA s atom) assumed))
        else if Term.is_abs s then
          let val _ = SmtResource.term_children s in
            if HOLset.member (Susp.force free, #1 (Term.dest_abs s))
            then SOME NONE else NONE
          end
        else NONE
      fun node s = SOME (bool_simplify s) handle Conv.UNCHANGED => NONE
    in
      SmtReplayCanon.rewrite_shared {whole = whole, node = node} t
    end

  fun case_prover () =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      val proved = ref (Redblackmap.mkDict order)
      fun solve t =
        if Term.aconv t boolSyntax.T then boolTheory.TRUTH
        else case Redblackmap.peek (!proved, t) of
          SOME theorem => theorem
        | NONE =>
            let
              val theorem =
                case other_atoms order t of
                  [] => decide t
                | atom :: _ => (check_at_points t; split t atom)
            in proved := Redblackmap.insert (!proved, t, theorem); theorem end
      and split t atom =
        let
          fun branch value =
            case simplify_case atom value t of
              SOME equation => Thm.EQ_MP (Thm.SYM equation)
                (solve (boolSyntax.rhs (Thm.concl equation)))
            | NONE => decide t
        in
          Thm.DISJ_CASES (Thm.SPEC atom boolTheory.BOOL_CASES_AX)
            (branch boolSyntax.T) (branch boolSyntax.F)
        end
    in
      fn failure => fn t =>
        case other_atoms order t of
          [] => raise failure
        | atom :: _ => split t atom
    end

  (* Dropping premises that contain no arithmetic can suffice.  When it
     does, restore them by weakening; a failed proof of the stronger goal
     leaves the original obligation to the full proof procedure. *)
  fun without_boolean_premises prove t =
    let
      val (premises, target) = boolSyntax.strip_imp_only t
      fun arithmetic_atom s = Term.type_of s = Type.bool andalso
        not (is_connective s) andalso is_atom s
      fun has_arithmetic p =
        arithmetic_atom p orelse SmtResource.exists_dag arithmetic_atom p
      val (keep, omit) = List.partition has_arithmetic premises
    in
      if List.null omit orelse
         (List.null keep andalso not (has_arithmetic target)) then NONE
      else
        let
          val stronger = prove (boolSyntax.list_mk_imp (keep, target))
          val conclusion = Drule.LIST_MP (List.map Thm.ASSUME keep) stronger
        in
          SOME (List.foldr (fn (p, theorem) => Thm.DISCH p theorem)
                  conclusion premises)
        end
    end
    handle Feedback.HOL_ERR _ => NONE | Counterexample => NONE

  fun prove t =
    let
      fun prove_cases s =
        decide s handle error as Feedback.HOL_ERR _ => case_prover () error s
    in
      case without_boolean_premises prove_cases t of
        SOME theorem => theorem
      | NONE => prove_cases t
    end
    handle Counterexample =>
      raise ERR "prove" "the goal is false for some values of its variables"

end
