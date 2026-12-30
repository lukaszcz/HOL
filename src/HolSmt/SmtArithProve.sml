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
  (* Initial allowance for native arithmetic case splitting. *)
  val arith_split_max_target_nodes = 1000
  (* Initial size and premise depth for guarding contextual search. *)
  val arith_guard_target_nodes = 192
  val arith_guard_premise_count = 24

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
    val order = SmtSkeletonProve.new_semantic_order ()
    fun lower_bounds_for x =
      List.mapPartial (fn tm =>
        case dest_lower_bound tm of
          SOME (lower, upper) =>
          if order (upper, x) = EQUAL then SOME lower else NONE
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

    val order = SmtSkeletonProve.new_semantic_order ()
    fun find_bound_pair x =
      List.exists (fn y => order (x, y) = EQUAL) le_zero_vars andalso
      List.exists (fn y => order (x, y) = EQUAL) ge_zero_vars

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

  (* An exact instance of a closed real division schema. Give each pattern
     occurrence its own name so matching never compares repeated operands.
     The endpoint proof checks that the chosen instance matches all of them. *)
  fun rdiv_instance schema =
    let
      val names = ref []
      fun linearize t =
        if Term.is_var t then
          let val name = Term.genvar (Term.type_of t) in
            names := (name, t) :: !names; name
          end
        else if Term.is_comb t then
          Term.mk_comb (linearize (Term.rator t), linearize (Term.rand t))
        else t
      val pattern = linearize (Thm.concl schema)
      val variables = !names
      fun replacement bindings (name, var) =
        {redex = var, residue = Option.getOpt
          (Lib.subst_assoc (Term.aconv name) bindings, name)}
      fun instance t =
        let
          val (bindings, _) = Term.match_term pattern t
          val substitution = Lib.subst_keep_last Term.aconv
            (List.map (replacement bindings) variables)
          val theorem = Thm.INST substitution schema
        in Thm.EQ_MP (SmtReplayTermBridge.nodewise_equality
             (Thm.concl theorem) t) theorem end
    in instance end

  val rdiv_cancel = rdiv_instance HolSmtTheory.SMT_RDIV_CANCEL_CLAUSE
  val rdiv_intro_cancel =
    rdiv_instance HolSmtTheory.SMT_RDIV_INTRO_CANCEL_CLAUSE

  (* Initial limits for the closed-subterm evaluation pass. *)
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
            if !left > 0 then (left := !left - 1; previous_stop head)
            else if !left = 0 then
              (left := ~1; SmtResource.step_breached (); true)
            else true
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
     revisited.  The preflight and compound count defer this pass if it
     reaches its budget. An EVAL call can return a checked partial rewrite
     when it uses its allowance. Wholly unchanged inputs decline. *)
  fun ground_subterm_eval_conv target =
    let
      val _ = SmtResource.check_nodes "ground_subterm_eval_conv"
        SmtResource.term_nodes_up_to ground_subterm_eval_max_nodes target
      val calls = ref 0
      val steps_per_call =
        SmtResource.scaled ground_subterm_eval_steps_per_call
      fun eval_closed tm =
        let
          val _ = if SmtResource.exceeds ground_subterm_eval_max_calls
              (!calls + 1) then
            SmtResource.raise_limit "ground_subterm_eval_conv"
              "closed-compound evaluation budget reached"
            else ()
          val _ = calls := !calls + 1
          val th = with_eval_steps steps_per_call bossLib.EVAL tm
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

  fun exact_conclusion t theorem =
    let val result = Thm.concl theorem in
      if Portable.pointer_eq (result, t) then theorem
      else Thm.EQ_MP (SmtReplayTermBridge.nodewise_equality result t) theorem
    end
    handle error as Feedback.HOL_ERR detail =>
      if SmtResource.is_limit detail then theorem else raise error

  fun linear_decision t = exact_conclusion t
    (if Library.term_contains_real_ty t then RealField.REAL_ARITH t
     else intLib.ARITH_PROVE t)

  local
    val definitions = [integerTheory.EDIV_DEF, integerTheory.EMOD_DEF]
    val unfold = Rewrite.PURE_REWRITE_CONV definitions
    val unfold_at_root = Rewrite.GEN_REWRITE_CONV Lib.I
      Rewrite.empty_rewrites definitions
    val reduce = simpLib.SIMP_CONV
      (boolSimps.bool_ss ++ intSimps.INT_REDUCE_ss) definitions
    val operand = Term.genvar intSyntax.int_ty

    fun nonzero_literal divisor = intSyntax.is_int_literal divisor andalso
      not (Term.aconv divisor intSyntax.zero_tm)

    fun literal_application term =
      case SmtReplayCanon.dest_raw_euclidean term of
        SOME (_, _, divisor) => nonzero_literal divisor
      | NONE => false

    (* Resolve literal sign guards and absolute divisors before Omega
       introduces witnesses. Work on a small application so this only
       simplifies the divisor and does not traverse the shared dividend. *)
    fun node term =
      case SmtReplayCanon.dest_raw_euclidean term of
        SOME (_, dividend, divisor) =>
          if nonzero_literal divisor then
            let
              val head = Term.rator (Term.rator term)
              val pattern = Term.list_mk_comb (head, [operand, divisor])
            in SOME (Thm.INST [{redex = operand, residue = dividend}]
              (reduce pattern)) end
          else SOME (unfold_at_root term)
      | NONE => NONE
  in
  fun unfold_div_mod target =
    if Library.exists_shared_subterm literal_application target then
      case (SmtReplayCanon.new_shared_rewriter
              SmtReplayTermBridge.exact_left {whole = Lib.K NONE, node = node}
              target handle Feedback.HOL_ERR _ => NONE
                          | Conv.UNCHANGED => NONE) of
        SOME equation => equation
      | _ => unfold target
    else unfold target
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
          fun attempt target =
            let
              val atoms =
                if Library.is_nonlinear target
                then Library.arith_conditional_atoms target else []
            in
              case atoms of
                [] => NONE
              | _ => SOME (profile "arith-linear(opaque-conditionals)"
                  (Library.prove_abstracting_atoms linear_decision atoms)
                  target)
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
      fun has_prefix 0 _ = true
        | has_prefix count term =
            boolSyntax.is_imp_only term andalso
            has_prefix (count - 1) (Term.rand term)
      fun polynomial_normalize goal ctxt =
        let
          val split_limit = SmtResource.scaled arith_split_max_target_nodes
          val nodes = SmtResource.term_nodes_up_to split_limit t
          val small = not (SmtResource.exceeds_effective split_limit nodes)
          val normalize_tac =
            if small andalso SmtResource.contains arithmetic t
            then bossLib.RW_TAC else simpLib.SIMP_TAC
          val int_arith =
            if nodes > SmtResource.scaled arith_guard_target_nodes andalso
               has_prefix (SmtResource.scaled arith_guard_premise_count) t
            then
              (SmtResource.step_breached ();
               guarded_arithmetic omit_failed_search)
            else if small then intSimps.INT_ARITH_ss
            else guarded_arithmetic omit_unconditional_failure
        in
          normalize_tac
            (bossLib.arith_ss ++ intSimps.INT_RWTS_ss ++
             int_arith ++ realSimps.REAL_ARITH_ss)
            [Conv.GSYM integerTheory.INT_NEG_MINUS1] goal ctxt
        end
    in
      exact_conclusion t (Tactical.TAC_PROOF (([], t),
        profile_tactic "arith-linear(1)(unfold-div-mod)"
          (Tactic.CONV_TAC unfold_div_mod)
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
          polynomial_normalize
        (* Bounded evaluation decides closed arithmetic subterms. *)
        >> TRY (Tactic.CONV_TAC profiled_ground_subterm_eval_conv)
        (* The final ARITH pass decides the remaining linear goal. *)
        >> TRY (arith_tactic "6")))
    end

  fun arith_prove_after_simp t =
    (* Preserve the generic simplifier fallback for small non-real goals;
       real division itself benefits from normalization before arithmetic. *)
    let
      val _ = if SmtResource.contains
          (fn tm => Term.type_of tm = realSyntax.real_ty) t then ()
        else SmtResource.check_nodes "arith_prove_after_simp"
          SmtResource.term_nodes_up_to arith_split_max_target_nodes t
      val t_eq_t' =
        simpLib.SIMP_CONV (bossLib.srw_ss())
          [HolSmtTheory.smt_rdiv_eq_div] t
        handle Conv.UNCHANGED => Thm.REFL t
      val t' = boolSyntax.rhs (Thm.concl t_eq_t')
    in
      if SmtSkeletonProve.new_semantic_order () (t, t') = EQUAL then
        raise ERR "arith_prove_after_simp" "simplification made no progress"
      else
        exact_conclusion t (Thm.EQ_MP (Thm.SYM t_eq_t') (arith_prove_linear t'))
    end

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
    (* HOL integer division rounds down, so a nonzero remainder has
       the divisor's sign. *)
    fun int_div (a, b) = Arbrat.fromAInt (Arbrat.floor (quotient (a, b)))
    fun int_mod (a, b) = Arbrat.- (a, Arbrat.* (b, int_div (a, b)))
    (* A sample is only a filter.  Skip powers when the estimated bit
       length of the numerator or denominator exceeds this budget. *)
    val sample_power_bits = Arbnum.fromInt 4096
    fun power (a, n) =
      let
        val numerator = Arbint.toNat (Arbint.abs (Arbrat.numerator a))
        val denominator = Arbrat.denominator a
        fun step (base, exponent, result) =
          let
            val (half, parity) = Arbnum.divmod (exponent, Arbnum.two)
            val result = if parity = Arbnum.zero then result
                         else Arbrat.* (result, base)
          in
            if half = Arbnum.zero then result
            else step (Arbrat.* (base, base), half, result)
          end
        fun bits value = Arbnum.+ (Arbnum.log2 value, Arbnum.one)
      in
        if n = Arbnum.zero then Arbrat.one
        else if numerator = Arbnum.zero then Arbrat.zero
        else if numerator = Arbnum.one andalso denominator = Arbnum.one then
          if Arbnum.mod (n, Arbnum.two) = Arbnum.zero then Arbrat.one else a
        else if Arbnum.> (Arbnum.* (bits numerator, n), sample_power_bits)
             orelse Arbnum.> (Arbnum.* (bits denominator, n), sample_power_bits)
        then raise No_value
        else step (a, n, Arbrat.one)
      end

    val binary_operators =
      [(intSyntax.plus_tm, fn (a, b) =>
          Number (Arbrat.+ (number a, number b))),
       (intSyntax.minus_tm, fn (a, b) =>
          Number (Arbrat.- (number a, number b))),
       (intSyntax.mult_tm, fn (a, b) =>
          Number (Arbrat.* (number a, number b))),
       (intSyntax.div_tm, fn (a, b) =>
          Number (int_div (number a, number b))),
       (intSyntax.mod_tm, fn (a, b) =>
          Number (int_mod (number a, number b))),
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
       (SmtReplayCanon.ediv_tm, fn (a, b) =>
          Number (ediv (number a, number b))),
       (SmtReplayCanon.emod_tm, fn (a, b) =>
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
                         Number (power (number v, n))))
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

    (* The sample count steers false goals away from proof search. *)
    val number_of_points = 40

    (* A point of distinct values, then assignments of 0, 1, -1 and 2 to
       [variables]: all of them if they are few, otherwise the constant ones,
       those that vary one variable, and a fixed pseudo-random selection. *)
    fun points count =
      let
        val values = Vector.fromList [0, 1, ~1, 2]
        fun distinct i = i + 2
        fun constant v _ = v
        fun exhaustive point i =
          Vector.sub (values, point div (if count - i = 2 then 4 else 1) mod 4)
        fun single point i =
          if i = point div 3 then Vector.sub (values, 1 + point mod 3) else 0
        (* A linear congruential sequence, discarding the poor low bits. *)
        fun mixed 0 _ = []
          | mixed n seed =
              let
                fun draw (0, state, point) = (state, Vector.fromList point)
                  | draw (left, state, point) =
                      let
                        val state = (state * 75 + 74) mod 65537
                        val value = Vector.sub (values, state div 64 mod 4)
                      in draw (left - 1, state, value :: point) end
                val (seed, point) = draw (count, seed, [])
              in
                (fn i => Vector.sub (point, i)) :: mixed (n - 1) seed
              end
      in
        Vector.fromList (distinct ::
          (if count <= 2 then
             List.tabulate (case count of 0 => 1 | 1 => 4 | _ => 16, exhaustive)
           else
             let
               val room = number_of_points - 1 - Vector.length values
               val singles = Int.min (room, 3 * Int.min (count, room))
             in
               Vector.foldr (fn (v, rest) => constant v :: rest)
                 (List.tabulate (singles, single) @ mixed (room - singles) 1)
                 values
             end))
      end
  in
    fun false_at_a_point goal =
      case variables_of goal of
        NONE => false
      | SOME variables =>
          let
            val chosen = points (List.length variables)
            val (_, indices) = List.foldl (fn (v, (i, table)) =>
              (i + 1, Redblackmap.insert (table, v, i)))
              (0, Redblackmap.mkDict Term.compare) variables
            fun variable v =
              let
                val i = Redblackmap.find (indices, v)
                val boolean = Term.type_of v = Type.bool
                fun value point =
                  let val n = point i in
                    SOME (if boolean then Truth (n mod 2 <> 0)
                          else Number (Arbrat.fromInt n))
                  end
              in Vector.map value chosen end
          in
            Vector.exists (fn SOME (Truth false) => true | _ => false)
              (evaluate true (Vector.length chosen) variable goal)
          end

    val comes_before = [intSyntax.leq_tm, intSyntax.less_tm,
                        realSyntax.leq_tm, realSyntax.less_tm]
    val comes_after = [intSyntax.geq_tm, intSyntax.greater_tm,
                       realSyntax.geq_tm, realSyntax.greater_tm]

    fun order_edges goal =
      let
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
      in List.mapPartial edge (#1 (boolSyntax.strip_imp_only goal)) end

    fun ordered_variables edges goal =
      let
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
      in HOLset.foldl visit [] (SmtReplayImport.free_variables_dag goal) end

    (* Try distinct values, ordered by premises that compare variables.
       Variables without such premises still get values. The evaluator
       checks the entire goal. A type variable can be instantiated to
       [int]; unsupported ground types and operations remain unknown. *)
    fun ordered_counterexample goal =
      let
        val ordered = ordered_variables (order_edges goal) goal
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

    val point_orders =
      [(false, false, [intSyntax.leq_tm, realSyntax.leq_tm, numSyntax.leq_tm]),
       (true, false,
        [intSyntax.less_tm, realSyntax.less_tm, numSyntax.less_tm]),
       (false, true, [intSyntax.geq_tm, realSyntax.geq_tm, numSyntax.geq_tm]),
       (true, true, [intSyntax.greater_tm, realSyntax.greater_tm,
                     numSyntax.greater_tm])]
    fun point_order head =
      Portable.first_opt (fn _ => fn (strict, reverse, heads) =>
        if List.exists (Term.same_const head) heads then SOME (strict, reverse)
        else NONE) point_orders

    (* Rank the variable comparisons after collapsing the already checked
       order components. Check the rank even on strict or cyclic inputs.
       The components choose values; they never replace any premise. *)
    fun ordered_instance equalities goal =
      let
        fun edge premise =
          case boolSyntax.strip_comb premise of
            (head, [a, b]) =>
              if Term.is_var a andalso Term.is_var b then
                Option.map (fn (strict, reverse) =>
                  if reverse then (b, a, strict) else (a, b, strict))
                  (point_order head)
              else NONE
          | _ => NONE
        val edges = List.mapPartial edge
          (#1 (boolSyntax.strip_imp_only goal))
      in
        if List.null edges then NONE
        else
          let
            val order = SmtSkeletonProve.new_semantic_order ()
            fun alias (th, table) =
              let val (a, b) = boolSyntax.dest_eq (Thm.concl th)
              in Redblackmap.insert (table, b, a) end
            val aliases = List.foldl alias (Redblackmap.mkDict order)
              equalities
            fun representative v =
              Option.getOpt (Redblackmap.peek (aliases, v), v)
            val components = ref (Redblackmap.mkDict order)
            fun numeric ty = ty = intSyntax.int_ty orelse
              ty = realSyntax.real_ty orelse ty = numSyntax.num
            val variables = List.filter (numeric o Term.type_of)
              (HOLset.listItems (SmtReplayImport.free_variables_dag goal))
            fun node (v, graph) =
              let val key = representative v in
                case Redblackmap.peek (!components, key) of
                  SOME _ => graph
                | NONE =>
                    let val i = Redblackmap.numItems (!components) in
                      components := Redblackmap.insert (!components, key, i);
                      Int_Graph.new_node (i, ()) graph
                    end
              end
            fun component v =
              Redblackmap.find (!components, representative v)
            val graph = List.foldl node Int_Graph.empty variables
            val comparisons = List.map (fn (a, b, strict) =>
              (component a, component b, strict)) edges
            fun connect ((a, b, _), graph) =
              if a = b then graph else Int_Graph.add_edge (a, b) graph
            val graph = List.foldl connect graph comparisons
            val ranked = Int_Graph.all_succs graph (Int_Graph.keys graph)
            val ranks = Array.array (Redblackmap.numItems (!components), 0)
            fun number (i, n) = (Array.update (ranks, i, n); n + 1)
            val _ = List.foldl number 0 ranked
            fun rank i = Array.sub (ranks, i)
            fun satisfies (a, b, strict) =
              if strict then rank a < rank b else rank a <= rank b
            fun numeral ty n =
              if ty = intSyntax.int_ty then intSyntax.term_of_int
                (Arbint.fromInt n)
              else if ty = realSyntax.real_ty then realSyntax.term_of_int
                (Arbint.fromInt n)
              else numSyntax.mk_numeral (Arbnum.fromInt n)
          in
            if not (List.all satisfies comparisons) then NONE
            else
              let
                fun assign (v, table) =
                  Redblackmap.insert (table, v,
                    numeral (Term.type_of v) (rank (component v)))
                val table = List.foldl assign (Redblackmap.mkDict order)
                  variables
                val seen = SmtReplayCanon.new_pointer_table ()
                val evaluated = ref false
                fun order_literal t = intSyntax.is_int_literal t orelse
                  realSyntax.is_real_literal t orelse numSyntax.is_numeral t
                fun evaluate t =
                  let val (operator, b) = Term.dest_comb t in
                    if not (Term.is_comb operator) orelse not (order_literal b)
                    then t
                    else
                      let val (head, a) = Term.dest_comb operator in
                        if order_literal a andalso
                           Option.isSome (point_order head) then
                          let
                            val rhs =
                              boolSyntax.rhs (Thm.concl (bossLib.EVAL t))
                          in
                            if Term.term_eq rhs boolSyntax.T orelse
                               Term.term_eq rhs boolSyntax.F then
                              (evaluated := true; rhs)
                            else t
                          end
                        else t
                      end
                  end
                fun specialize t = SmtPointerTable.memo seen t (fn () =>
                  if Term.is_var t then
                    Option.getOpt (Redblackmap.peek (table, t), t)
                  else if Term.is_abs t then raise Conv.UNCHANGED
                  else if Term.is_comb t then
                    let
                      val (f, x) = Term.dest_comb t
                      val (g, y) = (specialize f, specialize x)
                      val instance = if Portable.pointer_eq (f, g) andalso
                        Portable.pointer_eq (x, y) then t
                        else Term.mk_comb (g, y)
                    in evaluate instance end
                  else t)
                val instance = specialize goal
              in if !evaluated then SOME instance else NONE end
          end
      end
      handle Conv.UNCHANGED => NONE
           | error as Feedback.HOL_ERR detail =>
               if SmtResource.is_limit detail then raise error else NONE

  end

  (* An order cycle forces equality of its members. Use paths to and from
     a representative, retaining one checked equality per other vertex. *)
  local
    fun laws (le, ge, reverse, trans, antisym) =
      (le, ge, Conv.CONV_RULE (Conv.REWR_CONV reverse),
       Library.specialised_law trans, Library.specialised_law antisym)
    val orders =
      [laws (intSyntax.leq_tm, intSyntax.geq_tm, integerTheory.int_ge,
         integerTheory.INT_LE_TRANS, integerTheory.INT_LE_ANTISYM),
       laws (realSyntax.leq_tm, realSyntax.geq_tm, realTheory.real_ge,
         realTheory.REAL_LE_TRANS, realTheory.REAL_LE_ANTISYM),
       laws (numSyntax.leq_tm, numSyntax.geq_tm, arithmeticTheory.GREATER_EQ,
         arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.LE_ANTISYM)]
    fun edge th =
      case boolSyntax.strip_comb (Thm.concl th) of
        (head, [a, b]) =>
          Portable.first_opt (fn _ => fn (le, ge, reverse, trans, antisym) =>
            if Term.same_const head le then SOME (a, b, th, trans, antisym)
            else if Term.same_const head ge then
              SOME (b, a, reverse th, trans, antisym)
            else NONE) orders
      | _ => NONE
  in
    fun order_equalities premises =
      let
        fun partition (th, (constraints, rest)) =
          case edge th of SOME e => (e :: constraints, rest)
          | NONE => (constraints, th :: rest)
        val (constraints, rest) = List.foldr partition ([], []) premises
      in
        if List.null constraints then
          {equalities = [], remaining = premises, preserves_orders = true}
        else
          let
            val order = SmtSkeletonProve.new_semantic_order ()
            val ids = ref (Redblackmap.mkDict order)
            val next = ref 0
            fun get t graph =
              case Redblackmap.peek (!ids, t) of
                SOME i => (i, graph)
              | NONE =>
                  let val i = !next in
                    next := i + 1;
                    ids := Redblackmap.insert (!ids, t, i);
                    (i, Int_Graph.new_node (i, t) graph)
                  end
            val pair_order = Lib.pair_compare (Int.compare, Int.compare)
            fun insert ((a, b, th, trans, antisym), (graph, edges)) =
              let
                val (i, graph) = get a graph
                val (j, graph) = get b graph
              in
                (Int_Graph.add_edge (i, j) graph,
                 Redblackmap.insert (edges, (i, j), (th, trans, antisym)))
              end
            val (graph, edges) = List.foldl insert
              (Int_Graph.empty, Redblackmap.mkDict pair_order) constraints
            fun term i = Int_Graph.get_node graph i
            fun relation i j = Redblackmap.find (edges, (i, j))
            fun component [] = []
              | component [_] = []
              | component (root :: rest) =
                  let
                    val members = HOLset.fromList Int.compare (root :: rest)
                    fun paths reverse =
                      let
                        val seen = ref
                          (HOLset.add (HOLset.empty Int.compare, root))
                        val proofs = ref (Redblackmap.mkDict Int.compare)
                        fun visits [] = ()
                          | visits ((i, proof) :: tail) =
                              let
                                fun step (j, pending) =
                                  if HOLset.member (!seen, j) orelse
                                     not (HOLset.member (members, j)) then
                                    pending
                                  else
                                    let
                                      val (edge, trans, antisym) =
                                        if reverse then relation j i
                                        else relation i j
                                      val th = case proof of NONE => edge
                                        | SOME prior =>
                                            let
                                              val (l, r, a, b) = if reverse
                                                then (j, root, edge, prior)
                                                else (root, j, prior, edge)
                                            in SmtReplayTermBridge.match_mp
                                              (Library.law_specl trans
                                                [term l, term i, term r])
                                              (Thm.CONJ a b) end
                                    in
                                      seen := HOLset.add (!seen, j);
                                      proofs := Redblackmap.insert (!proofs, j,
                                        (th, antisym));
                                      (j, SOME th) :: pending
                                    end
                                val neighbours = if reverse then
                                  Int_Graph.immediate_preds graph i
                                  else Int_Graph.immediate_succs graph i
                              in visits (List.foldl step tail neighbours) end
                        val () = visits [(root, NONE)]
                      in !proofs end
                    val from = paths false
                    val towards = paths true
                    fun equality i =
                      let
                        val (forward, antisym) = Redblackmap.find (from, i)
                        val (backward, _) = Redblackmap.find (towards, i)
                      in
                        SmtReplayTermBridge.match_eq_mp
                          (Library.law_specl antisym [term root, term i])
                          (Thm.CONJ forward backward)
                      end
                  in List.map equality rest end
            val components = Int_Graph.strong_conn graph
            val equalities = List.concat (List.map component components)
            val roots = Array.tabulate (!next, Lib.I)
            fun record [] = ()
              | record (root :: members) =
                  List.app (fn i => Array.update (roots, i, root)) members
            val () = List.app record components
            fun root t = Array.sub (roots, Redblackmap.find (!ids, t))
            val preserves_orders =
              List.all (fn (a, b, _, _, _) => root a = root b) constraints
          in
            {equalities = equalities, remaining = rest,
             preserves_orders = preserves_orders}
          end
      end
  end

  (* Instantiating both sides together keeps the first shared operand out
     of the binder that a second specialization would have to reopen. *)
  val implication_antisym = Drule.PART_MATCH (#1 o boolSyntax.dest_imp)
    boolTheory.IMP_ANTISYM_AX

  (* An equivalence can use a checked whole-goal proof. Otherwise prove
     the two implications in order, up to the first decline. *)
  fun by_directions whole prover t =
    if boolSyntax.is_eq t andalso
       Term.type_of (boolSyntax.lhs t) = Type.bool then
      case whole t of
        SOME proof => proof
      | NONE =>
          let
            val (l, r) = boolSyntax.dest_eq t
            val forward = boolSyntax.mk_imp (l, r)
            val left = exact_conclusion forward (prover forward)
            val backward = boolSyntax.mk_imp (r, l)
            val right = exact_conclusion backward (prover backward)
          in
            exact_conclusion t (Thm.MP (Thm.MP (implication_antisym forward)
              left) right)
          end
    else prover t

  exception Counterexample

  fun check_at_points t =
    if profile "arith(points)" false_at_a_point t then
      raise Counterexample
    else ()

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

  val has_int_product = SmtResource.exists_dag (fn t =>
    intSyntax.is_mult t andalso
    let val (a, b) = intSyntax.dest_mult t in
      not (intSyntax.is_int_literal a orelse intSyntax.is_int_literal b)
    end)

  fun has_euclidean_divisor admits = SmtResource.exists_dag (fn tm =>
    SmtReplayCanon.is_euclidean_application tm andalso admits (Term.rand tm))

  val has_symbolic_divisor =
    has_euclidean_divisor (not o intSyntax.is_int_literal)
  val has_literal_divisor = has_euclidean_divisor intSyntax.is_int_literal

  (* Estimated duplication steers shared goals toward compact projection
     and decides when to try the native linear and nonlinear routes. *)
  val sharing_cost_threshold = 1000

  fun expensive_sharing t =
    SmtResource.term_nodes_up_to sharing_cost_threshold t >
      sharing_cost_threshold andalso
    let val {tree_nodes, dag_nodes} = SmtResource.term_measure t in
      tree_nodes - dag_nodes > sharing_cost_threshold
    end

  fun nonlinear_rungs target (plan : SmtNonlinearProve.plan) native =
    let
      val {euclidean, bounded, prove, ...} = plan
      val trial = SmtResource.max_split_query_time
      fun refuter budget =
        let val time =
          if euclidean () then SmtResource.base_step_time "Arithmetic"
          else trial
        in
          SmtResource.limited_rung time (profile "arith(nonlinear)" prove)
            () budget
        end
      fun sos budget =
        if Library.contains_nonpolynomial_arithmetic target then
          raise ERR "prove" "SOS does not apply"
        else
          let
            fun admitted () =
              if bounded () then raise ERR "prove" "SOS does not apply"
              else profile "arith(7)(nla)" (native Library.nla_prove) ()
          in SmtResource.limited_rung trial admitted () budget end
    in {refuter = refuter, sos = sos}
    end

  (* Integer equalities can contribute to the ring certificate in any
     Boolean position. The ring tactic decides which forms it can prove. *)
  val has_integer_equation = SmtResource.exists_dag (fn tm =>
    boolSyntax.is_eq tm andalso
    Term.type_of (boolSyntax.lhs tm) = intSyntax.int_ty)

  fun integer_ring target =
    if has_integer_equation target then Library.int_ring_prove target
    else raise ERR "integer_ring" "no integer equality"

  fun compact_arithmetic_goal expensive target =
    let
      fun compact_polynomial goal =
        if SmtReplayCanon.shared goal then
          Lib.total SmtReplayCanon.shared_polynomial_form goal
        else NONE
    in
      case if boolSyntax.is_imp_only target andalso expensive () then
             SmtNonlinearProve.project_implications target
           else NONE of
        NONE => compact_polynomial target
      | SOME (goal, restore) =>
          (* Projecting premises can leave a shared polynomial conclusion. *)
          (case compact_polynomial goal of
             NONE => SOME (goal, restore)
           | SOME (compact, transport) => SOME (compact, restore o transport))
    end

  fun on_compact_arithmetic prove target =
    case compact_arithmetic_goal (fn () => expensive_sharing target) target of
      SOME (goal, restore) =>
        exact_conclusion target (restore (prove goal))
    | NONE => prove target

  (* The shape determines the order of the applicable methods. A timed
     search resumes only if the other methods decline. *)
  fun arithmetic_search normalized (plan : SmtNonlinearProve.plan) t =
    let
      val {euclidean, nested, mixed, project, ...} = plan
      val nonlinear = Library.is_nonlinear t
      val conditions = Susp.delay (fn () => SmtResource.exists_dag
        boolSyntax.is_cond t)
      val trial = SmtResource.max_split_query_time
      (* Give the preliminary tests on products one CPU clock tick. The
         ladder can retry either one after the other methods have declined. *)
      val brief = if nonlinear then Time.fromReal SmtThreadClock.tick
                  else trial
      val shared = Susp.delay (fn () => expensive_sharing t)
      val compact = Susp.delay
        (fn () => compact_arithmetic_goal (fn () => Susp.force shared) t)
      val native_goal = Susp.delay (fn () =>
        let val (target, restore) = project () in
          case if not (mixed ()) andalso Portable.pointer_eq (t, target) then
                 Susp.force compact
               else NONE of
            NONE => (target, restore)
          | SOME (goal, transport) =>
              (goal, restore o exact_conclusion target o transport)
        end)
      fun native method () =
        let val (goal, restore) = Susp.force native_goal
        in restore (method goal) end
      val {refuter, sos} = nonlinear_rungs t plan native
      val simplify_first = nonlinear andalso not (euclidean ()) andalso
        not (Susp.force conditions)
      fun plain_linear () = native linear_rungs ()
      fun limited time name method =
        SmtResource.limited_rung time (profile name (native method)) ()
      fun linear budget = SmtResource.limited_rung trial
        (native (if simplify_first then
           profile "arith(4)(linear)" arith_prove_linear else linear_rungs))
        () budget
      fun preliminary budget =
        if simplify_first then
          limited brief "arith(3)(srw-normalize)" arith_prove_after_simp budget
        else limited brief "arith(linear-opaque)" linear_decision budget
      fun on_shape time admits name method budget =
        if admits t then limited time name method budget
        else raise ERR "prove" "arithmetic method does not apply"
      val product = on_shape brief has_int_product
        "arith(5)(integer-product-bounds)" int_product_prove
      val real_factor = on_shape brief Library.term_contains_real_ty
        "arith(6)(real-zero-factor)" real_zero_factor_clause_prove
      val products = if nonlinear then [product, real_factor] else []
      val last = if nonlinear then [sos] else []
      val staged = nonlinear orelse
        (euclidean () andalso has_symbolic_divisor t)
      fun refute_first_literal () =
        (* After a decline there is only one method left. If the refuter
           exhausted its trial, retain the budgeted linear trial and retries. *)
        case (refuter SmtResource.Budgeted
              handle Feedback.HOL_ERR _ => SOME (plain_linear ())) of
          SOME proof => proof
        | NONE => SmtResource.budget_ladder
            (fn SmtResource.Budgeted => NONE | budget => refuter budget)
            [linear]
      val (first, early, later) =
        if staged then
          if nonlinear andalso
             Library.is_nonlinear (#2 (boolSyntax.strip_imp_only t)) andalso
             not (Susp.force conditions) then
            (preliminary, products, linear :: last)
          else (preliminary, [], linear :: (products @ last))
        else (linear, [], [])
    in
      if mixed () then
        SmtResource.budget_ladder refuter
          (SmtResource.limited_rung trial (native integer_ring) () ::
           limited trial "arith(total-and-casts)" normalized ::
           first :: (early @ later))
      else if ((nonlinear orelse euclidean ()) andalso Susp.force shared)
         orelse nested () then
        (* Shared refutation reads the original facts directly. Run it before
           the normalization of large DAGs or nested division operands. *)
        if not staged andalso euclidean () then refute_first_literal ()
        else SmtResource.budget_ladder refuter (first :: (early @ later))
      else if staged then
        SmtResource.budget_ladder first (early @ refuter :: later)
      else if euclidean () then
        (* Use the enclosing budget for the linear decision on literal
           divisors. Refute only after that decision declines. *)
        SmtResource.budget_ladder (fn _ => SOME (plain_linear ())) [refuter]
      else plain_linear ()
    end

  (* Keep a power opaque on the first pass when its degree alone would
     exceed the normalizer's node budget.  If treating it as an arbitrary
     value does not suffice, the original goal gets the full ladder. *)
  fun search_using method t =
    let
      val budget = Arbnum.fromInt ground_subterm_eval_max_nodes
      val powers = ref []
      fun collect tm =
        if Term.is_comb tm andalso Term.is_comb (Term.rator tm) then
          let val head = Term.rator (Term.rator tm) in
            if Term.same_const head intSyntax.exp_tm orelse
               Term.same_const head realSyntax.exp_tm orelse
               Term.same_const head numSyntax.exp_tm then
              (case Lib.total numSyntax.dest_numeral (Term.rand tm) of
                 SOME n => if Arbnum.> (n, budget) then powers := tm :: !powers
                           else ()
               | NONE => ())
            else ()
          end
        else ()
      val () = SmtResource.app_dag collect t
    in
      case !powers of
        [] => method t
      | atoms => (Library.prove_abstracting_atoms method atoms t
          handle Feedback.HOL_ERR _ => method t)
    end

  fun literal_equivalence (plan : SmtNonlinearProve.plan) t =
    (if #euclidean plan () andalso not (#nested plan ()) andalso
        not (expensive_sharing t) andalso not (Library.is_nonlinear t) andalso
        not (has_symbolic_divisor t) then
       SOME (profile "arith(linear-equivalence)" (search_using linear_rungs) t)
     else NONE)
    handle Feedback.HOL_ERR _ => NONE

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
       realSyntax.div_tm, SmtReplayCanon.ediv_tm, SmtReplayCanon.emod_tm,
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
    fun is_literal t = Option.isSome (literal t) orelse
      (Term.type_of t = realSyntax.real_ty andalso SmtReplayCanon.is_literal t)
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

  (* Try the checked equality shortcut, then the two exact cancellation
     instances. The equality bridge retains both supplied endpoints. *)
  fun direct t =
    let val (l, r) = boolSyntax.dest_eq t in
      if Portable.pointer_eq (l, r) then Thm.REFL l
      else SmtReplayTermBridge.nodewise_equality l r
    end
    handle Feedback.HOL_ERR _ =>
      (profile "arith(1)(rdiv-intro-cancel)"
         rdiv_intro_cancel t
       handle Feedback.HOL_ERR _ =>
         profile "arith(2)(rdiv-cancel)"
           rdiv_cancel t)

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
    val cast_order = Conv.REWR_CONV HolSmtTheory.real_of_int_ge_floor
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
      let
        val quotient = ref false
        val integrality = ref false
        fun structural_operator term =
          if Term.same_const term SmtReplayCanon.smt_ediv_total_tm then
            (quotient := true; false)
          else if Term.same_const term is_int then (integrality := true; false)
          else List.exists (Term.same_const term)
            [cast, floor, SmtReplayCanon.smt_emod_total_tm]
        val needs_structure = SmtResource.exists_dag structural_operator t
        val _ = needs_structure orelse !quotient orelse
          raise ERR "normalise_arithmetic" "no mixed casts or total division"
        fun structural_normal_form () =
          let
            val reduce_mod = Susp.delay modular_normalization
            fun node term =
              case if SmtReplayCanon.is_total_application term andalso
                      Term.same_const (Term.rator (Term.rator term))
                        SmtReplayCanon.smt_emod_total_tm
                   then Susp.force reduce_mod term
                   else NONE of
                SOME theorem => SOME theorem
              | NONE => SOME (cast_rewrite term)
                  handle Feedback.HOL_ERR _ => NONE | Conv.UNCHANGED => NONE
          in
            case SmtReplayCanon.rewrite_shared {whole = Lib.K NONE,
                                                 node = node} t of
              SOME theorem => theorem
            | NONE => Thm.REFL t
          end
        val structural = if needs_structure orelse !integrality then
            structural_normal_form ()
          else Thm.REFL t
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

  fun normalized_prove t =
    let
      val equality = normalise_arithmetic t
      val target = boolSyntax.rhs (Thm.concl equality)
      val theorem =
        if Term.aconv target boolSyntax.T then boolTheory.TRUTH
        else on_compact_arithmetic integer_ring target
          handle Feedback.HOL_ERR _ => linear_rungs target
    in Thm.EQ_MP (Thm.SYM equality) theorem end

  fun search (plan : SmtNonlinearProve.plan) t =
    let
      fun search_target target = arithmetic_search normalized_prove
        (if Portable.pointer_eq (target, t) then plan
         else SmtNonlinearProve.plan target) target
    in
      search_using search_target t
    end

  (* A case is simplified once per shared node.  The equation is later
     used to transport the proof of the residual goal and its hypotheses. *)
  val bool_simplify = Conv.REPEATC (Rewrite.REWRITES_CONV Rewrite.bool_rewrites)

  fun simplify_case atom value t =
    let
      val assumed = Thm.ASSUME (boolSyntax.mk_eq (atom, value))
      val free = Susp.delay (fn () => SmtReplayImport.free_variables_dag atom)
      val order = SmtSkeletonProve.new_semantic_order ()
      fun whole s =
        if order (s, atom) = EQUAL then SOME (SOME
          (SmtReplayTermBridge.exact_left s assumed))
        else if Term.is_abs s then
          let val _ = SmtResource.term_children s in
            if HOLset.member (Susp.force free, #1 (Term.dest_abs s))
            then SOME NONE else NONE
          end
        else NONE
      fun node s = SOME (bool_simplify s) handle Conv.UNCHANGED => NONE
    in
      SmtReplayCanon.new_shared_rewriter SmtReplayTermBridge.exact_left
      {whole = whole, node = node} t
    end

  fun split_conditional_guard solve guard target =
    let
      fun branch truth intro prop =
        let
          val assumption = Thm.ASSUME prop
          val equality =
            case simplify_case guard truth target of
              SOME equality => Drule.PROVE_HYP (intro assumption) equality
            | NONE => raise ERR "conditional_prove"
                "guard substitution made no progress"
          val residue = boolSyntax.rhs (Thm.concl equality)
        in Thm.EQ_MP (Thm.SYM equality) (solve assumption residue) end
    in
      Thm.DISJ_CASES (Thm.SPEC guard boolTheory.EXCLUDED_MIDDLE)
        (branch boolSyntax.T Drule.EQT_INTRO guard)
        (branch boolSyntax.F Drule.EQF_INTRO (boolSyntax.mk_neg guard))
    end

  (* An integer equation can transport a relation between equal
     polynomials. Ring reasoning uses it on the opaque projection. *)
  fun conditional_polynomial_decision target =
    integer_ring target
    handle Feedback.HOL_ERR _ => linear_decision target

  (* The refuter uses a linear certificate across all real branch bounds. *)
  fun conditional_bounds_decision t =
    if Library.term_contains_real_ty t then
      (SmtNonlinearProve.prove t
       handle Feedback.HOL_ERR _ => linear_decision t)
    else linear_decision t

  (* Arithmetic samples leave opaque applications unevaluated. A checked
     zero instance can still refute a small goal if simplification erases
     those applications or identifies their arguments. *)
  val simplify_zero_instance = simpLib.SIMP_CONV boolSimps.bool_ss
    [integerTheory.INT_LT, integerTheory.INT_LE, integerTheory.INT_GT,
     integerTheory.INT_GE, integerTheory.NUM_OF_INT,
     prim_recTheory.NOT_LESS_0, arithmeticTheory.ZERO_LESS_EQ,
     arithmeticTheory.ADD_CLAUSES]

  fun false_at_zero target =
    let
      fun replacement v =
        let
          val ty = Term.type_of v
          val value =
            if ty = intSyntax.int_ty then SOME intSyntax.zero_tm
            else if ty = numSyntax.num then SOME numSyntax.zero_tm
            else if ty = realSyntax.real_ty then SOME realSyntax.zero_tm
            else if ty = Type.bool then SOME boolSyntax.F else NONE
        in Option.map (fn residue => {redex = v, residue = residue}) value end
      val variables = HOLset.listItems
        (SmtReplayImport.free_variables_dag target)
      val instance = Term.subst (List.mapPartial replacement variables) target
      val eq = simplify_zero_instance instance
    in Term.term_eq (boolSyntax.rhs (Thm.concl eq)) boolSyntax.F end
    handle Conv.UNCHANGED => false
         | error as Feedback.HOL_ERR detail =>
             if SmtResource.is_limit detail then raise error else false

  (* The arithmetic collector stops at the outer numeric conditional.
     Inspect its guard and both branches in one shared walk. *)
  fun nested_conditional atom =
    Library.exists_shared_subterm (fn term =>
      not (Portable.pointer_eq (term, atom)) andalso
      Term.is_comb term andalso boolSyntax.is_cond term) atom

  fun decide method t =
    let
      val point_check = Susp.delay (fn () => check_at_points t)
      fun check_points () = Susp.force point_check
      fun ordinary () =
        let
          val plan = SmtNonlinearProve.plan t
          fun normalized () =
            profile "arith(total-and-casts)" normalized_prove t
          fun prove target =
            method (if Portable.pointer_eq (target, t) then plan
                    else SmtNonlinearProve.plan target) target
          fun checked () =
            (check_points ();
             by_directions (literal_equivalence plan) prove t)
        in
          if #mixed plan () then (check_points (); method plan t)
          else if SmtReplayCanon.shared t then
            checked () handle Feedback.HOL_ERR _ => normalized ()
          else normalized () handle Feedback.HOL_ERR _ => checked ()
        end
      fun abstract atoms =
        profile "arith(abstract-conditionals)"
          (Library.arith_prove_abstracted_conditionals
            (on_compact_arithmetic conditional_polynomial_decision)
            (on_compact_arithmetic conditional_bounds_decision)
            atoms) t
      fun guard conditional =
        let val (condition, _, _) = boolSyntax.dest_cond conditional in
          if boolSyntax.is_neg condition
          then boolSyntax.dest_neg condition else condition
        end
      fun split atom rest =
        let
          val pivot = guard atom
          val order = SmtSkeletonProve.new_semantic_order ()
          fun same_guard conditional = order (pivot, guard conditional) = EQUAL
          fun assume fact residue =
            Thm.MP (decide method
              (boolSyntax.mk_imp (Thm.concl fact, residue))) fact
          fun prove goal =
            if Portable.pointer_eq (goal, t) orelse
               List.exists same_guard (Library.arith_conditional_atoms goal)
            then split_conditional_guard assume pivot goal
            (* Normalization can cancel all uses of the guard. *)
            else decide method goal
        in
          if List.all same_guard rest then
            profile "arith(common-conditional-guard)"
              (on_compact_arithmetic prove) t
          else raise ERR "prove" "conditionals have distinct guards"
        end
      fun exposes condition target =
        Term.aconv condition target orelse
        (case SmtSkeletonProve.skeleton_children target of
           SOME children => List.exists (exposes condition) children
         | NONE => false)
      fun schedule [] = ordinary ()
        | schedule (atoms as atom :: rest) =
            if List.null rest andalso not (expensive_sharing t) andalso
               not (nested_conditional atom) then
              let
                val small = Library.small_arithmetic_target t
                val () = check_points ()
              in
                if small andalso false_at_zero t then raise Counterexample
                (* An exposed guard can settle the same case in the outer
                   proposition and in its arithmetic conditional. *)
                else if small andalso exposes (guard atom) t then
                  (split atom rest handle Feedback.HOL_ERR _ =>
                    (abstract atoms handle Feedback.HOL_ERR _ => ordinary ()))
                else
                  (abstract atoms handle Feedback.HOL_ERR _ =>
                    (ordinary () handle Feedback.HOL_ERR _ => split atom rest))
              end
            else
              (abstract atoms handle Feedback.HOL_ERR _ =>
                (split atom rest handle Feedback.HOL_ERR _ => ordinary ()))
    in
      direct t handle Feedback.HOL_ERR _ =>
        if Library.contains_conditional t then
          schedule (Library.arith_conditional_atoms t)
        else ordinary ()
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
                  [] => decide search t
                | atom :: _ => (check_at_points t; split t atom)
            in proved := Redblackmap.insert (!proved, t, theorem); theorem end
      and split t atom =
        let
          fun branch value =
            case simplify_case atom value t of
              SOME equation => Thm.EQ_MP (Thm.SYM equation)
                (solve (boolSyntax.rhs (Thm.concl equation)))
            | NONE => decide search t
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
      val keep_flags = List.map has_arithmetic premises
      fun kept items = List.mapPartial (fn (keep, item) =>
        if keep then SOME item else NONE) (ListPair.zip (keep_flags, items))
      val keep = kept premises
    in
      if List.length keep = List.length premises orelse
         (List.null keep andalso not (has_arithmetic target)) then NONE
      else
        let
          val stronger = prove (boolSyntax.list_mk_imp (keep, target))
          val (facts, close) = SmtNonlinearProve.implication_premises t
        in
          SOME (close (Drule.LIST_MP (kept facts) stronger))
        end
    end
    handle Feedback.HOL_ERR _ => NONE | Counterexample => NONE

  fun reject_quantifiers _ =
    raise ERR "prove" "nested quantifier in arithmetic goal"

  fun with_prepared quantified method t =
    let
      val (variables, body) = Library.strip_arithmetic_foralls t
      val theorem =
        if Library.has_quantifier body then quantified body
        else
          case SmtReplayCanon.normalize_literal_rdiv body of
            NONE => method body
          | SOME equation => Thm.EQ_MP (Thm.SYM equation)
              (method (boolSyntax.rhs (Thm.concl equation)))
    in
      exact_conclusion t (Thm.GENL variables theorem)
    end

  fun is_quantifier t =
    boolSyntax.is_forall t orelse boolSyntax.is_exists t

  (* A linear application exposes only its actual operands. Opaque numeric
     values and propositions can stand for variables of their own type. *)
  fun linear_shell t =
    if is_connective t orelse (boolSyntax.is_eq t andalso is_atom t) then
      SOME (boolSyntax.strip_comb t)
    else
      case reading t of
        Decides => SOME (boolSyntax.strip_comb t)
      | _ => NONE

  fun linear_leaf t =
    Term.is_var t orelse Library.is_numeric_literal t orelse
    (Term.type_of t = realSyntax.real_ty andalso SmtReplayCanon.is_literal t)

  (* Relate integer and real comparisons before abstracting casts.
     Pushing casts through arithmetic makes equivalent operands share one
     real atom for the linear decision. Lift each relation at the root
     of its node so shared operands are normalized once. *)
  val cast_arithmetic_canon_conv = SmtReplayCanon.compose
    [SmtReplayCanon.cpc_term_canon_conv,
     SmtReplayCanon.dag_rewrite_conv (Conv.FIRST_CONV
       (List.map (Conv.REWR_CONV o Conv.GSYM)
         SmtReplayCanon.cast_comparisons)),
     SmtReplayCanon.cpc_term_canon_conv]

  fun prove_cast_linear target =
    let
      val normalization = cast_arithmetic_canon_conv target
      val normalized = boolSyntax.rhs (Thm.concl normalization)
      val seen = SmtReplayCanon.new_pointer_table ()
      val order = SmtSkeletonProve.new_semantic_order ()
      fun collect under tm atoms =
        if not (SmtPointerTable.mark seen tm) then atoms
        else if intrealSyntax.is_real_of_int tm then HOLset.add (atoms, tm)
        else if Term.is_comb tm then
          let val (operator, operand) = Term.dest_comb tm in
            collect under operand (collect under operator atoms)
          end
        else if Term.is_abs tm then
          collect true (#2 (SmtResource.term_binder_under under tm)) atoms
        else atoms
      val atoms = HOLset.listItems
        (collect false normalized (HOLset.empty order))
      val theorem =
        if List.null atoms then RealField.REAL_ARITH normalized
        else
          Library.prove_abstracting_atoms RealField.REAL_ARITH atoms normalized
    in Thm.EQ_MP (Thm.SYM normalization) theorem end

  (* Abstract outside binders only. The projected theorem has no binders,
     so native instantiation never substitutes under a binding occurrence.
     Treat choices and numeric conditionals as opaque values: arithmetic
     can use the same value throughout without reasoning about its guard. *)
  fun abstract_linear_quantifiers t =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val order = SmtSkeletonProve.new_semantic_order ()
      val atoms = ref (Redblackmap.mkDict order)
      val fresh = SmtSkeletonProve.new_fresh_variable [t]
      val substitutions = ref []
      fun abstract atom =
        case Redblackmap.peek (!atoms, atom) of
          SOME variable => variable
        | NONE =>
            let val variable = fresh (Term.type_of atom) in
              atoms := Redblackmap.insert (!atoms, atom, variable);
              substitutions :=
                {redex = variable, residue = atom} :: !substitutions;
              variable
            end
      fun project term = SmtPointerTable.memo seen term (fn () =>
        if linear_leaf term then term
        else if is_quantifier term orelse
                (boolSyntax.is_cond term andalso
                 Term.type_of term <> Type.bool)
        then abstract term
        else
          case linear_shell term of
            NONE => abstract term
          | SOME (operator, operands) =>
              let val projected = List.map project operands in
                if ListPair.allEq Portable.pointer_eq (operands, projected)
                then term else Term.list_mk_comb (operator, projected)
              end)
      val projected = project t
      val () = SmtResource.admit_binder_opening projected
      val theorem =
        if SmtResource.exists_dag intrealSyntax.is_real_of_int projected then
          prove_cast_linear projected
          handle Feedback.HOL_ERR _ => linear_decision projected
        else linear_decision projected
      val () = if List.null (Thm.hyp theorem) then () else
        raise ERR "prove_quantified_linear" "open arithmetic projection"
    in SmtSkeletonProve.exact_conclusion t (Thm.INST (!substitutions) theorem)
    end

  val prove_projected_linear = abstract_linear_quantifiers

  (* Omega can eliminate genuine integer and natural quantifiers. Admit
     just the linear fragment it understands, keeping the binders intact.
     No opaque term can cross this path or be abstracted under a binder. *)
  fun eliminate_linear_quantifiers t =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val quantified = ref false
      fun discrete ty =
        ty = intSyntax.int_ty orelse ty = numSyntax.num
      fun admit under term = if SmtPointerTable.mark seen term then
        let val ty = Term.type_of term in
          if not (ty = Type.bool orelse discrete ty) then
            reject_quantifiers term
          else if is_quantifier term then
            let
              val (variable, body) =
                SmtResource.term_binder_under under (Term.rand term)
            in
              if not (discrete (Term.type_of variable)) then
                reject_quantifiers term
              else (quantified := true; admit true body)
            end
          else if linear_leaf term then ()
          else
            case linear_shell term of
              SOME (_, operands) => List.app (admit under) operands
            | NONE => reject_quantifiers term
        end
        else ()
      val () = admit false t
      val () = if !quantified then () else reject_quantifiers t
      val () = SmtResource.admit_binder_opening t
    in exact_conclusion t (intLib.ARITH_PROVE t) end

  (* An arithmetic rewrite can move terms across order predicates in a
     formula with quantified propositions. Normalize those predicates and
     use the propositional skeleton with the quantified atoms as given. *)
  fun normalize_quantified_atoms body =
    let
      fun changed t =
        let val equation = SmtReplayCanon.z3_difference_rewrite_canon_conv t
        in
          if SmtReplayCanon.equality_operands_alpha_equal (Thm.concl equation)
          then NONE else SOME equation
        end
      fun whole t =
        if is_quantifier t then SOME NONE
        else if is_connective t then NONE
        else if (SmtReplayCanon.is_order t orelse
                 SmtReplayCanon.is_dual_order t) andalso
                not (Library.has_quantifier t orelse Library.is_nonlinear t)
        then SOME (changed t)
        else SOME NONE
      fun prove target =
        case SmtReplayCanon.rewrite_shared {whole = whole, node = Lib.K NONE}
                                            target of
          NONE => reject_quantifiers target
        | SOME equation => Thm.EQ_MP (Thm.SYM equation)
            (SmtSkeletonProve.propositional_prove
              (boolSyntax.rhs (Thm.concl equation)))
    in prove body end

  fun linear_with_quantified_atoms body =
    let
      fun opaque_choice term = boolSyntax.is_select term andalso
        Library.is_number_type (Term.type_of term)
      fun prove target =
        let
          fun canonical () = normalize_quantified_atoms target
          fun project () = profile "arith(linear-quantified-atoms)"
            abstract_linear_quantifiers target
          val (first, second) =
            if SmtResource.exists_dag opaque_choice target then
              (project, canonical)
            else (canonical, project)
        in SmtResource.or_else first (fn () => SmtResource.or_else second
             (fn () => profile "arith(linear-quantifier-elimination)"
               eliminate_linear_quantifiers target)) end
    in
      SmtResource.with_cpu_time SmtResource.max_split_query_time
        (fn _ => raise ERR "prove" "quantified linear decision timed out")
        prove body
    end

  val prove_quantified_linear =
    with_prepared linear_with_quantified_atoms reject_quantifiers

  (* A polynomial equality can use the same scalar value on both sides
     without deciding the subterm that supplies it. Avoid canonicalizing
     such a subterm before the ring decision. *)
  fun prove_polynomial_projection target =
    let
      val (left, right) = boolSyntax.dest_eq target
      fun polynomial term = SmtReplayCanon.is_arithmetic term orelse
                            intrealSyntax.is_real_of_int term
      val _ = polynomial left orelse polynomial right orelse
        raise ERR "prove_polynomial_projection" "no polynomial operator"
      val fresh = SmtSkeletonProve.new_fresh_variable [target]
      val order = SmtSkeletonProve.new_semantic_order ()
      fun project terms =
        let
          val memo = SmtReplayCanon.new_pointer_table ()
          val atoms = ref (Redblackmap.mkDict order)
          val instances = ref []
          fun name term =
            case Redblackmap.peek (!atoms, term) of
              SOME variable => variable
            | NONE =>
                let val variable = fresh (Term.type_of term) in
                  atoms := Redblackmap.insert (!atoms, term, variable);
                  instances := {redex = variable, residue = term} :: !instances;
                  variable
                end
          fun visit term = SmtPointerTable.memo memo term (fn () =>
            if polynomial term then
              let
                val (operator, operands) = boolSyntax.strip_comb term
                val projected = List.map visit operands
              in
                if ListPair.allEq Portable.pointer_eq (operands, projected)
                then term else Term.list_mk_comb (operator, projected)
              end
            else if Term.is_var term orelse SmtReplayCanon.is_literal term
            then term else name term)
        in (List.map visit terms, !instances) end
      fun solve [left, right] = SmtReplayCanon.prove_polynomial_equality
            (boolSyntax.mk_eq (left, right))
        | solve _ = raise ERR "prove_polynomial_projection" "expected equality"
      val (projected, instances) = project [left, right]
      val _ = not (null instances) orelse
        raise ERR "prove_polynomial_projection" "no opaque arithmetic value"
      fun shared terms = List.exists
        (SmtReplayCanon.shared_skeleton polynomial) terms
      (* Instantiate only compact node equations. Restoring a theorem of
         the whole projected DAG by native INST would walk its tree. *)
      fun normalize_scalar term =
        case project [term] of
          ([scalar], assignments) =>
            let
              val _ = not (shared [scalar]) orelse
                raise ERR "prove_polynomial_projection" "scalar form is shared"
              val normal = SmtReplayCanon.normalize_polynomial
                (SmtReplayCanon.polynomial_conv (Term.type_of term)) scalar
            in SmtReplayTermBridge.exact_left term (Thm.INST assignments normal)
            end
        | _ => raise ERR "prove_polynomial_projection" "expected scalar"
      fun shared_proof () =
        let
          val conversion = SmtReplayCanon.shared_polynomial_conv polynomial
            normalize_scalar (fn normalize => fn term =>
              if SmtReplayCanon.proposition term then
                SmtReplayCanon.operand_congruence normalize term
              else NONE) target
          val bridge = case conversion of SOME theorem => theorem
            | NONE => raise ERR "prove_polynomial_projection"
                "shared form made no progress"
          val (normalized_left, normalized_right) =
            boolSyntax.dest_eq (boolSyntax.rhs (Thm.concl bridge))
          val (normalized, restore) = project [normalized_left, normalized_right]
          val _ = not (shared normalized) orelse
            raise ERR "prove_polynomial_projection" "normalized form is shared"
        in
          SmtReplayTermBridge.match_eq_mp (Thm.SYM bridge)
            (Thm.INST restore (solve normalized))
        end
    in
      if shared projected then shared_proof ()
      else SmtReplayTermBridge.align_conclusion target
        (Thm.INST instances (solve projected))
    end

  (* An integer cast cannot equal a nonintegral real literal, independent
     of the integer operand. Evaluate the integrality test on the literal
     before any attempt to normalize the opaque operand. *)
  fun prove_nonintegral_cast target =
    let
      val (premises, conclusion) = boolSyntax.strip_imp_only target
      val (equality, restore) =
        if boolSyntax.is_neg conclusion then
          (boolSyntax.dest_neg conclusion, Lib.I)
        else
          let val (left, right) = boolSyntax.dest_eq conclusion in
            if Term.aconv right boolSyntax.F then (left, Drule.EQF_INTRO)
            else if Term.aconv left boolSyntax.F then
              (right, Thm.SYM o Drule.EQF_INTRO)
            else raise ERR "prove_nonintegral_cast" "not a disequality"
          end
      val (left, right) = boolSyntax.dest_eq equality
      val (literal, assumed) =
        if intrealSyntax.is_real_of_int left then (right, Thm.ASSUME equality)
        else if intrealSyntax.is_real_of_int right then
          (left, Thm.SYM (Thm.ASSUME equality))
        else raise ERR "prove_nonintegral_cast" "no integer cast"
      val _ = SmtReplayCanon.is_literal literal orelse
        raise ERR "prove_nonintegral_cast" "no real literal"
      val integrality = Thm.CONJUNCT2 (Conv.CONV_RULE
        (Conv.REWR_CONV HolSmtTheory.real_of_int_eq_floor) assumed)
      val test = Conv.CONV_RULE
        (Conv.REWR_CONV intrealTheory.is_int_def) integrality
      val contradiction = Conv.CONV_RULE SmtReplayCanon.ground_evaluate_conv test
      val theorem = restore (Thm.NOT_INTRO (Thm.DISCH equality contradiction))
    in List.foldr (fn (premise, proof) => Thm.DISCH premise proof)
         theorem premises end

  (* A timed or resource-limited whole-goal attempt can be resumed if
     ordinary arithmetic declines. A rejected proof has no retry. *)
  fun compact_linear_rung limit primary target budget =
    case SmtResource.limited_rung limit
           (fn () => SmtResource.budget_rung (fn () => primary target)
             budget) () budget of
      SOME NONE =>
        (SmtResource.step_breached ();
         SmtResource.budget_breached ();
         NONE)
    | result => Option.join result

  fun compact_linear_method target =
    let
      val (premises, conclusion) = boolSyntax.strip_imp_only target
      val brief = Time.fromReal (3.0 * SmtThreadClock.tick)
      fun arithmetic_literal term =
        is_atom (if boolSyntax.is_neg term then boolSyntax.dest_neg term
                 else term)
      fun arithmetic_equivalence term =
        case Lib.total boolSyntax.dest_eq term of
          SOME (left, right) =>
            if Term.type_of left = Type.bool andalso
               arithmetic_literal left andalso arithmetic_literal right
            then SOME (left, right) else NONE
        | NONE => NONE
      fun opaque operand =
        reading operand = Partly orelse boolSyntax.is_select operand
      fun project () =
        SOME (brief, profile "arith(linear-relation-projection)"
          prove_projected_linear)
      fun supported (left, right) =
        let
          val facts = List.foldl (fn (premise, known) =>
            HOLset.union (known, SmtReplayImport.free_variables_dag premise))
            Term.empty_tmset premises
          fun support term =
            HOLset.union (facts, SmtReplayImport.free_variables_dag term)
        in HOLset.equal (support left, support right) end
      fun raw goal =
        Library.arith_prove_raw_using Library.int_ring_prove
          (fn _ => raise ERR "prove" "nonlinear compact relation") goal
      fun whole sides =
        if not (Option.isSome (SmtReplayImport.bounded_raw_size
            arith_split_max_target_nodes target)) then NONE
        (* Repeated nonlinear operands can still support a linear proof
           after projection. Leave nonlinear search to ordinary arithmetic. *)
        else if Library.is_nonlinear target then project ()
        (* Try the existing whole-goal literal decision before entering
           arithmetic conditional abstraction. *)
        else if has_literal_divisor target andalso
                not (has_symbolic_divisor target) then
          let
            fun literal goal =
              case literal_equivalence (SmtNonlinearProve.plan goal) goal of
                SOME theorem => theorem
              | NONE => raise ERR "prove" "literal equivalence declined"
          in
            if List.null premises then SOME (Time.+ (brief, brief), literal)
            else NONE
          end
        else
          let
            val supplied = List.exists arithmetic_literal premises
          in
            (* The ordinary real methods simplify supplied arithmetic
               equalities and abstract numeric conditionals before decision. *)
            if supplied andalso Library.term_contains_real_ty conclusion then
              NONE
            else
              let
                val conditional = Library.contains_conditional target andalso
                  not (List.null (Library.arith_conditional_atoms target))
              in
                (* An independent conditional operand may need facts from a
                   later replay rung. Leave that target to ordinary replay. *)
                if conditional andalso not (supported sides) then NONE
                else
                  SOME (if supplied andalso conditional
                        then SmtResource.max_split_query_time else brief,
                        profile "arith(whole-linear-relation)" raw)
              end
          end
    in
      case arithmetic_equivalence conclusion of
        SOME sides => whole sides
      | NONE =>
          if (SmtReplayCanon.is_order conclusion orelse
              SmtReplayCanon.is_dual_order conclusion) andalso
             List.exists opaque (#2 (boolSyntax.strip_comb conclusion))
             andalso Library.small_arithmetic_target target
          then project () else NONE
    end

  fun prove_unquantified t =
    let
      fun with_cases plan s =
        search plan s
        handle error as Feedback.HOL_ERR _ => case_prover () error s
      val prove_cases = decide with_cases
      fun ordinary () =
        case without_boolean_premises prove_cases t of
          SOME theorem => theorem
        | NONE => prove_cases t
      (* A linear combination of facts about conditional values does not
         need to determine each guard. Keep those values as shared atoms. *)
      fun opaque target =
        let
          fun numeric_conditional term = boolSyntax.is_cond term andalso
            Library.is_number_type (Term.type_of term)
          fun children _ term =
            if numeric_conditional term then []
            else if is_connective term orelse is_atom term then
              #2 (boolSyntax.strip_comb term)
            else []
          val order = SmtSkeletonProve.new_semantic_order ()
          val atoms = ref (HOLset.empty order)
          fun collect term =
            if numeric_conditional term then atoms := HOLset.add (!atoms, term)
            else ()
          val _ = SmtResource.walk_dag children collect (Lib.K true) target
        in
          case HOLset.listItems (!atoms) of
            atoms as _ :: _ :: _ =>
              Library.prove_abstracting_atoms_with
                {native_fallback = false} linear_decision atoms target
          | _ => raise ERR "prove" "no conditional linear combination"
        end
      fun has_conditional () = Library.contains_conditional t
      val projection = SmtResource.limited_rung
        SmtResource.max_split_query_time opaque t
      fun guarded_projection budget =
        if has_conditional () then projection budget
        else raise ERR "prove" "no conditional linear combination"
      fun fallback _ = SOME (ordinary ())
    in
      case compact_linear_method t of
        SOME (limit, method) =>
          SmtResource.budget_ladder (compact_linear_rung limit method t)
            [guarded_projection, fallback]
      | NONE =>
          if has_conditional () then
            SmtResource.budget_ladder projection [fallback]
          else ordinary ()
    end
    handle Counterexample =>
      raise ERR "prove" "the goal is false for some values of its variables"

  (* Open each universal under the preceding assumptions. Reclose those
     assumptions in their original scopes and order. *)
  fun prove_guarded_foralls t =
    let
      val variables =
        Susp.delay (fn () => SmtReplayImport.free_variables_dag t)
      fun fresh ty =
        let val v = Term.genvar ty in
          if HOLset.member (Susp.force variables, v) then fresh ty else v
        end
      fun prove under premises target =
        if boolSyntax.is_imp_only target then
          let val (premise, body) = boolSyntax.dest_imp_only target
          in Thm.DISCH premise (prove under (premise :: premises) body) end
        else if boolSyntax.is_forall target then
          let
            val binder = Term.rand target
            val () = if under then ()
                     else SmtResource.admit_binder_opening binder
            val (ty, _) = Type.dom_rng (Term.type_of binder)
            val variable = fresh ty
            val body = boolSyntax.rhs (Thm.concl
              (Thm.Beta (Thm.REFL (Term.mk_comb (binder, variable)))))
          in Thm.GEN variable (prove true premises body) end
        else if under then
          let
            val premises = List.rev premises
            val implication = boolSyntax.list_mk_imp (premises, target)
            val proof = with_prepared reject_quantifiers prove_unquantified
              implication
          in Drule.LIST_MP (List.map Thm.ASSUME premises) proof end
        else reject_quantifiers target
    in exact_conclusion t (prove false [] t) end

  val total_division_definitions =
    [HolSmtTheory.smt_ediv_total_def, HolSmtTheory.smt_emod_total_def]

  val unfold_total_division = Rewrite.GEN_REWRITE_CONV Lib.I
    Rewrite.empty_rewrites total_division_definitions

  (* Simplify total operators in scope. If quantified linear normalization
     declines, the native integer decision can reason about their guards. *)
  fun prove_quantified_total t =
    if SmtResource.exists_dag SmtReplayCanon.is_total_application t then
      let
        val () = SmtResource.admit_binder_opening t
        fun prove_normalized () =
          let
            val normalization =
              simpLib.SIMP_CONV (bossLib.srw_ss ())
                               total_division_definitions t
            val target = boolSyntax.rhs (Thm.concl normalization)
            val theorem =
              if SmtReplayCanon.equality_operands_alpha_equal
                   (Thm.concl normalization) then reject_quantifiers t
              else if Term.aconv target boolSyntax.T then boolTheory.TRUTH
              else with_prepared linear_with_quantified_atoms
                prove_unquantified target
          in Thm.EQ_MP (Thm.SYM normalization) theorem end
          handle Conv.UNCHANGED => reject_quantifiers t
        fun prove_unfolded () =
          let
            fun node term =
              if SmtReplayCanon.is_total_application term then
                SOME (unfold_total_division term)
              else NONE
            val equality =
              case SmtReplayCanon.rewrite_shared {whole = Lib.K NONE,
                                                   node = node} t of
                SOME theorem => theorem
              | NONE => reject_quantifiers t
            val target = boolSyntax.rhs (Thm.concl equality)
            val () = SmtResource.admit_binder_opening target
          in Thm.EQ_MP (Thm.SYM equality) (intLib.ARITH_PROVE target) end
      in prove_normalized () handle Feedback.HOL_ERR _ => prove_unfolded () end
    else reject_quantifiers t

  fun prove_quantified t =
    linear_with_quantified_atoms t
    handle error as Feedback.HOL_ERR _ =>
      (profile "arith(guarded-foralls)" prove_guarded_foralls t
       handle Feedback.HOL_ERR _ =>
         profile "arith(quantified-total-division)" prove_quantified_total t
       handle Feedback.HOL_ERR _ => raise error)

  val prove_arithmetic = with_prepared prove_quantified prove_unquantified

  fun prove target =
    SmtResource.or_else (fn () => prove_nonintegral_cast target)
      (fn () => prove_arithmetic target)

  fun nonlinear_cases target =
    let
      val plan = SmtNonlinearProve.plan target
      fun project method () =
        let val (goal, restore) = #project plan () in restore (method goal) end
      val {refuter, sos} = nonlinear_rungs target plan project
    in SmtResource.budget_ladder refuter [sos] end

  (* Large shared polynomials go to refutation before the native methods.
     The case ladder can prove newly derived goals, but its final fallback
     on the original obligation is handled by the enclosing ladder. *)
  fun case_search target =
    let
      val plan = SmtNonlinearProve.plan target
      fun project method () =
        let val (goal, restore) = #project plan () in restore (method goal) end
      val {refuter, sos} = nonlinear_rungs target plan project
      val mixed = #mixed plan ()
      val nonlinear = Susp.delay (fn () => Library.is_nonlinear target)
    in
      if mixed orelse
         (expensive_sharing target andalso Susp.force nonlinear) then
        let
          val order = Susp.delay SmtSkeletonProve.new_semantic_order
          fun cases goal =
            let
              fun derived input =
                if Susp.force order (goal, input) = EQUAL orelse
                   Susp.force order (target, input) = EQUAL
                then raise ERR "prove_with_cases"
                  "refutation already scheduled"
                else nonlinear_cases input
              fun derived_ring input =
                if (Portable.pointer_eq (goal, input) orelse
                    Susp.force order (goal, input) = EQUAL) andalso
                   has_integer_equation goal then
                  raise ERR "prove_with_cases" "integer ring already scheduled"
                else Library.int_ring_prove input
            in
              if mixed then
                linear_rungs goal handle err as Feedback.HOL_ERR _ =>
                  if Library.contains_conditional goal then
                    Library.arith_prove_with_cases_using derived_ring
                      derived goal
                  else raise err
              else Library.arith_prove_with_cases derived goal
            end
          val trial = SmtResource.max_split_query_time
          val native = SmtResource.limited_rung trial (project cases) ()
          val ring = SmtResource.limited_rung trial
            (project integer_ring) ()
          val alternatives = (if mixed then [ring] else []) @
            (native :: (if Susp.force nonlinear then [sos] else []))
        in SmtResource.budget_ladder refuter alternatives end
      else Library.arith_prove_with_cases nonlinear_cases target
    end

  val prove_with_cases = with_prepared reject_quantifiers
    (search_using case_search)

  fun conditional_cases arithmetic target =
    let
      val _ = not (List.null (Library.arith_conditional_atoms target)) orelse
        raise ERR "conditional_prove" "no numeric conditional"
      (* Complementary spellings of a guard are one case distinction. *)
      val normal = Conv.EVERY_CONV
        [Conv.QCONV SmtReplayCanon.z3_relation_dual_conv,
         Conv.QCONV (SmtReplayCanon.dag_rewrite_conv
           SmtReplayCanon.z3_order_cond_polarity_conv)] target
      fun solve premises term =
        case Library.arith_conditional_atoms term of
          [] => Drule.LIST_MP premises
            (arithmetic
              (boolSyntax.list_mk_imp (List.map Thm.concl premises, term)))
        | conditional :: _ =>
            let val (guard, _, _) = boolSyntax.dest_cond conditional
            in split_conditional_guard (fn fact => solve (fact :: premises))
              guard term end
    in
      Thm.EQ_MP (Thm.SYM normal)
        (solve [] (boolSyntax.rhs (Thm.concl normal)))
    end

  val conditional_prove = conditional_cases prove

  val ordered_conditional_conv =
    let
      val x = Term.mk_var ("x", intSyntax.int_ty)
      val y = Term.mk_var ("y", intSyntax.int_ty)
      fun minimum_bound select bound =
        let
          val lower = Drule.SPECL [bound, x, y] integerTheory.INT_MIN_LT
          val premise = #1 (boolSyntax.dest_imp_only (Thm.concl lower))
          val impossible = select (Thm.MP lower (Thm.ASSUME premise))
          val irreflexive = Thm.SPEC bound
            (Drule.GEN_ALL integerTheory.INT_LT_REFL)
          val contradiction = Thm.MP (Thm.NOT_ELIM irreflexive) impossible
        in Drule.GEN_ALL (Thm.NOT_INTRO (Thm.DISCH premise contradiction)) end
      val rules = SmtSharedSimp.rules (simpLib.++ (boolSimps.bool_ss,
        simpLib.rewrites [Conv.GSYM integerTheory.INT_MIN,
          integerTheory.INT_LE_TOTAL, minimum_bound Thm.CONJUNCT1 x,
          minimum_bound Thm.CONJUNCT2 y]))
      fun simplify term = Option.getOpt
        (SmtSharedSimp.normal_form rules [] term, Thm.REFL term)
    in
      Conv.EVERY_CONV [Conv.QCONV SmtReplayCanon.z3_relation_dual_conv,
        Conv.QCONV (SmtReplayCanon.dag_rewrite_conv
          SmtReplayCanon.z3_order_cond_polarity_conv),
        Conv.QCONV SmtReplayCanon.polynomial_components_conv, simplify]
    end

  fun on_conditional_atoms method = with_prepared reject_quantifiers
    (fn target =>
      case Library.arith_conditional_atoms target of
        [] => raise ERR "on_conditional_atoms" "no numeric conditional"
      | atoms => method atoms target)

  (* Simple opaque values need only a brief ordinary trial. For nested
     conditionals, allow the native compact branch schedule the same
     budget as the individual shared branch rungs. *)
  fun step_conditional_rungs target =
    let
      val brief = Time.fromReal SmtThreadClock.tick
      val trial = SmtResource.max_split_query_time
      val nested = Susp.delay (fn () => Option.getOpt
        (SmtResource.optional_step_metadata
           (List.exists nested_conditional o Library.arith_conditional_atoms)
           target, false))
      fun ordinary budget = SmtResource.limited_rung
        (if Susp.force nested then trial else brief) prove target budget
      (* A false instance of the abstract bounds residue rules out that
         proof. An exact branch can still establish the source goal. *)
      fun bound_residue residue =
        (check_at_points residue; nonlinear_cases residue)
        handle Counterexample => raise ERR "conditional_bounds"
          "the bounds residue is false for some values of its variables"
    in
      {ordinary = ordinary,
       opaque = SmtResource.limited_rung trial
         (on_conditional_atoms (Library.prove_abstracting_atoms prove)) target,
       bounds = SmtResource.limited_rung trial
         (on_conditional_atoms
           (Library.arith_prove_conditional_bounds bound_residue)) target,
       split = SmtResource.limited_rung trial
         (with_prepared reject_quantifiers conditional_prove) target}
    end

  (* Collect remainders and conditional magnitudes in the conclusion.
     The operands of Euclidean operations are opaque: their subterms
     do not contribute additional bounds to the surrounding clause. *)
  fun remainder_bounds target =
    let
      val (_, conclusion) = boolSyntax.strip_imp_only target
      val seen = SmtReplayCanon.new_pointer_table ()
      val magnitudes = ref Term.empty_tmset
      val operands = ref []
      val mixed = ref false
      fun remember divisor =
        magnitudes := HOLset.add (!magnitudes, divisor)
      fun visit term =
        if not (SmtPointerTable.mark seen term) then ()
        else case SmtReplayCanon.dest_raw_euclidean term of
          SOME (SmtReplayCanon.Remainder, dividend, divisor) =>
            operands := (term, dividend, divisor) :: !operands
        | SOME (SmtReplayCanon.Quotient, _, _) => mixed := true
        | NONE =>
            if intSyntax.is_absval term then
              remember (intSyntax.dest_absval term)
            else if boolSyntax.is_cond term andalso
                    Term.type_of term = intSyntax.int_ty then
              let val (guard, yes, no) = boolSyntax.dest_cond term in
                remember yes; remember no;
                List.app visit [guard, yes, no]
              end
            else if Term.is_comb term then
              (visit (Term.rator term); visit (Term.rand term))
            else ()
      val () = visit conclusion
      val relevant = List.filter (fn (_, _, divisor) =>
        HOLset.member (!magnitudes, divisor)) (!operands)
      fun bounds (_, dividend, divisor) =
        let
          val law = Drule.SPECL [dividend, divisor]
            HolSmtTheory.smt_ediv_emod_division
          val (guard, _) = boolSyntax.dest_imp (Thm.concl law)
          val instance = Thm.CONJUNCT2 (Thm.MP law (Thm.ASSUME guard))
        in Thm.DISCH guard instance end
      fun linear tm =
        let
          val bridge = Conv.QCONV (Rewrite.PURE_REWRITE_CONV
            [integerTheory.INT_ABS, integerTheory.INT_GE]) tm
          val residue = boolSyntax.rhs (Thm.concl bridge)
          val theorem = linear_decision residue
            handle Feedback.HOL_ERR _ =>
              conditional_cases linear_decision residue
        in Thm.EQ_MP (Thm.SYM bridge) theorem end
      fun prove () =
        let
          val facts = List.map bounds relevant
          val opaque = List.concat (List.map (fn (tm, dividend, divisor) =>
            [tm, dividend, divisor]) relevant)
          val proof = Library.prove_abstracting_atoms linear opaque
            (boolSyntax.list_mk_imp (List.map Thm.concl facts, target))
        in Drule.LIST_MP facts proof end
    in
      if List.null relevant then NONE
      else SOME {mixed = !mixed, prove = prove}
    end

end
