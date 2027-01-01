(* Copyright (c) 2026 The HOL4 contributors. *)

(* Shared, proved normal forms used at checked-replay boundaries. *)

structure SmtReplayCanon =
struct

  open SmtReplayGraph SmtReplayCanonGraph
  structure G = SmtReplayGraph
  structure P = SmtReplayProof

  (* The SMT arithmetic sorts: Int and Real. *)
  fun is_arith_type ty =
    Type.compare (ty, intSyntax.int_ty) = EQUAL orelse
    Type.compare (ty, realSyntax.real_ty) = EQUAL

  val smt_ediv_total_tm = Term.prim_mk_const
    {Thy = "HolSmt", Name = "smt_ediv_total"}
  val smt_emod_total_tm = Term.prim_mk_const
    {Thy = "HolSmt", Name = "smt_emod_total"}
  val smt_rdiv_tm = Term.prim_mk_const
    {Thy = "HolSmt", Name = "smt_rdiv"}

  fun is_smt_rdiv tm =
    Term.is_comb tm andalso Term.is_comb (Term.rator tm) andalso
    Term.same_const (Term.rator (Term.rator tm)) smt_rdiv_tm

  val rdiv_eq_div = Library.specialised_law HolSmtTheory.smt_rdiv_eq_div

  fun prove_rdiv_nonzero prove tm =
    if is_smt_rdiv tm then
      let
        val numerator = Term.rand (Term.rator tm)
        val denominator = Term.rand tm
        val nonzero = prove
          (boolSyntax.mk_eq (denominator, realSyntax.zero_tm))
      in Thm.MP (Library.law_specl rdiv_eq_div [numerator, denominator])
           nonzero
      end
      handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
    else raise Conv.UNCHANGED

  val smt_rdiv_nonzero_conv = prove_rdiv_nonzero
    (fn equality => simpLib.SIMP_PROVE (bossLib.srw_ss ()) []
      (boolSyntax.mk_neg equality))

  (* A rational comparison leaves the unspecified zero branch untouched. *)
  val smt_rdiv_literal_conv = prove_rdiv_nonzero
    (Drule.EQF_ELIM o RealField.REAL_RAT_EQ_CONV)

  val cpc_alias_rewrites = [
    Thm.CONJUNCT1 boolTheory.NOT_CLAUSES,
    Thm.CONJUNCT2 boolTheory.NOT_CLAUSES,
    boolTheory.COND_CLAUSES,
    integerTheory.INT_GT,
    integerTheory.INT_GE,
    integerTheory.int_sub,
    realTheory.real_gt,
    realTheory.real_ge,
    intrealTheory.real_of_int_add,
    intrealTheory.real_of_int_sub,
    intrealTheory.real_of_int_mul,
    intrealTheory.real_of_int_neg,
    intrealTheory.real_of_int_num,
    (* The SMT-LIB encoding spells to_int ceiling through negated to_int
       floor.  Canonicalize HOL's surface ceiling to that emitted form. *)
    HolSmtTheory.int_ceiling_floor,
    integerTheory.INT_NEGNEG,
    realTheory.REAL_NEGNEG,
    HolSmtTheory.smt_rdiv_lneg,
    HolSmtTheory.smt_rdiv_rneg
  ]

  open SmtReplayTermBridge

  val ERR = Feedback.mk_HOL_ERR "SmtReplayCanon"

  fun new_pointer_table () = SmtPointerTable.new
    {hint = SmtResource.pointer_code, initial = 31, plateau = 4093}

  (* Rewrites a term to |- tm = new, or NONE. [whole] can select which
     children to visit. [node] takes an application with rewritten parts
     and can visit subterms introduced by its own rewrite. Each result is
     finished at memo insertion, shared by all roots of the conversion. *)
  fun new_shared_rewriter_with_binders binder finish {whole, node} =
    let
      val seen = new_pointer_table ()
      fun visit tm = SmtPointerTable.memo seen tm (fn () =>
        let
          val rewritten = case whole visit tm of
              SOME result => result
            | NONE => rebuild tm
        in Option.map (fn th => finish tm th) rewritten end)
      and rebuild tm =
        if Term.is_abs tm then binder visit tm
        else if Term.is_comb tm then
          let
            val (head, arguments) = boolSyntax.strip_comb tm
            val parts = List.map (fn part => (part, visit part))
                          (head :: arguments)
            fun equation (part, NONE) = Thm.REFL part
              | equation (_, SOME theorem) = theorem
            val below =
              if List.exists (Option.isSome o Lib.snd) parts then
                SOME (List.foldl (fn (part, function) =>
                        Thm.MK_COMB (function, equation part))
                      (equation (List.hd parts)) (List.tl parts))
              else NONE
          in
            case below of
              NONE => node visit tm
            | SOME theorem =>
                case node visit (boolSyntax.rhs (Thm.concl theorem)) of
                  NONE => below
                | SOME further => SOME (Thm.TRANS theorem further)
          end
        else NONE
    in
      visit
    end

  (* [term_children] declines a binder too large to open. *)
  fun shared_binder visit tm =
    let
      val _ = SmtResource.term_children tm
      val (variable, body) = Term.dest_abs tm
    in Option.map (Thm.ABS variable) (visit body) end

  fun shared_rewriter_using finish {whole, node} =
    new_shared_rewriter_with_binders shared_binder finish
      {whole = whole, node = node}

  fun shared_rewriter finish {whole, node} =
    shared_rewriter_using finish {whole = whole, node = Lib.K node}

  fun new_shared_rewriter finish {whole, node} =
    shared_rewriter finish {whole = Lib.K whole, node = node}

  fun rewrite_shared rules tm =
    new_shared_rewriter (Lib.K Lib.I) rules tm

  val cast_comparisons =
    [intrealTheory.real_of_int_11,
     intrealTheory.real_of_int_lt,
     intrealTheory.real_of_int_le]

  fun normalize_literal_rdiv tm =
    if Library.exists_shared_subterm (Term.same_const smt_rdiv_tm) tm then
      rewrite_shared {whole = Lib.K NONE, node = fn t =>
        SOME (smt_rdiv_literal_conv t) handle Conv.UNCHANGED => NONE} tm
    else NONE

  local
    val word_add = wordsLib.WORD_ADD_CANON_CONV

    (* Depth steers repeated additions to the shared-coefficient conversion. *)
    val shared_add_depth = 10
    fun no_wrap_depth root =
      let
        fun descend depth term =
          if wordsSyntax.is_word_add term then
            let val (left,right) = wordsSyntax.dest_word_add term in
              if Portable.pointer_eq (left,right) then descend (depth+1) right
              else NONE
            end
          else
            if depth >= shared_add_depth andalso Term.is_var term then
              let val width = fcpSyntax.dest_numeric_type
                (wordsSyntax.dim_of term)
              in
                if Arbnum.> (width,Arbnum.fromInt depth) then SOME depth
                else NONE
              end
            else NONE
      in
        descend 0 root handle Feedback.HOL_ERR _ => NONE
      end

    fun add_congruence source left right =
      let
        val operator = Term.rator (Term.rator source)
        val rebuilt = Thm.MK_COMB
          (Thm.MK_COMB (Thm.REFL operator,left),right)
      in
        Thm.TRANS rebuilt (word_add (boolSyntax.rhs (Thm.concl rebuilt)))
      end

    fun shared_add term depth =
      let
        (* Use the standard reduction on four original occurrences.
           Subsequent additions combine the checked coefficients. *)
        fun repeat term depth =
          if depth <= 2 then word_add term
          else
            let
              val child = #2 (wordsSyntax.dest_word_add term)
              val proof = repeat child (depth-1)
            in add_congruence term proof proof end
        val first = Conv.REWR_CONV wordsTheory.WORD_ADD_ASSOC term
        val rotated = boolSyntax.rhs (Thm.concl first)
        val (left,child) = wordsSyntax.dest_word_add rotated
        val double = #1 (wordsSyntax.dest_word_add left)
        val proof = repeat child (depth-2)
        val double_proof = add_congruence double proof proof
        val left_proof = add_congruence left double_proof proof
      in Thm.TRANS first (add_congruence rotated left_proof proof) end

    fun contains_shared_add root =
      let
        val seen = new_pointer_table ()
        fun visit term =
          SmtPointerTable.mark seen term andalso
          (Option.isSome (no_wrap_depth term) orelse
           (Term.is_comb term andalso
            let val (operator,operand) = Term.dest_comb term
            in visit operator orelse visit operand end))
      in visit root end

    fun eligible goal =
      case Lib.total boolSyntax.dest_eq goal of
          SOME (left,right) =>
            wordsSyntax.is_word_type (Term.type_of left) andalso
            (contains_shared_add left orelse contains_shared_add right)
        | NONE => false

    val stock_add = List.map (#conv o #cd) (List.filter
      (fn {cd,...} => #name cd = "WORD_ADD_CANON_CONV")
      (#convs (simpLib.dest_ssfrag wordsLib.WORD_ARITH_ss)))

    fun replay_simpset original =
      let
        val {history,limit,excluded} = simpLib.dest_simpset original
        val pure_fragments =
          map simpLib.dest_ssfrag (simpLib.ssfrags_of bossLib.pure_ss)
        val pure_filters = List.mapPartial #filter pure_fragments
        val pattern_procedures =
          #dprocs (simpLib.dest_ssfrag patternMatchesLib.PMATCH_SIMP_ss)
        fun bounded_rewrite (_,thm) =
          Option.isSome (HOLset.find (fn hyp =>
            Term.is_comb hyp andalso
            Term.same_const (Term.rator hyp) boolSyntax.bounded_tm)
            (Thm.hypset thm))
        (* Keep simpsets with bounded rewrites or unknown stateful hooks
           intact when replacing the stock conversion in its original slot. *)
        fun replayable (simpLib.FRAGMENT {fragment,has_prepared_rules}) =
              let
                val {filter,dprocs,rewrs,has_extensions,...} =
                  simpLib.dest_ssfrag fragment
              in not has_prepared_rules andalso not has_extensions andalso
                 (case filter of NONE => true | SOME f =>
                    List.exists (fn known => Portable.pointer_eq (f,known))
                      pure_filters) andalso
                 List.all (fn dp =>
                   List.exists (fn known => Portable.pointer_eq (dp,known))
                     pattern_procedures)
                     dprocs andalso
                 not (List.exists bounded_rewrite rewrs)
              end
          | replayable (simpLib.RULE_EXCLUSIONS removed) =
              List.all #strict removed
          | replayable _ = false
        fun stock ({cd,...}: {thypart : string option, cd : simpLib.convdata}) =
          #name cd = "WORD_ADD_CANON_CONV" andalso
          List.exists (fn known => Portable.pointer_eq (#conv cd,known))
            stock_add
        fun rewrite {name,key,trace,conv} =
          {name=name,key=key,trace=trace,conv=fn solver => fn stack => fn term =>
             case no_wrap_depth term of
                 NONE => conv solver stack term
               | SOME depth =>
                   (Conv.CHANGED_CONV (fn tm => shared_add tm depth) term
                    handle Feedback.HOL_ERR _ => conv solver stack term)}
        fun prepare fragment =
          let
            val {name,convs,rewrs,ac,filter,dprocs,congs,threaded_congs,
                 relsimps,...} =
              simpLib.dest_ssfrag fragment
          in
            if List.exists stock convs andalso null congs andalso
               null threaded_congs andalso null relsimps andalso
               List.all (not o Option.isSome o #thypart) convs
            then simpLib.SSFRAG
              {name=name,rewrs=rewrs,ac=ac,filter=filter,dprocs=dprocs,congs=[],
               convs=List.map (fn entry => if stock entry
                 then rewrite (#cd entry) else #cd entry) convs}
            else fragment
          end
        fun replay (simpLib.FRAGMENT {fragment,...},ss) =
              simpLib.++ (ss,prepare fragment)
          | replay (simpLib.RULE_EXCLUSIONS removed,ss) =
              simpLib.remove_simps (map #original removed) ss
          | replay (_,ss) = ss
      in
        if Option.isSome limit orelse not (null excluded) orelse
           not (List.all replayable history) then original
        else List.foldl replay simpLib.empty_ss history
      end
  in
    fun smt_rdiv_simp_prove goal =
      let
        val _ =
          if SmtResource.exists_dag (Term.same_const smt_rdiv_tm) goal then ()
          else raise Feedback.mk_HOL_ERR "SmtReplayCanon"
                 "smt_rdiv_simp_prove" "no smt_rdiv term"
        val ss = bossLib.srw_ss ()
      in
        simpLib.SIMP_PROVE (if eligible goal then replay_simpset ss else ss)
          [HolSmtTheory.smt_rdiv_eq_div] goal
      end
  end

  (* Whether tm applies ediv or emod to two arguments: the trigger of the
     ground-total pass, which reduces children before their parent, so a
     parent that is not ground yet may become ground. *)
  fun is_total_application tm =
    Term.is_comb tm andalso
    let val operator = Term.rator tm in
      Term.is_comb operator andalso
      let val head = Term.rator operator in
        Term.same_const head smt_ediv_total_tm orelse
        Term.same_const head smt_emod_total_tm
      end
    end

  fun is_ground_total tm =
    is_total_application tm andalso
    not (SmtReplayImport.has_free_variables_dag tm)

  val ediv_tm = Term.prim_mk_const {Thy = "integer", Name = "ediv"}
  val emod_tm = Term.prim_mk_const {Thy = "integer", Name = "emod"}

  datatype euclidean_operation = Quotient | Remainder

  fun dest_raw_euclidean tm =
    if Term.is_comb tm andalso Term.is_comb (Term.rator tm) then
      let
        val (operator, divisor) = Term.dest_comb tm
        val (head, dividend) = Term.dest_comb operator
      in
        if Term.same_const head ediv_tm then
          SOME (Quotient, dividend, divisor)
        else if Term.same_const head emod_tm then
          SOME (Remainder, dividend, divisor)
        else NONE
      end
    else NONE

  fun is_euclidean_application tm =
    Option.isSome (dest_raw_euclidean tm) orelse is_total_application tm

  val smtstr_tm = Term.prim_mk_const {Thy = "smtstring", Name = "SmtStr"}

  fun reduction_error message =
    Feedback.mk_HOL_ERR "SmtReplayCanon" "ground_reduce_conv" message

  (* [ediv], [emod] and [smt_rdiv] applied to literal operands with a nonzero
     divisor, none of which EVAL reduces. *)
  fun ground_division_conv head divisor tm =
    if Term.same_const head smt_rdiv_tm then
      Conv.THENC (Conv.CHANGED_CONV smt_rdiv_nonzero_conv,
        Conv.QCONV RealField.REAL_RAT_REDUCE_CONV) tm
    else
      let
        val _ = not (Term.aconv divisor intSyntax.zero_tm)
          orelse raise reduction_error "division by zero"
      in
        Conv.THENC (Conv.REWR_CONV
          (if Term.same_const head ediv_tm then integerTheory.EDIV_DEF
           else integerTheory.EMOD_DEF), bossLib.EVAL) tm
      end

  (* x / 0 = 0 *)
  val real_div_zero_law =
    let
      val x = Term.mk_var ("x", realSyntax.real_ty)
      val zero = realSyntax.zero_tm
    in
      Thm.EQ_MP
        (Thm.SYM (Drule.SPECL [x, zero] realTheory.REAL_DIV_ZERO))
        (Thm.DISJ2 (boolSyntax.mk_eq (x, zero)) (Thm.REFL zero))
    end

  fun is_below_modulus value ty =
    Arbnum.< (numSyntax.dest_numeral value,
      Arbnum.pow (Arbnum.two, fcpLib.index_to_num ty))

  (* A word literal that is not below the word's modulus. *)
  fun word_literal_conv tm =
    let
      val (value, ty) = wordsSyntax.dest_n2w tm
      val _ = not (is_below_modulus value ty)
        orelse raise reduction_error "word literal is reduced"
      val modulus = Thm.SYM (Thm.SPEC value
        (Thm.INST_TYPE [{redex = Type.alpha, residue = ty}]
          wordsTheory.n2w_mod))
    in
      Conv.CONV_RULE (Conv.RHS_CONV (Conv.RAND_CONV bossLib.EVAL)) modulus
    end

  (* One subterm that EVAL leaves although its value is determined: the
     divisions above, [x / 0] over the reals, [n MOD 0] (the remainder of a
     word by zero) and an oversized word literal. *)
  fun ground_residue_conv tm =
    if wordsSyntax.is_n2w tm then word_literal_conv tm
    else
      case boolSyntax.strip_comb tm of
        (head, [left, right]) =>
          if (Term.same_const head ediv_tm orelse
              Term.same_const head emod_tm orelse
              Term.same_const head smt_rdiv_tm) andalso
             null (Term.free_vars tm) then
            ground_division_conv head right tm
          else if Term.same_const head realSyntax.div_tm andalso
                  Term.aconv right realSyntax.zero_tm then
            Conv.REWR_CONV real_div_zero_law tm
          else if Term.same_const head numSyntax.mod_tm andalso
                  Term.aconv right numSyntax.zero_tm then
            Conv.REWR_CONV
              (Thm.CONJUNCT1 (Drule.SPEC_ALL arithmeticTheory.MOD_0)) tm
          else raise reduction_error "nothing to reduce"
      | _ => raise reduction_error "nothing to reduce"

  (* A literal in the spelling of the parsers. *)
  fun is_literal tm =
    let
      fun fraction () =
        let val (numerator, denominator) = realSyntax.dest_div tm
        in realSyntax.is_real_literal numerator andalso
           realSyntax.is_real_literal denominator andalso
           not (Term.aconv denominator realSyntax.zero_tm)
        end
      fun word () =
        let val (value, ty) = wordsSyntax.dest_n2w tm
        in is_below_modulus value ty end
      fun string () =
        Term.same_const (Term.rator tm) smtstr_tm andalso
        List.all numSyntax.is_numeral
          (#1 (listSyntax.dest_list (Term.rand tm)))
    in
      Term.aconv tm boolSyntax.T orelse Term.aconv tm boolSyntax.F orelse
      intSyntax.is_int_literal tm orelse realSyntax.is_real_literal tm orelse
      Lib.total word () = SOME true orelse
      Lib.total fraction () = SOME true orelse
      Lib.total string () = SOME true
    end

  val residue = Conv.QCONV (fn tm =>
    ground_residue_conv tm handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED)
  val eval = Conv.QCONV bossLib.EVAL
  val rational = Conv.QCONV RealField.REAL_RAT_REDUCE_CONV

  fun right_side theorem = boolSyntax.rhs (Thm.concl theorem)

  fun continue_reduction next theorem =
    case next (right_side theorem) of
      NONE => theorem
    | SOME further => Thm.TRANS theorem further

  (* Keep the stock evaluator's fast path for small terms. The size check
     also prevents that path from expanding a large shared expression. *)
  fun small_expression tm =
    Option.isSome (SmtReplayImport.bounded_raw_size 128 tm)

  fun small_ground_reduce tm =
    let
      val round = Conv.EVERY_CONV
        [Conv.DEPTH_CONV ground_residue_conv, eval, rational]
      fun finish theorem =
        let val result = right_side theorem in
          if is_literal result then theorem
          else
            let val next = Conv.QCONV round result in
              if Term.aconv (right_side next) result then theorem
              else finish (Thm.TRANS theorem next)
            end
        end
    in finish (eval tm) end

  (* Ground evaluation visits only the selected branch of a conditional. *)
  fun new_shared_ground_rewriter_with_outer finish outer node =
    let
      val (choose_true, choose_false) =
        Drule.CONJ_PAIR (Drule.SPEC_ALL boolTheory.COND_CLAUSES)
      fun whole visit tm =
        if boolSyntax.is_cond tm then
          let
            val (guard, _, _) = boolSyntax.dest_cond tm
            val guard_eq = visit guard
            val value = case guard_eq of
                SOME theorem => right_side theorem
              | NONE => guard
            fun lift theorem =
              Conv.RATOR_CONV (Conv.RATOR_CONV
                (Conv.RAND_CONV (Lib.K theorem))) tm
            val rewritten = Option.map lift guard_eq
            fun select law =
              let val theorem = Option.getOpt (rewritten, Thm.REFL tm)
                  val selected = Conv.REWR_CONV law (right_side theorem)
              in SOME (continue_reduction visit
                   (Thm.TRANS theorem selected)) end
          in SOME
            (if Term.aconv value boolSyntax.T then select choose_true
             else if Term.aconv value boolSyntax.F then select choose_false
             else rewritten)
          end
        else outer visit tm
    in shared_rewriter_using finish {whole = whole, node = node} end

  fun new_shared_ground_rewriter finish node =
    new_shared_ground_rewriter_with_outer finish (Lib.K (Lib.K NONE)) node

  fun shared_ground_reduce root =
    let
      (* Lifting a reduction with an opaque operand keeps residual shared
         expressions out of EVAL's tree traversal. Computed literals stay
         visible to the evaluator, irrespective of their size. *)
      val opaque = new_pointer_table ()
      fun prepare operand =
        if numSyntax.is_numeral operand orelse is_literal operand orelse
           small_expression operand then
          (operand, NONE)
        else
          let val variable = SmtPointerTable.memo opaque operand
                (fn () => Term.genvar (Term.type_of operand))
          in (variable, SOME {redex = variable, residue = operand}) end
      fun node tm =
        let
          val (head, operands) = boolSyntax.strip_comb tm
          val (values, substitutions) = ListPair.unzip
            (List.map prepare operands)
          val substitutions = List.mapPartial Lib.I substitutions
          val input = if null substitutions then tm
                      else Term.list_mk_comb (head, values)
          val theorem = eval input
          val result = if is_literal (right_side theorem) then theorem
            else Conv.CONV_RULE (Conv.RHS_CONV
              (Conv.EVERY_CONV [residue, eval, rational])) theorem
        in
          if Term.aconv input (right_side result) then NONE
          else if null substitutions then SOME result
          else SOME (Thm.INST substitutions result)
        end
      val visit = new_shared_ground_rewriter exact_left (Lib.K node)
      fun finish theorem =
        let val result = right_side theorem in
          if is_literal result then theorem
          else case visit result of
              SOME next =>
                if Library.same_term result (right_side next) then theorem
                else finish (Thm.TRANS theorem next)
            | NONE => theorem
        end
    in case visit root of
         SOME theorem => finish theorem
       | NONE => Thm.REFL root
    end

  fun ground_reduce_conv tm =
    if small_expression tm andalso
       not (SmtResource.exists_dag boolSyntax.is_cond tm) then
      small_ground_reduce tm
    else shared_ground_reduce tm

  fun ground_total_conv tm =
    if is_ground_total tm then ground_reduce_conv tm
    else raise Conv.UNCHANGED

  (* The value of a ground term, which must reduce to a literal. *)
  fun ground_evaluate_conv tm =
    let
      val theorem = ground_reduce_conv tm
    in
      if is_literal (boolSyntax.rhs (Thm.concl theorem)) then theorem
      else raise Feedback.mk_HOL_ERR "SmtReplayCanon" "ground_evaluate_conv"
        ("term does not reduce to a literal: " ^
         Library.term_to_string (boolSyntax.rhs (Thm.concl theorem)))
    end

  (* Compose checked conversions without losing the caller's occurrence
     at the outer application rebuilt by ordinary conversion combinators. *)
  fun compose conversions root = exact_left root
    (Conv.QCONV (List.foldr Conv.THENC Conv.ALL_CONV conversions) root)

  (* Canonical orientation only permutes children.  Visit each physically
     shared input node once, normalize its children first, and cache the
     checked equality for this invocation.  Tree-depth conversions revisit
     exponentially many paths through solver-generated shared circuits.
     [orient source] rewrites a node whose input occurrence was [source]. *)
  (* Whether a scan may open the binder [term]: its raw size is within
     [limit], counted with the pass's own opening admission. A refused
     admission means the same as an oversized binder. *)
  fun scan_may_open limit term =
    Option.isSome (SmtReplayImport.bounded_raw_size_with_type_check
        admit_count_type limit term)
    handle Feedback.HOL_ERR holerr =>
      if SmtResource.is_limit holerr then false
      else raise Feedback.HOL_ERR holerr

  (* Whether [trigger] holds at some subterm of [root], binder bodies
     included: one walk, memoized on physical identity. Past the term
     budget it answers true, so no pass is skipped that was not scanned.
     A binder the pass's own opening would refuse answers true before
     [trigger] or the walk opens it.  Only the outermost binder is checked
     ([admitted] below it): its check covers every binder inside. *)
  fun may_trigger trigger root =
    let
      exception Found
      val seen = new_pointer_table ()
      val visited = ref 0
      fun visit admitted term =
          if SmtPointerTable.mark seen term then
            (visited := !visited + 1;
             if !visited > SmtResource.max_bv_replay_term_nodes orelse
                (not admitted andalso Term.is_abs term andalso
                 not (scan_may_open SmtResource.max_bv_replay_term_nodes term))
                orelse trigger term then raise Found
             else if Term.is_comb term then
               (visit admitted (Term.rator term);
                visit admitted (Term.rand term))
             else if Term.is_abs term then
               visit true (#2 (SmtReplayImport.dest_abs_preserving_names term))
             else ())
          else ()
    in (visit false root; false) handle Found => true end

  (* Where ETA_CONV may rewrite: an abstraction whose body applies
     something to the bound variable. Builds no theorem. *)
  fun eta_shape term =
    Term.is_abs term andalso
    let val (variable,body) = SmtReplayImport.dest_abs_preserving_names term
    in Term.is_comb body andalso Term.aconv (Term.rand body) variable end

  (* A conversion that can only rewrite where [trigger] holds. *)
  fun when_triggered trigger conversion root =
    if may_trigger trigger root then conversion root
    else raise Conv.UNCHANGED

  fun dag_conversion revisit orient root =
    let
      val cache = new_pointer_table ()
      val saved_order = Susp.delay new_term_order
      fun order (left, right) =
        if Portable.pointer_eq (left, right) then EQUAL
        else Susp.force saved_order (left, right)
      fun normalize ancestors rewrite_ancestors term =
          case SmtPointerTable.lookup cache term of
            SOME theorem => theorem
          | NONE =>
              let
                (* Structural descent is acyclic. Only a rewrite can reach
                   a node that was already active before this descent. *)
                val _ = if List.exists
                    (fn prior => Portable.pointer_eq (prior, term))
                    rewrite_ancestors then
                  raise ERR "dag_conversion" "cyclic rewrite expansion"
                  else ()
                val active = if revisit then term :: ancestors else ancestors
                val child = normalize active rewrite_ancestors
                val _ = admit_type (Term.type_of term)
                val children =
                  if Term.is_comb term then
                    let
                      val (operator, operand) = Term.dest_comb term
                      val operator_thm = child operator
                      val operand_thm = child operand
                    in
                      if Portable.pointer_eq (operator,
                           boolSyntax.rhs (Thm.concl operator_thm)) andalso
                         Portable.pointer_eq (operand,
                           boolSyntax.rhs (Thm.concl operand_thm)) then
                        checked_refl term
                      else anchor_left term
                        (Thm.MK_COMB (operator_thm, operand_thm))
                    end
                  else if Term.is_abs term then
                    let
                      val _ = admit_native "canon-binder-opening" term
                      val (variable, body) = Term.dest_abs term
                      val body_thm = child body
                    in
                      if Portable.pointer_eq
                           (body, boolSyntax.rhs (Thm.concl body_thm)) then
                        checked_refl term
                      else
                        let
                          val _ = List.app
                            (admit_native "canon-binder-hypothesis")
                            (Thm.hyp body_thm)
                          val _ = admit_body_result
                            (boolSyntax.rhs (Thm.concl body_thm))
                        in anchor_left term (Thm.ABS variable body_thm) end
                    end
                  else checked_refl term
                val current = boolSyntax.rhs (Thm.concl children)
                val orientation = exact_left current
                  (Conv.QCONV (Conv.TRY_CONV (orient term)) current)
                val right = boolSyntax.rhs (Thm.concl orientation)
                val orientation =
                  if revisit andalso order (current,right) <> EQUAL then
                    Thm.TRANS orientation (normalize active active right)
                  else orientation
                val theorem =
                  if Portable.pointer_eq (term, current) then orientation
                  else if Portable.pointer_eq (current,
                      boolSyntax.rhs (Thm.concl orientation)) then children
                  else Thm.TRANS children orientation
                val _ = SmtPointerTable.insert cache term theorem
              in theorem end
    in normalize [] [] root end

  fun dag_orientation_conv orient = dag_conversion false (fn _ => orient)
  fun dag_rewrite_conv orient = dag_conversion true (fn _ => orient)

  exception SHARE_LIMIT

  (* Do not first call the ordinary whole-source importer: an intern hit
     there can align two application trees with a whole-term ALPHA. Retain
     physical occurrences and prove each constructor/leaf bridge locally.
     Only opaque or admitted bounded binder islands use the import adapter.
     Required conversion has no new application-DAG admission allowance.
     Also answers whether every physically distinct subterm got a node of
     its own: nodes are numbered in creation order, so a visit that finds
     an older node has met a copy of a subterm already seen. *)
  fun import_nodewise graph scope allowance reuse_atoms binder root =
    let
      val types = new_type_order ()
      val memo = new_pointer_table ()
      val observed = ref 0
      val newest = ref ~1
      val distinct = ref true
      val recent_atoms = Susp.delay new_pointer_table
      fun visit term =
        if not reuse_atoms andalso
            (Term.is_var term orelse Term.is_const term)
        then SmtPointerTable.remember (Susp.force recent_atoms)
          (fn atom => create atom false) term
        else case SmtPointerTable.lookup memo term of
            SOME source => source
          | NONE => create term true
      and create term remember =
              let
                val _ = case allowance of NONE => ()
                  | SOME maximum =>
                      if !observed < maximum then () else raise SHARE_LIMIT
                val _ = case allowance of NONE => ()
                  | SOME _ => observed := !observed + 1
                val source =
                  if Term.is_comb term then
                    let
                      val (f,x) = Term.dest_comb term
                      val left = visit f and right = visit x
                      val node = G.application graph scope
                        (#node left,#node right)
                      val canonical = G.representative graph node
                      val bridge = application_bridge term canonical
                        (#bridge left) (#bridge right)
                    in {node = node,original = term,bridge = bridge} end
                  else if Term.is_abs term then binder term
                  else
                    let
                      val node = if Term.is_var term then
                          G.resolve_variable graph scope term
                        else G.constant graph scope term
                      val target = G.representative graph node
                      val theorem = if Portable.pointer_eq (term,target)
                          then checked_refl term
                        else leaf_equality types term target
                    in {node = node,original = term,bridge = theorem} end
                val id = G.node_id (#node source)
                val _ = if id > !newest then newest := id
                  else distinct := false
                val _ = if remember then
                    SmtPointerTable.insert memo term source else ()
              in source end
    in (visit root,!distinct,SmtPointerTable.lookup memo) end

  (* Binder interning is optional here. Keep the opaque fallback when its
     native island cannot be admitted, without opening an unadmitted body.
     Admitted small alpha-equivalent binders still share an ID. *)
  (* Raw size steers large opaque islands away from optional interning. *)
  val opaque_binder_intern_limit = SmtResource.max_bv_replay_term_nodes

  fun import_binder_island_with_limit graph scope maximum operation term =
    let
      fun attempt term =
        if maximum > opaque_binder_intern_limit andalso
           not (Option.isSome (SmtReplayImport.bounded_raw_size_with_type_check
             admit_count_type opaque_binder_intern_limit term))
        then NONE
        else
          (admit_native operation term;
           SOME (G.admit_binder graph scope maximum term))
        handle Feedback.HOL_ERR detail =>
          if SmtResource.is_limit detail andalso
              (Feedback.top_function_of detail = operation orelse
               Feedback.top_function_of detail = "canon-type-work")
          then NONE else raise Feedback.HOL_ERR detail
    in case #1 (SmtResource.track_step_breach_with false attempt term) of
        SOME source => source
      | NONE => (admit_type (Term.type_of term); G.import graph scope 1 term)
    end

  fun import_binder_island graph scope budget =
    import_binder_island_with_limit graph scope (SmtResource.scaled budget)

  (* Optional sharing retains the old DAG allowance and opaque-binder
     fallback. Exhaustion is still identity, never a new replay refusal. *)
  (* An evicted atom can be counted again. This establishes only an
     upper bound for this optional conversion's private import. *)
  fun conservative_admission maximum root =
    let
      val compounds = new_pointer_table ()
      val atoms = new_pointer_table ()
      fun first_atom term =
        case SmtPointerTable.lookup atoms term of
          SOME () => false
        | NONE =>
            (SmtPointerTable.remember atoms (fn _ => ()) term; true)
      fun visit [] _ = true
        | visit (term :: pending) count =
            if Term.is_comb term then
              if not (SmtPointerTable.mark compounds term) then
                visit pending count
              else if count = maximum then false
              else
                let val (operator, operand) = Term.dest_comb term in
                  visit (operator :: operand :: pending) (count + 1)
                end
            else if Term.is_var term orelse Term.is_const term then
              if first_atom term then
                count < maximum andalso visit pending (count + 1)
              else visit pending count
            else if Term.is_abs term then
              if SmtPointerTable.mark compounds term then
                count < maximum andalso visit pending (count + 1)
              else visit pending count
            else false
    in visit [root] 0 end

  fun share_with_limit maximum root =
    let
      fun prove reuse_atoms =
        let
          val graph = G.new ()
          val scope = G.root_scope graph
          val _ = if reuse_atoms andalso
            not (G.import_fits graph scope maximum root) then raise SHARE_LIMIT
            else ()
          val binder = import_binder_island_with_limit graph scope maximum
            "canon-binder-sharing"
        in #bridge (#1 (import_nodewise graph scope (SOME maximum)
          reuse_atoms binder root))
        end
    in
      if conservative_admission maximum root
      then prove false handle SHARE_LIMIT => prove true
      else prove true
    end
    handle SHARE_LIMIT => checked_refl root

  fun share_conv root =
    share_with_limit (SmtResource.scaled SmtResource.max_bv_replay_term_nodes)
      root

  (* Expose exactly a declaration's constructor shape, not an arbitrary
     depth of the source DAG. Pattern variables are opaque typed holes;
     repeated source IDs share a hole at the same declaration Type, even
     across different pattern vars. Distinct generic Types must stay apart
     until specialization. *)
  fun schema_patterns theorem =
    List.map (boolSyntax.lhs o Thm.concl) (Rewrite.mk_rewrites theorem)

  val canonical_schema_patterns =
    let
      val laws = cpc_alias_rewrites @
        [boolTheory.EQ_SYM_EQ,boolTheory.CONJ_COMM,boolTheory.DISJ_COMM,
         HolSmtTheory.COND_NEG,
         integerTheory.INT_NOT_LT,integerTheory.INT_NOT_LE,
         realTheory.REAL_NOT_LT,realTheory.REAL_NOT_LE,
         integerTheory.INT_ADD_COMM,realTheory.REAL_ADD_COMM]
      fun guarded theorem =
        let
          val guard = boolSyntax.rhs (Thm.concl (Drule.SPEC_ALL theorem))
          val left = Term.genvar Type.alpha
          val right = Term.genvar Type.alpha
        in boolSyntax.mk_cond (guard,left,right) end
    in List.concat (List.map schema_patterns laws) @
      [guarded integerTheory.INT_NOT_LT,guarded realTheory.REAL_NOT_LT]
    end

  (* Initial theorem size for conversion on a compact operator schema. *)
  val canon_schema_node_budget = 4096

  fun compact_schema patterns graph scope conversion source =
    let
      exception Shape
      fun attempt pattern =
        let
          val types = new_type_order ()
          val holes = ref (Redblackmap.mkDict
            (fn ((left,lty),(right,rty)) =>
              case Int.compare (left,right) of
                EQUAL => types (lty,rty) | order => order))
          val type_bindings = ref ([] : (Type.hol_type,Type.hol_type)
            Lib.subst)
          (* Match a bounded declaration Type, not a native annotation
             tree. A variable binds the opaque actual Type in one step. *)
          fun match_type expected actual =
            if Type.is_vartype expected then
              (case List.find (fn {redex,...} =>
                  Type.dest_vartype redex = Type.dest_vartype expected)
                  (!type_bindings) of
                 SOME {residue,...} =>
                   if types (residue,actual) = EQUAL then () else raise Shape
               | NONE => type_bindings :=
                   {redex = expected,residue = actual} :: !type_bindings)
            else if Type.is_vartype actual then raise Shape
            else
              let
                val a = Type.dest_thy_typeid expected
                val b = Type.dest_thy_typeid actual
                val _ = if KernelSig.id_compare (#Tyop a,#Tyop b) = EQUAL
                  then () else raise Shape
              in ListPair.appEq (fn (x,y) => match_type x y)
                (#Args a,#Args b) handle ListPair.UnequalLengths => raise Shape
              end
          fun operand pattern node =
            let val key = (G.node_id node,Term.type_of pattern) in
              case Redblackmap.peek (!holes,key) of
                SOME (_,term) => term
              | NONE =>
                  let val term = Term.genvar (Term.type_of pattern) in
                    holes := Redblackmap.insert
                      (!holes,key,(node,term));term
                  end
            end
          fun template pattern node =
            (match_type (Term.type_of pattern) (G.type_of graph node);
             if Term.is_var pattern then operand pattern node
             else if Term.is_const pattern then
               (case G.view graph node of
                  G.Constant id =>
                    if KernelSig.id_compare
                        (id,#Name (Term.dest_thy_constid pattern)) = EQUAL
                    then pattern else raise Shape
                | _ => raise Shape)
             else if Term.is_comb pattern then
               (case G.view graph node of
                  G.Application (f,x) =>
                    let val (pf,px) = Term.dest_comb pattern in
                      Term.mk_comb (template pf f,template px x)
                    end
                | _ => raise Shape)
             else raise Shape)
          (* Conversion/matching sees only the bounded declaration's own
             Types. Specialize this small, closed schema afterwards; never
             normalize or match an actual operand or its annotation. *)
          val term = template pattern source
          val _ = admit_native "canon-schema" term
          val generic = Conv.QCONV (Conv.TRY_CONV conversion) term
          val _ = admit_native "canon-schema-result" (Thm.concl generic)
          val theorem = Thm.INST_TYPE (!type_bindings) generic
          val pairs = List.map (fn (_, (node,hole)) =>
            (node,Term.inst (!type_bindings) hole))
            (Redblackmap.listItems (!holes))
          val schema = checked_graph_schema graph scope
            {theorem = theorem,holes = List.map #2 pairs,
             operands = List.map #1 pairs,
             template_limit = canon_schema_node_budget}
        in
          if graph_schema_source schema = graph_schema_result schema then
            NONE else SOME schema
        end
        handle Shape => NONE
      fun choose [] = NONE
        | choose (pattern::rest) =
            case attempt pattern of NONE => choose rest | some => some
    in choose patterns end

  fun open_conversion_binder term =
    (admit_count_up_to "canon-binder-opening"
       SmtResource.max_bv_replay_term_nodes term;
     SmtReplayImport.dest_abs_preserving_names term)

  fun close_conversion_binder term variable body_thm =
    let
      val _ = admit_native "canon-binder-opening" term
      val _ = List.app (admit_native "canon-binder-hypothesis")
        (Thm.hyp body_thm)
      val _ = admit_body_result (boolSyntax.rhs (Thm.concl body_thm))
    in anchor_left term (Thm.ABS variable body_thm) end

  (* Discover on IDs and prove only bounded constructor prefixes. The
     original operands enter neither matching nor schema INST: assembly
     uses graph names and realization happens once, after closing D.
     Bounded binder bodies use the same compact pass; only their opening
     and final ABS/alpha bridge are native island operations. *)
  fun compact_conversion_under_status patterns descend revisit
      (proposals as {at_scope, trigger, under}) scope_vars root =
    let val propose = at_scope scope_vars in
    (* A pass whose rules match nowhere in [root] needs no graph. *)
    if descend andalso not (may_trigger (trigger propose) root)
    then (checked_refl root,false,fn _ => NONE)
    else
    let
      val graph = G.new ()
      val scope = G.root_scope graph
      val maximum = SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      val binder_changed = ref false
      fun binder term =
        if not descend then
          import_binder_island_with_limit graph scope maximum
            "canon-binder-import" term
        else
          let
            (* Opening only needs the raw body and range classification.
               Name-only clash handling preserves native names without a
               full annotation admission. Unchanged binders need no ABS. *)
            val (variable,body) = open_conversion_binder term
            val (body_thm,changed,_) =
              compact_conversion_under_status patterns true revisit proposals
                (under variable scope_vars) body
          in
            if not changed then
              import_binder_island_with_limit graph scope maximum
                "canon-binder-import" term
            else
              let
                (* ABS and the final alpha anchor can inspect BOTH sides,
                   including annotations erased by the body conversion. *)
                val _ = binder_changed := true
                val theorem = close_conversion_binder term variable body_thm
                val target = boolSyntax.rhs (Thm.concl theorem)
                val _ = admit_native "canon-binder-import" target
                val imported = G.admit_binder graph scope maximum target
              in {node = #node imported,original = term,
                  bridge = Thm.TRANS theorem (#bridge imported)} end
          end
      val (source,distinct,lookup) =
        import_nodewise graph scope NONE true binder root
      fun schema node =
        if not descend andalso node <> #node source then NONE
        else case propose (G.representative graph node) of NONE => NONE
          | SOME conversion =>
              compact_schema patterns graph scope conversion node
      val converted = graph_conversion graph scope revisit schema
        (#node source)
      val changed = !binder_changed orelse
        graph_source converted <> graph_result converted
      (* An unchanged term that the copy would not share more of is
         returned as it came: a copy compares with other copies of the
         same input only as a tree. *)
      val theorem =
      if not changed andalso distinct then checked_refl root
      else if graph_source converted = graph_result converted then
        #bridge source
      else
        let
          val theorem = case realize_boolean_root_schema graph scope
              converted of SOME theorem => theorem
            | NONE =>
                let
                  val block = P.freeze graph
                    {scope = scope,roots = graph_roots converted,sources = [],
                     template_limit = SmtResource.max_metric}
                  val proof = graph_assemble graph block converted
                in P.realize block (graph_equality converted) proof end
          val realized = exact_left (G.representative graph (#node source))
            theorem
        in Thm.TRANS (#bridge source) realized end
    in (theorem,changed,lookup) end
    end

  fun compact_conversion_status patterns descend revisit propose =
    compact_conversion_under_status patterns descend revisit
      {at_scope = Lib.K propose, trigger = fn visit => Option.isSome o visit,
       under = Lib.K Lib.I} ()

  (* Import bridges may change representation without changing the normal
     form. Keep that distinction explicit, so unchanged binder bodies do
     not trigger native ABS/alpha work merely to install optional sharing. *)
  fun compact_conversion_with_patterns patterns descend revisit propose root =
    #1 (compact_conversion_status patterns descend revisit propose root)

  val compact_conversion =
    compact_conversion_with_patterns canonical_schema_patterns

  fun root_conversion_with_patterns patterns propose term =
    case propose term of NONE => raise Conv.UNCHANGED
    | SOME _ => compact_conversion_with_patterns patterns
        false false propose term

  val root_conversion =
    root_conversion_with_patterns canonical_schema_patterns

  fun orient_binary order dest comm term =
    let val (left,right) = dest term in
      if order (right,left) = LESS then SOME (Conv.REWR_CONV comm)
      else NONE
    end

  fun equality_orientation order term =
    if boolSyntax.is_eq term then
      orient_binary order boolSyntax.dest_eq boolTheory.EQ_SYM_EQ term
    else NONE

  fun boolean_orientation order term =
    if boolSyntax.is_conj term then
      orient_binary order boolSyntax.dest_conj boolTheory.CONJ_COMM term
    else if boolSyntax.is_disj term then
      orient_binary order boolSyntax.dest_disj boolTheory.DISJ_COMM term
    else NONE

  fun reorient_equality_conv term =
    let val _ = boolSyntax.dest_eq term in
      root_conversion (equality_orientation (new_term_order ())) term
    end

  (* Build rewrite nets once, but run them only on compact prefixes (or
     already admitted native binder islands), never on an expanded DAG. *)
  val alias_schema_conv = Rewrite.PURE_REWRITE_CONV cpc_alias_rewrites
  val not_clauses =
    [Thm.CONJUNCT1 boolTheory.NOT_CLAUSES,
     Thm.CONJUNCT2 boolTheory.NOT_CLAUSES]
  val not_schema_conv = Rewrite.PURE_REWRITE_CONV not_clauses
  (* Proposes [conversion] only at a term headed by a constant that heads
     the left-hand side of one of [laws], so that binder bodies without
     one are not opened. *)
  fun at_law_heads laws conversion =
    let
      fun head term = #1 (boolSyntax.strip_comb term)
      val heads = List.map (head o boolSyntax.lhs o Thm.concl)
        (List.concat (List.map Rewrite.mk_rewrites laws))
      fun constant_id term = #Name (Term.dest_thy_constid term)
    in
      if List.all Term.is_const heads then
        let val ids = List.map constant_id heads in
          fn term =>
            let val operator = head term in
              if Term.is_const operator andalso
                 List.exists (fn id =>
                   KernelSig.id_compare (id, constant_id operator) = EQUAL)
                   ids
              then SOME conversion else NONE
            end
        end
      else fn _ => SOME conversion
    end

  val cpc_alias_conv = compact_conversion true true
    (at_law_heads cpc_alias_rewrites alias_schema_conv)
  val not_clauses_conv = compact_conversion true true
    (at_law_heads not_clauses not_schema_conv)

  (* Kept for the arithmetic adapter below, not the selected graph pass. *)
  val real_div_conv = Rewrite.PURE_REWRITE_CONV [realTheory.real_div]

  (* Inside a binder, open its body with the corresponding lexical order.
     The fast scan delegates that decision to the body conversion. *)
  fun orient_canon_status propose =
    compact_conversion_under_status canonical_schema_patterns true false
      {at_scope = propose o new_term_order_under,
       trigger = fn visit => fn term =>
         Term.is_abs term orelse Option.isSome (visit term),
       under = fn variable => fn bound => variable :: bound} []

  fun z3_primary_rewrite_canon_status term =
    let
      fun propose order current = case equality_orientation order current of
          NONE => boolean_orientation order current | some => some
    in orient_canon_status propose term end

  fun z3_primary_rewrite_canon_conv term =
    #1 (z3_primary_rewrite_canon_status term)

  (* Primary orientation only swaps the operands of equality, conjunction,
     and disjunction. An unequal fingerprint rules out that orientation.
     Leave abstractions opaque, since even their alpha-equivalent bodies
     need not have the same names. Matching fingerprints prove nothing. *)
  fun new_primary_fingerprint () =
    let
      val memo = SmtPointerTable.memo_deepening
        {hint = SmtReplayImport.pointer_code, same = Portable.pointer_eq,
         depth = SmtResource.pointer_depth, initial = 31, plateau = 4093}
      (* Constants loaded from disk can share an epoch. Assign a code
         to each full identity, shared by every endpoint of this scan. *)
      val constants = ref (Redblackmap.mkDict KernelSig.id_compare)
      fun constant term =
        let val id = #Name (Term.dest_thy_constid term) in
          case Redblackmap.peek (!constants, id) of
            SOME code => code
          | NONE =>
              let
                val code = Word.fromInt (Redblackmap.numItems (!constants) + 5)
                val () = constants := Redblackmap.insert (!constants, id, code)
              in code end
        end
      fun mix (left, right) = Word.+ (Word.* (left, 0w37), right)
      fun stamp term =
        if Term.is_comb term then memo term (fn () => application term)
        else if Term.is_const term then constant term
        else if Term.is_abs term then 0w3 else 0w1
      and application term =
        let val (operator, operand) = Term.dest_comb term in
          if boolSyntax.is_eq term orelse boolSyntax.is_conj term orelse
             boolSyntax.is_disj term then
            let
              val (head, left) = Term.dest_comb operator
              val (a, b) = (stamp left, stamp operand)
              val arguments = if Word.< (a, b) then mix (a, b) else mix (b, a)
            in mix (stamp head, arguments) end
          else mix (stamp operator, stamp operand)
        end
    in stamp end

  (* Z3 may express the same arithmetic rewrite through a dual relation,
     a negated conditional guard, or commuted addition.  These rules are
     deliberately separate from the primary canonicalizer: their broader
     normalization is accepted only when it closes the concrete difference
     between the two sides of the rewrite. *)
  (* Z3 4.15.8 can drop an absolute value in the divisor of mod.
     Match both spellings of negation after orienting the guard, so
     proofs that retain the absolute value on both sides still agree. *)
  val z3_cond_polarity_conv =
    let
      val sign = HolSmtTheory.smt_emod_cond_neg
      val laws = [HolSmtTheory.COND_NEG, sign,
        Rewrite.PURE_ONCE_REWRITE_RULE [integerTheory.INT_NEG_MINUS1] sign]
      val patterns = List.concat (List.map schema_patterns laws)
      val convert = Conv.FIRST_CONV (List.map Conv.REWR_CONV laws)
    in
      compact_conversion_with_patterns patterns true false
        (at_law_heads laws convert)
    end

  val relation_dual_schema_conv =
    Conv.FIRST_CONV (List.map Conv.REWR_CONV
      [integerTheory.INT_GT,
       integerTheory.INT_GE,
       integerTheory.INT_NOT_LT,
       integerTheory.INT_NOT_LE,
       realTheory.real_gt,
       realTheory.real_ge,
       realTheory.REAL_NOT_LT,
       realTheory.REAL_NOT_LE])
  fun is_order term =
    intSyntax.is_less term orelse intSyntax.is_leq term orelse
    realSyntax.is_less term orelse realSyntax.is_leq term

  fun is_dual_order term =
    intSyntax.is_greater term orelse intSyntax.is_geq term orelse
    realSyntax.is_greater term orelse realSyntax.is_geq term

  (* Proposed only at the laws' left-hand shapes, so that binder bodies
     without one are not opened. *)
  val z3_relation_dual_conv = compact_conversion true false
    (fn term =>
      if is_dual_order term orelse
         (boolSyntax.is_neg term andalso is_order (boolSyntax.dest_neg term))
      then SOME relation_dual_schema_conv else NONE)

  (* After relation aliases are normalized, a non-strict order in an ite
     guard is the complement of the reversed strict order.  Expose that
     negation only at the guard, then use the polymorphic polarity theorem
     to swap the branches. *)
  fun z3_order_cond_polarity_conv tm =
    let
      val (guard, _, _) = boolSyntax.dest_cond tm
      val expose_negation =
        if Lib.can intSyntax.dest_leq guard then
          Conv.REWR_CONV (Conv.GSYM integerTheory.INT_NOT_LT)
        else if Lib.can realSyntax.dest_leq guard then
          Conv.REWR_CONV (Conv.GSYM realTheory.REAL_NOT_LT)
        else
          raise Conv.UNCHANGED
    in
      Conv.THENC
        (Conv.RATOR_CONV
           (Conv.RATOR_CONV (Conv.RAND_CONV expose_negation)),
         Conv.REWR_CONV HolSmtTheory.COND_NEG) tm
    end
    handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED

  fun additive_orientation order term =
    if intSyntax.is_plus term then
      orient_binary order intSyntax.dest_plus integerTheory.INT_ADD_COMM term
    else if realSyntax.is_plus term then
      orient_binary order realSyntax.dest_plus realTheory.REAL_ADD_COMM term
    else NONE

  fun additive_canon_conv term =
    compact_conversion true false
      (additive_orientation (new_term_order ())) term

  fun polynomial_conv ty =
    if Type.compare (ty, intSyntax.int_ty) = EQUAL then
      intLib.INT_POLY_CONV
    else if Type.compare (ty, realSyntax.real_ty) = EQUAL then
      RealField.REAL_POLY_CONV
    else
      raise ERR "arith_poly_norm_prove"
        "polynomial equality is neither integer nor real"

  (* An order a < b becomes 0 < b - a, and a <= b becomes 0 <= b - a, so
     that the polynomial normalization below decides orders that differ by
     moving terms across the relation (Z3 writes a + 2 <= b as
     a + -1 * b <= -2).  The schema sees only the two operand holes, so the
     proposal, which sees the node, leaves 0 < x and 0 <= x alone. *)
  val difference_laws =
    List.map Conv.GSYM
      [integerTheory.INT_SUB_LT, realTheory.REAL_SUB_LT,
       integerTheory.INT_SUB_LE, realTheory.REAL_SUB_LE]

  fun difference_proposal term =
    let
      fun left_of dest zero =
        Option.map (fn (left, _) => (left, zero)) (Lib.total dest term)
      val left = List.foldl (fn ((dest, zero), found) =>
          case found of SOME _ => found | NONE => left_of dest zero)
        NONE
        [(intSyntax.dest_less, intSyntax.zero_tm),
         (intSyntax.dest_leq, intSyntax.zero_tm),
         (realSyntax.dest_less, realSyntax.zero_tm),
         (realSyntax.dest_leq, realSyntax.zero_tm)]
    in
      case left of
        SOME (left, zero) =>
          if Term.aconv left zero then NONE
          else SOME (Conv.FIRST_CONV
            (List.map Conv.REWR_CONV difference_laws))
      | NONE => NONE
    end

  val z3_difference_conv = compact_conversion_with_patterns
    (List.concat (List.map schema_patterns difference_laws))
    true false difference_proposal

  (* Ring normal form of each maximal arithmetic subterm, so that operands
     Z3 re-associated, reordered or re-spelled (-x for -1 * x, a - b for
     a + -1 * b) meet; other subterms (conditionals, divisions) stay atoms
     and are normalized inside first, bottom-up.  Normalizing every
     arithmetic node would rescan each inner normal form from every
     enclosing node, which is quadratic in a chain; normalizing only the
     roots would walk a shared circuit as a tree, which is exponential.  So
     the roots are the arithmetic subterms below a non-arithmetic node and
     those with several parents, each normalized once.  This runs on the
     expanded DAG, not as a compact schema: a schema exposes one
     constructor level with opaque operand holes, across which the ring
     normal form cannot collect. *)
  fun is_arithmetic tm =
    intSyntax.is_plus tm orelse intSyntax.is_minus tm orelse
    intSyntax.is_mult tm orelse intSyntax.is_negated tm orelse
    realSyntax.is_plus tm orelse realSyntax.is_minus tm orelse
    realSyntax.is_mult tm orelse realSyntax.is_negated tm

  (* A partial application such as $+ a, the operator of a + b. *)
  fun is_arithmetic_operator tm =
    Term.is_comb tm andalso
    List.exists (fn c => Term.same_const c (Term.rator tm))
      [intSyntax.plus_tm, intSyntax.minus_tm, intSyntax.mult_tm,
       realSyntax.plus_tm, realSyntax.minus_tm, realSyntax.mult_tm]

  fun component_conv tm = polynomial_conv (Term.type_of tm) tm

  fun polynomial_components_conv root =
    let
      val bucket_count = 4093
      fun new_table () = Array.array (bucket_count, [] : Term.term list)
      fun member table term = List.exists
        (fn saved => Portable.pointer_eq (saved, term))
        (Array.sub (table, SmtResource.pointer_bucket bucket_count term))
      fun insert table term =
        let val index = SmtResource.pointer_bucket bucket_count term
        in Array.update (table, index, term :: Array.sub (table, index)) end
      (* Arithmetic nodes reached from more than one parent node.  The
         operands of an arithmetic node count as its children, skipping
         the partial application in between. *)
      val visited = new_table ()
      val referenced = new_table ()
      val shared = new_table ()
      fun reference term =
        if member referenced term then
          (if is_arithmetic term andalso not (member shared term)
           then insert shared term else ())
        else (insert referenced term; visit term)
      and visit term =
        if member visited term then ()
        else
          (insert visited term;
           if is_arithmetic term then
             List.app reference (#2 (boolSyntax.strip_comb term))
           else if Term.is_comb term then
             (reference (Term.rator term); reference (Term.rand term))
           else if Term.is_abs term then reference (Term.body term)
           else ())
      val _ = visit root
      (* Normal forms of shared roots, which enclosing nodes take as
         given. *)
      val normalized = new_table ()
      fun normalize tm =
        if member normalized tm then raise Conv.UNCHANGED
        else component_conv tm
      fun root_conv source tm =
        if is_arithmetic tm then
          if member shared source then
            let val theorem = Conv.QCONV component_conv tm
            in insert normalized (boolSyntax.rhs (Thm.concl theorem));
               theorem
            end
          else raise Conv.UNCHANGED
        else if is_arithmetic_operator tm then raise Conv.UNCHANGED
        else if Term.is_comb tm andalso is_arithmetic (Term.rand tm) then
          Conv.RAND_CONV normalize tm
        else if Term.is_abs tm andalso is_arithmetic (Term.body tm) then
          Conv.ABS_CONV (fn body =>
            let val theorem = normalize body
            in admit_body_result (boolSyntax.rhs (Thm.concl theorem));
               theorem
            end) tm
        else raise Conv.UNCHANGED
    in
      Conv.THENC (dag_conversion false root_conv,
        if is_arithmetic root then normalize else Conv.ALL_CONV) root
    end

  val z3_difference_rewrite_canon_conv = compose
    [z3_relation_dual_conv,
     compact_conversion true false
       (fn term =>
         if boolSyntax.is_cond term andalso
            (intSyntax.is_leq (#1 (boolSyntax.dest_cond term)) orelse
             realSyntax.is_leq (#1 (boolSyntax.dest_cond term)))
         then SOME z3_order_cond_polarity_conv else NONE),
     z3_cond_polarity_conv,
     z3_difference_conv,
     polynomial_components_conv,
     additive_canon_conv,
     z3_primary_rewrite_canon_conv]

  fun equality_operands_alpha_equal tm =
    let val (left,right) = boolSyntax.dest_eq tm
    in new_term_order () (left,right) = EQUAL end

  (* Only a term one of the secondary passes below rewrites can change the
     difference normal form, also under a binder: an order or its dual
     (the relation, difference and ite-guard passes), a conditional
     with a negated guard (the polarity pass) or an arithmetic node (the
     polynomial and additive passes).  The scan uses those passes' own
     recognisers and descends into binder bodies; a binder over the
     scan's budget counts as relevant without being opened; when the whole
     source is within it, so is every binder, and none is checked again.
     The primary pass has already admitted the source.  An incomplete scan
     retains all original passes. *)
  fun secondary_rewrite_needed root =
    let
      exception Relevant
      val checked = ref NONE
      fun whole () = case !checked of
          SOME fits => fits
        | NONE =>
            let val fits =
                  scan_may_open SmtResource.max_skeleton_replay_dag_nodes root
            in checked := SOME fits; fits end
      fun inspect term =
        if is_order term orelse is_dual_order term orelse
           is_arithmetic term orelse
           (boolSyntax.is_cond term andalso
            boolSyntax.is_neg (#1 (boolSyntax.dest_cond term))) then
          raise Relevant
        else ()
      fun children term =
        if Term.is_comb term then [Term.rator term,Term.rand term]
        else if Term.is_abs term then
          if whole () orelse
             scan_may_open SmtResource.max_skeleton_replay_dag_nodes term
          then [#2 (SmtReplayImport.dest_abs_preserving_names term)]
          else raise Relevant
        else []
      fun scan () =
        let val {complete,...} = SmtResource.bounded_structure_with_children
          children inspect SmtResource.max_skeleton_replay_dag_nodes root
        in not complete end
    in scan () handle Relevant => true end

  local
    val swap = Conv.REWR_CONV boolTheory.EQ_SYM_EQ
    val expand_product = Conv.REWR_CONV integerTheory.INT_ENTIRE
    val simplify_disjunction = Rewrite.PURE_ONCE_REWRITE_CONV
      [boolTheory.OR_CLAUSES]

    fun nonzero_literal term =
      intSyntax.is_int_literal term andalso
      intSyntax.int_of_term term <> Arbint.zero

    fun product_conv orient term =
      if intSyntax.is_mult term then
        let
          val (left,right) = intSyntax.dest_mult term
          fun cancel literal = SOME (Conv.EVERY_CONV
            [orient, expand_product, literal intReduce.REDUCE_CONV,
             simplify_disjunction])
        in
          if nonzero_literal left then cancel Conv.LAND_CONV
          else if nonzero_literal right then cancel Conv.RAND_CONV
          else NONE
        end
      else NONE

    fun literal_zero_product_conv term =
      if boolSyntax.is_eq term then
        let val (left,right) = boolSyntax.dest_eq term in
          if Term.aconv right intSyntax.zero_tm then
            product_conv Conv.ALL_CONV left
          else if Term.aconv left intSyntax.zero_tm then
            product_conv swap right
          else NONE
        end
      else NONE

    fun cancel_literal_zero_products root =
      let
        val trigger = Option.isSome o literal_zero_product_conv
        val limit = SmtResource.max_bv_replay_term_nodes
        fun whole term =
          if Term.is_abs term andalso
             (not (scan_may_open limit term) orelse
              not (may_trigger trigger term)) then SOME NONE
          else NONE
        fun cancel term =
          case literal_zero_product_conv term of
            NONE => NONE
          | SOME conversion =>
              let val theorem = conversion term in
                case cancel (boolSyntax.rhs (Thm.concl theorem)) of
                  NONE => SOME theorem
                | SOME next => SOME (Thm.TRANS theorem next)
              end
      in
        if may_trigger trigger root then
          new_shared_rewriter exact_left {whole = whole, node = cancel} root
        else NONE
      end
  in
    (* Keep the difference normal form when it already closes the equality.
       Literal cancellation can otherwise help expose identical guards. *)
    fun z3_rewrite_canon_with_source tm =
      let
        val (primary,_,lookup) = z3_primary_rewrite_canon_status tm
        val primary_target = boolSyntax.rhs (Thm.concl primary)
        fun normalize bridge =
          let
            val source = boolSyntax.rhs (Thm.concl bridge)
            val secondary = z3_difference_rewrite_canon_conv source
            val target = boolSyntax.rhs (Thm.concl secondary)
          in
            if equality_operands_alpha_equal target then
              SOME (Thm.TRANS bridge secondary)
            else NONE
          end
        val theorem =
          if not (boolSyntax.is_eq primary_target) orelse
             equality_operands_alpha_equal primary_target orelse
             not (secondary_rewrite_needed primary_target) then primary
          else
            case normalize primary of
              SOME original => original
            | NONE =>
                case cancel_literal_zero_products primary_target of
                  NONE => primary
                | SOME cancelled => Option.getOpt
                    (normalize (Thm.TRANS primary cancelled), primary)
      in
        (theorem,lookup)
      end
  end

  fun z3_rewrite_canon_conv tm = #1 (z3_rewrite_canon_with_source tm)

  (* Prove reflexivity even when optional sharing keeps two opaque nodes.
     The order admits native binder comparison. The kernel checks equality. *)
  fun reflexive_reduction order term =
    if boolSyntax.is_eq term then
      let val (left,right) = boolSyntax.dest_eq term in
        if order (left,right) = EQUAL then
          let val equal =
            if Term.is_abs left andalso not (Portable.pointer_eq (left,right))
            then Thm.ALPHA left right
            else nodewise_equality left right
          in SOME (exact_left term (Drule.EQT_INTRO equal)) end
        else NONE
      end
    else NONE

  fun reflexive_equality_conv term =
    let val _ = boolSyntax.dest_eq term in
      case reflexive_reduction (new_term_order ()) term of
        SOME theorem => theorem
      | NONE => raise Conv.UNCHANGED
    end

  (* Descend with checked anchors for applications and abstractions. *)
  fun new_checked_descending_rewriter under before_children after_children =
    let
      val seen = new_pointer_table ()
      fun equation original NONE = checked_refl original
        | equation _ (SOME theorem) = theorem
      fun visit current = SmtPointerTable.memo seen current (fn () =>
        case before_children current of
          SOME theorem => SOME theorem
        | NONE =>
            if Term.is_comb current then rebuild current
            else if Term.is_abs current then under visit current
            else NONE)
      and rebuild current =
        let
          (* Retain these occurrences for proof assembly. Decoding the
             application again can produce fresh views of a lazy binder. *)
          val (operator,operand) = Term.dest_comb current
          val left = visit operator
          val right = visit operand
        in
          case (left,right) of
            (NONE,NONE) => NONE
          | _ =>
              let
                val left = equation operator left
                val right = equation operand right
                val _ = admit_type (Term.type_of current)
                val target = SmtReplayLeafProof.application
                  (right_side left) (right_side right)
                val theorem = application_bridge current target left right
              in
                case after_children target of
                  NONE => SOME theorem
                | SOME reduced => SOME (Thm.TRANS theorem reduced)
              end
        end
    in visit end

  fun descend_conversion_binder visit term =
    let val (variable, body) = open_conversion_binder term
    in Option.map (close_conversion_binder term variable) (visit body) end

  fun reflexive_canon_conv term =
    let
      val order = new_term_order ()
      fun possible current =
        boolSyntax.is_eq current andalso
        order (boolSyntax.dest_eq current) = EQUAL
      val reduce = reflexive_reduction order
    in
      if may_trigger possible term then
        case new_checked_descending_rewriter descend_conversion_binder
               reduce reduce term of
          SOME theorem => theorem
        | NONE => checked_refl term
      else checked_refl term
    end

  fun equality_canon_conv term =
    #1 (orient_canon_status equality_orientation term)

  (* Normalization below propositions: relation aliases, pushed real_of_int,
     ground total computation, and eta.  Symbolic totalized integer
     arithmetic requires per-translation provenance and is unfolded by the
     CPC strong canonicalizer instead. *)
  val cpc_term_canon_conv =
    compose
      [cpc_alias_conv,
       when_triggered is_total_application
         (dag_rewrite_conv ground_total_conv),
       cpc_alias_conv,
       when_triggered eta_shape (dag_orientation_conv Drule.ETA_CONV)]

  val cpc_operand_canon_conv =
    compose
      [cpc_term_canon_conv,
       reflexive_canon_conv,
       equality_canon_conv,
       (* Reflexive reduction only replaces a Boolean equality by T.  Of the
          term canonicalizer's rules, this can expose only ~T/~F; avoid a
          second ground-arithmetic and eta traversal at every CPC step. *)
       not_clauses_conv,
       reflexive_canon_conv,
       equality_canon_conv]

  (* Preserve the outer equality needed by TRANS and EQ_MP.  Its operands use
     the same recursive orientation as CPC congruence sources, but only the
     structurally neutral Boolean reduction [x = x] -> T; a broad Boolean
     simplifier here could erase the very context a congruence step consumes.
     The semantic order remains deterministic and idempotent. *)
  fun cpc_canon_conv tm =
    if boolSyntax.is_eq tm then
      compose
        [Conv.BINOP_CONV cpc_operand_canon_conv,
         reorient_equality_conv]
        tm
    else
      cpc_operand_canon_conv tm

  fun cpc_canon_rule theorem = Conv.CONV_RULE cpc_canon_conv theorem

  (* Transport a proved normalized assumption [A |- a'] across the
     conversion [|- hyp = hyp'] of an extra hypothesis: when [a'] and [hyp']
     are alpha-equivalent the result is [A |- hyp].  A miss is left to the
     caller's search. *)
  fun transport_hypothesis hyp_conv assumption_thm =
    if Term.aconv (Thm.concl assumption_thm)
         (boolSyntax.rhs (Thm.concl hyp_conv))
    then SOME (Thm.EQ_MP (Thm.SYM hyp_conv) assumption_thm)
    else NONE

  (* An equality to T proves the target directly. Otherwise transport a
     proved premise with the same checked normal form. *)
  fun prove_normalized_assumption conversion premises target =
    let
      val goal = conversion target
      fun match source =
        case transport_hypothesis goal (Conv.CONV_RULE conversion source) of
          SOME theorem => theorem
        | NONE => raise ERR "prove_normalized_assumption"
            "normalized premises differ"
    in Drule.EQT_ELIM goal
       handle Feedback.HOL_ERR _ => Lib.tryfind match premises
    end

  val finite_bag_tm = Term.prim_mk_const {Thy = "bag", Name = "FINITE_BAG"}

  fun is_finite_bag tm =
    Term.is_comb tm andalso
    Library.same_const finite_bag_tm (Term.rator tm)

  fun is_finiteness_head tm =
    Term.same_const pred_setSyntax.finite_tm tm orelse
    Term.same_const finite_bag_tm tm

  fun is_finiteness tm =
    Term.is_comb tm andalso is_finiteness_head (Term.rator tm)

  (* On finite element types every set is finite. A parsed bag literal's
     support is contained in the singleton of its key. *)
  fun finite_collection_leaf tm =
    let
      fun finite_subset bound subset included =
        Thm.MP (Drule.ISPECL [pred_setSyntax.dest_finite (Thm.concl bound),
          subset] pred_setTheory.SUBSET_FINITE_I) (Thm.CONJ bound included)
      fun finite_univ set =
        let val ty = pred_setSyntax.dest_set_type (Term.type_of set)
        in
          if Type.compare (ty, Type.bool) = EQUAL then
            finite_subset cardinalityCoreTheory.FINITE_BOOL set
              (Drule.ISPEC set pred_setTheory.SUBSET_UNIV)
          else if Library.finite_element_type ty then
            Drule.ISPEC set wordsTheory.WORD_FINITE
          else raise Conv.UNCHANGED
        end
      fun bag_support bag set =
        if Library.finite_element_type (bagSyntax.base_type bag) then
          finite_univ set
        else
          let
            val (variable, body) = Term.dest_abs bag
            val (test, _, _) = boolSyntax.dest_cond body
            val (left, key) = boolSyntax.dest_eq test
            val _ = Term.aconv variable left andalso
              not (Term.free_in variable key) orelse raise Conv.UNCHANGED
            val singleton = pred_setSyntax.mk_set [key]
            val rule = finite_subset
              (Drule.ISPEC key pred_setTheory.FINITE_SING) set
            val subset = pred_setSyntax.mk_subset (set, singleton)
            val checked = simpLib.SIMP_PROVE
              (simpLib.++ (boolSimps.bool_ss, numSimps.ARITH_ss))
              [pred_setTheory.SUBSET_DEF, pred_setTheory.IN_SING,
               bagTheory.IN_SET_OF_BAG, bagTheory.BAG_IN, bagTheory.BAG_INN,
               boolTheory.COND_RAND, boolTheory.COND_RATOR,
               boolTheory.COND_EXPAND] subset
          in rule checked end
    in
      if is_finite_bag tm then
        let
          val conversion = Conv.REWR_CONV
            (Conv.GSYM bagTheory.FINITE_SET_OF_BAG) tm
          val set = pred_setSyntax.dest_finite
            (boolSyntax.rhs (Thm.concl conversion))
        in
          Thm.EQ_MP (Thm.SYM conversion) (bag_support (Term.rand tm) set)
        end
      else finite_univ (pred_setSyntax.dest_finite tm)
    end

  (* Each rule asks only about immediate collection operands. Instantiating
     the rule directly avoids the simplifier's conditional rewrite depth. *)
  val finite_collection_rules = Susp.delay (fn () =>
    let
      val facts = [pred_setTheory.FINITE_EMPTY, bagTheory.FINITE_EMPTY_BAG]
      val implications =
        [pred_setTheory.FINITE_INTER, pred_setTheory.FINITE_DIFF,
         bagTheory.FINITE_BAG_INSERT, bagTheory.FINITE_BAG_DIFF,
         bagTheory.BAG_INTER_FINITE]
      val equivalences =
        [pred_setTheory.FINITE_INSERT, pred_setTheory.FINITE_DELETE,
         pred_setTheory.FINITE_UNION, bagTheory.FINITE_BAG_UNION,
         bagTheory.FINITE_BAG_MERGE]
      val from_operands = #2 o Thm.EQ_IMP_RULE o Drule.SPEC_ALL
    in
      List.map (Drule.PART_MATCH (Lib.snd o boolSyntax.strip_imp))
        (List.concat (List.map Drule.IMP_CANON
          (facts @ implications @ List.map from_operands equivalences)))
    end)

  (* Reify finiteness atoms proved by the context or the checked
     collection laws, including atoms below binders and opaque functions. *)
  fun finite_collection_conv premises accepts =
    let
      val facts = Susp.delay (fn () => List.foldl (fn (theorem, known) =>
        let val atom = Thm.concl theorem in
          if is_finiteness atom
          then Redblackmap.insert (known, atom, theorem) else known
        end) (Redblackmap.mkDict (new_term_order ())) premises)
      val rules = Susp.force finite_collection_rules
      val memo = new_pointer_table ()
      fun prove tm =
        SmtPointerTable.memo memo tm (fn () => prove_one tm)
      and prove_one tm =
        (admit_native "finite-collection-atom" tm;
         case Redblackmap.peek (Susp.force facts, tm) of
          SOME theorem => theorem
        | NONE =>
            case Lib.total finite_collection_leaf tm of
              SOME theorem => theorem
            | NONE => Lib.tryfind (apply_rule tm) rules)
      and apply_rule tm select =
        let
          val instance = select tm
          val (premises, _) = boolSyntax.strip_imp (Thm.concl instance)
        in Drule.LIST_MP (List.map prove premises) instance end
      fun at_atom tm =
        if accepts tm then
          (SOME (Drule.EQT_INTRO (prove tm))
           handle error as Feedback.HOL_ERR detail =>
             if SmtResource.is_limit detail
             then raise error else NONE
           | Conv.UNCHANGED => NONE)
        else NONE
      fun descend visit term =
        let
          val (variable, body) = open_conversion_binder term
          fun mentions v hyp = HOLset.member
            (SmtReplayImport.free_variables_dag_using
               (admit_native "canon-binder-hypothesis") hyp, v)
          fun conflicts freshen_if_unknown v theorem =
            let
              val lhs = boolSyntax.lhs (Thm.concl theorem)
              fun conflict hyp = Option.getOpt
                (SmtResource.optional_step_metadata (mentions v) hyp,
                 freshen_if_unknown)
            in
              (HOLset.member (Thm.hypset theorem, lhs) andalso conflict lhs)
              orelse List.exists conflict (Thm.hyp theorem)
            end
          fun close v theorem = close_conversion_binder term v theorem
          (* Retry the body before admitting the hypotheses of a theorem
             selected at the old name. Only a lexical collision retries. *)
          fun finish freshen_if_unknown v theorem =
            if conflicts freshen_if_unknown v theorem then
              let
                val _ = admit_native "canon-binder-opening" term
                val name = #1 (Term.dest_var (Term.genvar (Term.type_of v)))
                val (opened, renamed_body) =
                  open_conversion_binder (Term.rename_bvar name term)
              in Option.mapPartial (finish false opened) (visit renamed_body) end
            else SOME (close v theorem)
        in Option.mapPartial (finish true variable) (visit body)
        end
      val rewrite = new_checked_descending_rewriter descend at_atom
        (fn _ => NONE)
    in fn term =>
      (admit_count_up_to "finite_collection_conv"
         SmtResource.max_bv_replay_term_nodes term;
       case rewrite term of SOME theorem => theorem | NONE => checked_refl term)
    end

  val negation_conv =
    dag_rewrite_conv (Conv.FIRST_CONV (List.map Conv.REWR_CONV
      [integerTheory.INT_NEG_0, integerTheory.INT_NEGNEG,
       realTheory.REAL_NEG_0, realTheory.REAL_NEGNEG]))

  fun normalize_polynomial conv tm =
    compose [cpc_term_canon_conv, negation_conv, conv] tm

  fun normalize_polynomial_function tm =
    let
      val (domain, range) = Type.dom_rng (Term.type_of tm)
      val variable = Term.genvar domain
      val applied = Term.mk_comb (tm, variable)
      val body = polynomial_conv range applied
      val abstraction = Thm.ABS variable body
      val expansion = Term.mk_abs (variable, applied)
      val eta = Drule.ETA_CONV expansion
    in
      Thm.TRANS (Thm.SYM eta) abstraction
    end

  fun polynomial_subterm_conv tm =
    let val ty = Term.type_of tm in
      if is_arith_type ty andalso
         not (List.null (Term.free_vars tm)) then
        polynomial_conv ty tm
      else
        raise Conv.UNCHANGED
    end

  fun arith_poly_norm_conversion target =
    let val ty = Term.type_of target in
      if is_arith_type ty then
        polynomial_conv ty target
      else if Lib.can Type.dom_rng ty then
        normalize_polynomial_function target
      else
        Conv.QCONV (Conv.TOP_DEPTH_CONV polynomial_subterm_conv) target
    end

  fun prove_polynomial_equality target =
    let
      val (left, right) = boolSyntax.dest_eq target
      val ty = Term.type_of left
      val _ = Type.compare (ty, Term.type_of right) = EQUAL orelse
        raise ERR "arith_poly_norm_prove"
          "polynomial equality has different operand types"
      val conv = polynomial_conv ty
      val left_norm = normalize_polynomial conv left
      val right_norm = normalize_polynomial conv right
      val normalized_left = boolSyntax.rhs (Thm.concl left_norm)
      val normalized_right = boolSyntax.rhs (Thm.concl right_norm)
      val _ = Term.aconv normalized_left normalized_right orelse
        raise ERR "arith_poly_norm_prove"
          "polynomial canonical forms differ"
    in
      Thm.TRANS left_norm (Thm.SYM right_norm)
    end

  fun prove_polynomial_proposition prove_cases target =
    let
      (* CPC's polynomial normalizer treats total real division by a
         demonstrably nonzero denominator as ordinary field division.  The
         simplifier discharges only proved nonzero side conditions (notably
         numerals), so the underspecified zero branch remains untouched. *)
      val target_norm =
        if Library.contains_const smt_rdiv_tm target then
          compose
            [cpc_term_canon_conv,
             Conv.TOP_DEPTH_CONV smt_rdiv_nonzero_conv,
             real_div_conv] target
        else cpc_term_canon_conv target
      val normalized = boolSyntax.rhs (Thm.concl target_norm)
      val proof =
        prove_polynomial_equality normalized
        handle Feedback.HOL_ERR _ =>
          prove_cases normalized
    in
      Thm.EQ_MP (Thm.SYM target_norm) proof
    end

  (* The polynomial skeleton of a proposition: its integer and real sums,
     products, differences and negations below its connectives, equations
     and orders.  Other terms are atoms, which polynomial normalization
     does not open.  The tests read a fixed number of nodes and raise
     nothing. *)
  local
    fun headed operators term =
      Term.is_const term andalso
      List.exists (fn operator => Term.same_const operator term) operators
    fun unary operators term =
      Term.is_comb term andalso headed operators (Term.rator term)
    fun binary operators term =
      Term.is_comb term andalso unary operators (Term.rator term)
  in
    fun polynomial term =
      binary [intSyntax.plus_tm, intSyntax.mult_tm, intSyntax.minus_tm,
              realSyntax.plus_tm, realSyntax.mult_tm, realSyntax.minus_tm]
        term orelse
      unary [intSyntax.negate_tm, realSyntax.negate_tm] term
    fun proposition term =
      binary [boolSyntax.equality, boolSyntax.conjunction,
              boolSyntax.disjunction, boolSyntax.implication,
              intSyntax.leq_tm, intSyntax.less_tm, intSyntax.geq_tm,
              intSyntax.greater_tm, realSyntax.leq_tm, realSyntax.less_tm,
              realSyntax.geq_tm, realSyntax.greater_tm] term orelse
      unary [boolSyntax.negation] term

    fun real_polynomial term =
      polynomial term orelse
      binary [realSyntax.div_tm, realSyntax.exp_tm] term orelse
      unary [realSyntax.inv_tm] term
  end

  local
    fun combine operator operand (NONE, NONE) = NONE
      | combine _ operand (SOME theorem, NONE) =
          SOME (Thm.AP_THM theorem operand)
      | combine operator _ (NONE, SOME theorem) =
          SOME (Thm.AP_TERM operator theorem)
      | combine _ _ (SOME left, SOME right) =
          SOME (Thm.MK_COMB (left, right))
  in
    (* |- term = term' by congruence over [normal] of the operands along
       the application spine of [term], or NONE when [normal] changes
       none. *)
    fun operand_congruence normal term =
      let
        val (operator, operand) = Term.dest_comb term
        val spine =
          if Term.is_comb operator then operand_congruence normal operator
          else NONE
      in
        combine operator operand (spine, normal operand)
      end
  end

  (* |- target = target' with each application node of [target] handled
     through [memo node compute], which returns the node's stored result
     or stores and returns [compute node].  A node where [skeleton] holds is
     rebuilt by congruence over its normalized operands and then rewritten
     by QCONV [conv]; any other gets [other normal node], [normal] being
     this memoised recursion.  Each node's theorem is restated on the node
     itself, so that its users compare only their own outer nodes.  NONE
     when [target] stays unchanged. *)
  fun shared_form {skeleton, conv, other, memo} target =
    let
      (* [theorem] with [term] as its left side, which congruence rebuilt
         over operands already restated: ALPHA compares outer nodes only *)
      fun restated term theorem =
        let val left = boolSyntax.lhs (Thm.concl theorem) in
          if Portable.pointer_eq (left, term) then theorem
          else Thm.TRANS (Thm.ALPHA term left) theorem
        end
      fun form term =
        if skeleton term then
          let
            val operands = operand_congruence normal term
            val current = case operands of
                NONE => term
              | SOME theorem => boolSyntax.rhs (Thm.concl theorem)
            val normalized = Conv.QCONV conv current
          in
            SOME (case operands of
                NONE => normalized
              | SOME theorem => Thm.TRANS theorem normalized)
          end
        else other normal term
      and normal term = if Term.is_comb term then memo term node else NONE
      and node term = Option.map (restated term) (form term)
    in
      normal target
    end

  fun shared_polynomial_conv skeleton conv other target =
    let
      val table = new_pointer_table ()
      fun memo term compute =
        SmtPointerTable.memo table term (fn () => compute term)
    in shared_form {skeleton = skeleton, conv = conv, other = other,
                    memo = memo} target end

  (* Whether the tree of the selected skeleton is far larger than its DAG. *)
  fun shared_skeleton inside term =
    let
      fun operands term =
        if inside term then #2 (boolSyntax.strip_comb term) else []
    in
      SmtPointerTable.shared_enough 128 operands
        {hint = SmtReplayImport.pointer_code 16, same = Portable.pointer_eq}
        [term]
    end

  fun shared term = shared_skeleton
    (fn t => polynomial t orelse proposition t) term

  (* Normalizing each operand before its parent keeps expressions such as
     s + s compact when s itself denotes a large shared polynomial. *)
  val real_poly_conv =
    let val normal = Conv.QCONV RealField.REAL_POLY_CONV in
      fn term =>
        if shared_skeleton real_polynomial term then
          case shared_polynomial_conv real_polynomial normal
                 (fn _ => fn _ => NONE) term of
            SOME theorem => theorem
          | NONE => normal term
        else normal term
    end

  fun shared_polynomial_form_under descend target =
    let
      fun conv term = polynomial_conv (Term.type_of term) term
      fun other normal term =
        if descend term then operand_congruence normal term else NONE
    in
      case shared_polynomial_conv polynomial conv other target of
        NONE => raise ERR "shared_polynomial_form" "no polynomial to normalize"
      | SOME theorem =>
          (boolSyntax.rhs (Thm.concl theorem), Thm.EQ_MP (Thm.SYM theorem))
    end

  val shared_polynomial_form = shared_polynomial_form_under proposition

  (* CPC and Z3 use "polynomial normalization" for both expression
     equalities and equivalent arithmetic atoms (including negated order
     relations).  Canonicalize aliases once, use the direct polynomial
     conversion when the target has that shape, and otherwise invoke the
     common proof-producing arithmetic normalizer.  This is intentionally
     one general path: its cost and coverage depend on the input polynomial,
     not on a catalogue of recorded proof shapes. *)
  fun arith_poly_norm_prove prove_cases target =
    let val ty = Term.type_of target in
    if is_arith_type ty then
      polynomial_conv ty target
    else case Lib.total Type.dom_rng ty of
      SOME (_, range) =>
        if is_arith_type range then
          normalize_polynomial_function target
        else
          raise ERR "arith_poly_norm_prove"
            "polynomial function has a non-arithmetic result type"
    | NONE =>
      (* prove_polynomial_proposition normalizes the polynomial skeleton
         of the proposition as a tree.  On a shared skeleton, the small
         proposition of shared_polynomial_form, which handles each shared
         node once, is proved instead; if that form or proof fails, or the
         small proposition is as shared, the target itself is proved, as
         any other. *)
      if not (shared target) then
        prove_polynomial_proposition prove_cases target
      else
        case SOME (shared_polynomial_form target)
             handle Feedback.HOL_ERR _ => NONE of
          NONE => prove_polynomial_proposition prove_cases target
        | SOME (small, back) =>
            if shared small then
              prove_polynomial_proposition prove_cases target
            else
              back (prove_polynomial_proposition prove_cases small)
              handle Feedback.HOL_ERR _ =>
              prove_polynomial_proposition prove_cases target
    end

end
