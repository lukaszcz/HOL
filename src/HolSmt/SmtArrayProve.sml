(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-neutral checked replay support for SMT-LIB ArraysEx lemmas. *)

structure SmtArrayProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtArrayProve"

  fun profile name f x = Profile.profile_with_exn_name name f x

  fun array_fastpath name component prove t =
    Library.require_fastpath component t (profile name prove) t

  (* Restore only hypotheses used by the original contextual theorem.
     Pointwise projection requires a source for every remaining hypothesis. *)
  fun restore_context_facts_using select facts theorem =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      fun restore (hyp, th) =
        if HOLset.member (Thm.hypset th, hyp) then
          (case select (fn fact => order (Thm.concl fact, hyp) = EQUAL)
                  facts of
             SOME fact => Drule.PROVE_HYP fact th
           | NONE => th)
        else th
    in HOLset.foldl restore theorem (Thm.hypset theorem) end

  fun restore_context_facts facts =
    restore_context_facts_using
      (fn matches => fn facts => SOME (Lib.first matches facts)) facts

  fun restore_used_context_facts [] theorem = theorem
    | restore_used_context_facts facts theorem =
        restore_context_facts_using List.find facts theorem

  fun dest_card_lower_bound target =
    let
      val (injected_card, lower) =
        if intSyntax.is_geq target then intSyntax.dest_geq target
        else
          let val (lower, injected_card) = intSyntax.dest_leq target
          in (injected_card, lower) end
      val set = pred_setSyntax.dest_card (intSyntax.dest_injected injected_card)
    in (set, lower) end

  fun is_card_lower_bound target =
    (intSyntax.is_geq target orelse intSyntax.is_leq target) andalso
    (case Lib.total dest_card_lower_bound target of
       SOME (_, lower) => Term.aconv lower intSyntax.zero_tm orelse
         Term.aconv lower intSyntax.one_tm
     | NONE => false)

  fun prove_card_lower_bound premises target =
    let
      val (set, lower) = dest_card_lower_bound target
      val number = pred_setSyntax.mk_card set
      val context = List.map Thm.concl premises
      val theorem =
        if Term.aconv lower intSyntax.zero_tm then
          let
            val n = Term.genvar numSyntax.num
            val proof = Tactical.TAC_PROOF
              (([], intSyntax.mk_geq
                 (Term.mk_comb (intSyntax.int_injection, n), lower)),
               intLib.ARITH_TAC)
          in Thm.INST [{redex = n, residue = number}] proof end
        else
          let
            val _ = Term.aconv lower intSyntax.one_tm orelse
              raise ERR "prove_card_lower_bound"
                "expected cardinality lower bound one"
            fun member_of_set tm =
              case Lib.total pred_setSyntax.dest_in tm of
                SOME (_, member_set) => Term.aconv member_set set
              | NONE => false
            val membership =
              case List.find member_of_set context of
                SOME tm => tm
              | NONE => raise ERR "prove_card_lower_bound"
                  "missing Set membership premise"
            val (element, _) = pred_setSyntax.dest_in membership
            val finite = Tactical.TAC_PROOF
              ((context, pred_setSyntax.mk_finite set),
               bossLib.ASM_SIMP_TAC (bossLib.srw_ss ()) [])
            val s = Term.genvar (Term.type_of set)
            val x = Term.genvar (Term.type_of element)
            val member = pred_setSyntax.mk_in (x, s)
            val nonzero = boolSyntax.mk_neg
              (boolSyntax.mk_eq
                (pred_setSyntax.mk_card s, numSyntax.zero_tm))
            val nonzero_proof = Tactical.TAC_PROOF
              (([member, pred_setSyntax.mk_finite s], nonzero),
               bossLib.METIS_TAC
                 [pred_setTheory.CARD_EQ_0,
                  pred_setTheory.MEMBER_NOT_EMPTY])
            val positive = Tactical.TAC_PROOF
              (([nonzero], intSyntax.mk_geq
                 (Term.mk_comb (intSyntax.int_injection,
                    pred_setSyntax.mk_card s), intSyntax.one_tm)),
               intLib.ARITH_TAC)
            val instantiated = Thm.INST [{redex = s, residue = set},
                 {redex = x, residue = element}]
              (Drule.PROVE_HYP nonzero_proof positive)
          in
            restore_context_facts premises
              (Drule.PROVE_HYP finite instantiated)
          end
    in
      if intSyntax.is_geq target then theorem
      else Conv.CONV_RULE (Conv.REWR_CONV integerTheory.int_ge) theorem
    end

  fun unsupported t =
    raise ERR "array_prove"
      ("unsupported th-lemma shape: theory=array; checked replay is only " ^
       "implemented for function-update select/store/extensionality lemmas; " ^
       "conclusion=" ^ Library.term_to_string t)

  (* A simplification prover that deals with function (i.e., array) updates
     when the indices are integer or word literals. *)
  val (simp_prove_update, retry_prove_update) =
  let
    val word_type = wordsSyntax.mk_word_type Type.alpha
    val x = Term.mk_var ("x", word_type)
    val y = Term.mk_var ("y", word_type)
    val pat = boolSyntax.mk_eq (x, y)
    val simps = simpLib.&& (simpLib.++
      (intSimps.int_ss, simpLib.std_conv_ss {name = "word_EQ_CONV",
        pats = [pat], conv = wordsLib.word_EQ_CONV}),
      [combinTheory.UPDATE_def, boolTheory.EQ_SYM_EQ])
    val prove = simpLib.SIMP_PROVE simps []
    val simplify = simpLib.SIMP_CONV simps []

    (* Use the legacy simpset on each one-store read over the bare array,
       then instantiate that checked conversion at the actual tail. The
       keys are distinct literals and the values are opaque variables, so
       the legacy simplifier has no additional update or value rewrites.
       Hits and duplicate keys keep the original simplification, which
       can use APPLY_UPDATE_THM or UPDATE_EQ. *)
    fun has_three_stores array =
      combinSyntax.is_update_comb array andalso
      combinSyntax.is_update_comb (Term.rand array) andalso
      combinSyntax.is_update_comb (Term.rand (Term.rand array))

    fun canonical_literal term =
      if not (intSyntax.is_int_literal term) then NONE
      else
        let val value = intSyntax.int_of_term term in
          if Term.term_eq term (intSyntax.term_of_int value) then SOME value
          else NONE
        end

    fun read_miss reads updates =
      let
        val (base, query) = Term.dest_comb reads
        val (array, index) = Term.dest_comb updates
      in
        if not (Term.is_var base andalso has_three_stores array andalso
                Term.type_of reads = intSyntax.int_ty) then NONE
        else
          case canonical_literal query of
            NONE => NONE
          | SOME key =>
              if not (Term.term_eq index query) then NONE else
              let
                fun collect tail seen reversed =
                  if not (combinSyntax.is_update_comb tail) then
                    if Term.term_eq tail base then SOME (List.rev reversed)
                    else NONE
                  else
                    let val ((index, value), rest) =
                      combinSyntax.dest_update_comb tail
                    in
                      if not (Term.is_var value) then NONE
                      else case canonical_literal index of
                        NONE => NONE
                      | SOME written =>
                          if Arbint.compare (written, key) = EQUAL orelse
                             HOLset.member (seen, written) then NONE
                          else collect rest (HOLset.add (seen, written))
                            ((index, value, rest) :: reversed)
                    end
                fun peel ((index, value, rest), theorem) =
                  let
                    val updated = Term.mk_comb
                      (combinSyntax.mk_update (index, value), base)
                    val step = simplify (Term.mk_comb (updated, query))
                    val instance =
                      Thm.INST [{redex = base, residue = rest}] step
                  in Thm.TRANS theorem instance end
              in
                Option.map
                  (fn chain => List.foldl peel (Thm.REFL updates) chain)
                  (collect array (HOLset.empty Arbint.compare) [])
              end
      end

    fun normalize target =
      if not (boolSyntax.is_eq target) then NONE
      else
        let val (left,right) = boolSyntax.dest_eq target in
          if not (Term.is_comb left andalso Term.is_comb right) then NONE
          else case read_miss right left of
            SOME eq => SOME (Thm.AP_THM
              (Thm.AP_TERM (Term.rator (Term.rator target)) eq) right)
          | NONE => Option.map (Thm.AP_TERM (Term.rator target))
              (read_miss left right)
        end
    fun prove_normalized equality =
      Thm.EQ_MP (Thm.SYM equality)
        (prove (boolSyntax.rhs (Thm.concl equality)))
    fun compact target =
      Option.map prove_normalized (normalize target)
      handle Feedback.HOL_ERR _ => NONE
    fun retry target =
      case compact target of
        NONE => prove target
      | SOME theorem => theorem
  in
    (prove, retry)
  end

  (* Keep replay support indexed by the operator that occurs in the goal.
     Besides avoiding an ever-growing global simp set, this table is an
     executable statement of which native Set operators checked replay
     supports. *)
  val set_fact_table = [
    ("IN", pred_setSyntax.in_tm, [pred_setTheory.SPECIFICATION]),
    ("SING", pred_setSyntax.sing_tm, [pred_setTheory.SING_DEF]),
    ("INSERT", pred_setSyntax.insert_tm,
      [pred_setTheory.IN_INSERT, pred_setTheory.IN_SING]),
    ("DELETE", pred_setSyntax.delete_tm,
      [pred_setTheory.IN_DELETE, pred_setTheory.DELETE_DEF]),
    ("UNION", pred_setSyntax.union_tm,
      [pred_setTheory.IN_UNION, pred_setTheory.UNION_COMM,
       pred_setTheory.INSERT_UNION]),
    ("INTER", pred_setSyntax.inter_tm, [pred_setTheory.IN_INTER]),
    ("DIFF", pred_setSyntax.diff_tm,
      [pred_setTheory.IN_DIFF, pred_setTheory.DIFF_EQ_EMPTY]),
    ("COMPL", pred_setSyntax.compl_tm, [pred_setTheory.IN_COMPL]),
    ("SUBSET", pred_setSyntax.subset_tm, [pred_setTheory.SUBSET_DEF]),
    ("EMPTY", pred_setSyntax.empty_tm,
      [pred_setTheory.NOT_IN_EMPTY, pred_setTheory.EMPTY_applied]),
    ("UNIV", pred_setSyntax.univ_tm, [pred_setTheory.UNIV_applied]),
    ("CARD", pred_setSyntax.card_tm,
      [pred_setTheory.CARD_SING, pred_setTheory.CARD_EMPTY,
       pred_setTheory.CARD_INSERT, pred_setTheory.CARD_UNION]),
    ("CHOICE", pred_setSyntax.choice_tm, [pred_setTheory.CHOICE_SING]),
    ("FINITE", pred_setSyntax.finite_tm,
      [pred_setTheory.FINITE_EMPTY, pred_setTheory.FINITE_INSERT,
       pred_setTheory.FINITE_UNION, pred_setTheory.FINITE_DELETE])
  ]

  (* Whether the array prover decides the equality of two applications of
     the operator from that of their arguments: an update, or a set given by
     its members. *)
  fun decides t =
    let val head = #1 (boolSyntax.strip_comb t) in
      List.exists (Term.same_const head)
        [Term.prim_mk_const {Thy = "combin", Name = "UPDATE"},
         pred_setSyntax.in_tm, pred_setSyntax.insert_tm,
         pred_setSyntax.delete_tm, pred_setSyntax.union_tm,
         pred_setSyntax.inter_tm, pred_setSyntax.diff_tm,
         pred_setSyntax.compl_tm, pred_setSyntax.subset_tm,
         pred_setSyntax.empty_tm, pred_setSyntax.univ_tm]
    end

  fun set_rewrites_for t =
    [pred_setTheory.EXTENSION,
     pred_setTheory.SPECIFICATION,
     pred_setTheory.EMPTY_applied,
     pred_setTheory.NOT_IN_EMPTY,
     boolTheory.FUN_EQ_THM] @
    Library.goal_directed_rewrites set_fact_table t

  (* Replay heaps load without a current theory; derive these rules on use. *)
  val set_update_conv = Susp.delay (fn () =>
    let
      val element = Type.alpha
      val x = Term.mk_var ("x", element)
      val s = Term.mk_var ("s", Type.--> (element, Type.bool))
      val applied = List.map
        (Rewrite.PURE_REWRITE_RULE [pred_setTheory.SPECIFICATION])
        [pred_setTheory.IN_INSERT, pred_setTheory.IN_DELETE]
      fun prove (left, right) = Drule.GEN_ALL
        (Tactical.TAC_PROOF (([], boolSyntax.mk_eq (left, right)),
          Tactical.THEN
            (Tactic.CONV_TAC (Conv.REWR_CONV boolTheory.FUN_EQ_THM),
             Tactical.THEN (Tactic.GEN_TAC,
               Tactical.THEN
                 (Rewrite.PURE_REWRITE_TAC
                    (applied @ [combinTheory.APPLY_UPDATE_THM,
                      pred_setTheory.EMPTY_DEF, pred_setTheory.UNIV_DEF,
                      combinTheory.K_THM]),
                  Tactical.THEN
                    (Tactic.CONV_TAC (Conv.DEPTH_CONV Thm.BETA_CONV),
                     Tactical.THEN
                       (Tactical.REPEAT boolLib.COND_CASES_TAC,
                        bossLib.ASM_SIMP_TAC boolSimps.bool_ss
                          [boolTheory.EQ_SYM_EQ])))))))
      fun update value = Term.mk_comb (combinSyntax.mk_update (x, value), s)
      val equations = List.map prove
        [(pred_setSyntax.mk_insert (x, s), update boolSyntax.T),
         (pred_setSyntax.mk_delete (s, x), update boolSyntax.F),
         (pred_setSyntax.mk_empty element,
          combinSyntax.mk_K_1 (boolSyntax.F, element)),
         (pred_setSyntax.mk_univ element,
          combinSyntax.mk_K_1 (boolSyntax.T, element))]
      val diff_applied = Rewrite.PURE_REWRITE_RULE
        [pred_setTheory.SPECIFICATION] pred_setTheory.IN_DIFF
    in
      Conv.QCONV (Conv.THENC
        (Rewrite.PURE_REWRITE_CONV
           (pred_setTheory.SPECIFICATION :: pred_setTheory.SUBSET_applied ::
            diff_applied :: equations),
         Conv.DEPTH_CONV Thm.BETA_CONV))
    end)

  val set_echo_heads =
    [pred_setSyntax.in_tm, pred_setSyntax.insert_tm, pred_setSyntax.delete_tm,
     pred_setSyntax.empty_tm, pred_setSyntax.univ_tm, pred_setSyntax.subset_tm,
     pred_setSyntax.diff_tm]

  fun is_set_echo_node tm =
    if Term.is_const tm then List.exists (Term.same_const tm) set_echo_heads
    else (combinSyntax.is_update_comb tm orelse combinSyntax.is_K_1 tm) andalso
         pred_setSyntax.is_set_type (Term.type_of tm)

  (* Match a HOL set and its Boolean array spelling under any common
     surrounding context, including binders and uninterpreted applications. *)
  fun set_assumption premises target =
    SmtReplayCanon.prove_normalized_assumption
      (SmtReplayCanon.compose
        [Susp.force set_update_conv, Rewrite.REWRITE_CONV []])
      premises target

  val existential_singleton_choice =
    let
      val definition = Drule.SPEC_ALL pred_setTheory.SING_DEF
      val singleton = boolSyntax.lhs (Thm.concl definition)
    in Thm.TRANS (Thm.SYM definition)
      (Conv.REWR_CONV HolSmtTheory.sing_choice singleton) end

  fun prove_set_with prove t =
    let
      val rewrites = set_rewrites_for t
      fun singleton_def theorem =
        Term.aconv (Thm.concl theorem) (Thm.concl pred_setTheory.SING_DEF)
    in
      prove rewrites t
      handle error as Feedback.HOL_ERR _ =>
        case List.partition singleton_def rewrites of
          ([], _) => raise error
        | (_, common) => prove
            (HolSmtTheory.sing_choice :: existential_singleton_choice ::
             common) t
    end

  val set_simp_prove = prove_set_with (simpLib.SIMP_PROVE boolSimps.bool_ss)

  fun with_replay_budget label prove t =
    SmtResource.with_resource_step_time "Array" label
      (fn t =>
        (SmtResource.check_nodes label SmtResource.term_nodes_up_to
           SmtResource.max_bitblast_term_nodes t;
         prove t)) t

  fun propositional_prove t =
    let val (closed, back) = SmtCongruence.close_equalities (fn _ => true) t
    in back (SmtCongruence.propositional_prove closed) end

  fun propositional_tac (asms, target) context =
    let
      val theorem = propositional_prove (boolSyntax.list_mk_imp (asms, target))
    in
      Tactic.ACCEPT_TAC (Drule.LIST_MP (List.map Thm.ASSUME asms) theorem)
        (asms, target) context
    end

  val set_extensional_prove = prove_set_with (fn rewrites => fn t =>
    Tactical.default_prover (t,
      Tactical.THEN
        (bossLib.RW_TAC (bossLib.srw_ss ()) rewrites, propositional_tac)))

  fun is_set_syntax tm =
    pred_setSyntax.is_in tm orelse
    (Term.is_const tm andalso #Thy (Term.dest_thy_const tm) = "pred_set")

  fun has_set_term t = SmtResource.contains is_set_syntax t

  (* A Z3 Set is an Array with Bool range, so a pointwise map lemma can
     contain only free Set variables and applications, without any native
     [pred_set] syntax.  Such a variable is enough for the array prover's
     local admission; do not use it for CPC trust classification, where a
     higher-order equality constant can otherwise look Set-shaped. *)
  fun is_set_variable tm =
    Term.is_var tm andalso pred_setSyntax.is_set_type (Term.type_of tm)

  fun has_set_variable t = SmtResource.contains is_set_variable t

  (* A minimal, array-oriented simpset for the RW_TAC-based provers below.
     It deliberately avoids the general arithmetic decision procedures that
     srw_ss() pulls in (the source of nonlinear-arithmetic blowups), while
     still reducing literal integer/word indices so that select/store lemmas
     over concrete indices normalize.  Built from bool_ss plus the explicit
     array rewrites, a num reducer, and a word-equality conv. *)
  val array_ss =
  let
    val word_type = wordsSyntax.mk_word_type Type.alpha
    val x = Term.mk_var ("x", word_type)
    val y = Term.mk_var ("y", word_type)
    val pat = boolSyntax.mk_eq (x, y)
  in
    simpLib.++ (simpLib.++ (simpLib.++
      (boolSimps.bool_ss, numSimps.REDUCE_ss),
      intSimps.INT_REDUCE_ss),
      simpLib.std_conv_ss {name = "word_EQ_CONV",
        pats = [pat], conv = wordsLib.word_EQ_CONV})
  end

  val integer_atoms =
    [integerTheory.int_ge, integerTheory.int_gt, integerTheory.int_le,
     integerTheory.int_sub, Conv.GSYM integerTheory.INT_NEG_MINUS1,
     integerTheory.INT_LT_ANTISYM, integerTheory.INT_NEG_LT0,
     integerTheory.INT_NEG_GT0, integerTheory.INT_NEGNEG,
     HolSmtTheory.COND_NEG]

  fun general_array_prove t =
    let
      val ordered = boolSyntax.is_eq t andalso SmtResource.exists_dag
        (fn u =>
          boolSyntax.is_cond u andalso Term.type_of u = intSyntax.int_ty)
        t
      val rewrites = [combinTheory.UPDATE_def, combinTheory.APPLY_UPDATE_THM,
                      boolTheory.EQ_SYM_EQ, boolTheory.FUN_EQ_THM]
      fun prove finish goal = Tactical.default_prover (goal,
        Tactical.THEN (bossLib.RW_TAC array_ss rewrites, finish))
    in
      if ordered then
        let
          val normalized = simpLib.SIMP_CONV array_ss integer_atoms t
          val finish = Tactical.THEN (Tactical.TRY
            (bossLib.ASM_SIMP_TAC array_ss integer_atoms),
            Tactical.ORELSE (propositional_tac, intLib.ARITH_TAC))
        in Thm.EQ_MP (Thm.SYM normalized)
             (prove finish (boolSyntax.rhs (Thm.concl normalized)))
        end
      else prove propositional_tac t
    end

  val quantified_simplify =
    let
      open boolTheory
      (* The standard Boolean simpset can fold a disjunction back into
         an implication. Run the directed NNF laws before that simpset. *)
      val nnf = Rewrite.PURE_REWRITE_TAC
        [IMP_DISJ_THM, NOT_FORALL_THM, NOT_EXISTS_THM, DE_MORGAN_THM]
      val simplify = simpLib.SIMP_TAC boolSimps.bool_ss
        [simpLib.AC CONJ_ASSOC CONJ_COMM, simpLib.AC DISJ_ASSOC DISJ_COMM,
         integerTheory.int_ge]
    in
      fn t => Tactical.default_prover (t, Tactical.THEN (nnf, simplify))
    end

  (* Normalization of quantified Boolean formulas stays local to the
     existing array ladder, whose predicate applications can be opaque. *)
  fun general_prove t =
    (if boolSyntax.is_eq t andalso
        Term.type_of (boolSyntax.lhs t) = Type.bool andalso
        SmtResource.exists_dag
          (fn s => boolSyntax.is_forall s orelse boolSyntax.is_exists s) t then
       quantified_simplify t
       handle Feedback.HOL_ERR _ => general_array_prove t
     else general_array_prove t)
    handle Conv.UNCHANGED =>
      raise ERR "general_prove" "array normalization made no change"

  val update_tm = Term.prim_mk_const {Thy = "combin", Name = "UPDATE"}
  val const_array_tm = Term.prim_mk_const {Thy = "combin", Name = "K"}

  fun specialise theorem =
    Library.specialised_law (Drule.GEN_ALL theorem)

  fun instance law = Library.law_specl law

  fun thm_rhs theorem = boolSyntax.rhs (Thm.concl theorem)

  val set_reads =
    let
      open pred_setTheory pred_setSyntax
      fun applied th =
        specialise (Rewrite.PURE_REWRITE_RULE [SPECIFICATION] th)
      val insert = applied IN_INSERT
      val delete = applied IN_DELETE
      val compl = applied IN_COMPL
      fun binary theorem =
        let val law = applied theorem
        in fn ([s, t], j) => instance law [s, t, j]
            | _ => raise Conv.UNCHANGED
        end
      fun constant theorem =
        let val law = specialise theorem
        in fn ([], j) => instance law [j]
            | _ => raise Conv.UNCHANGED
        end
    in
      [(insert_tm, fn ([x, s], j) => instance insert [j, x, s]
                    | _ => raise Conv.UNCHANGED),
       (delete_tm, fn ([s, x], j) => instance delete [s, j, x]
                    | _ => raise Conv.UNCHANGED),
       (union_tm, binary IN_UNION), (inter_tm, binary IN_INTER),
       (diff_tm, binary IN_DIFF),
       (compl_tm, fn ([s], j) => instance compl [j, s]
                   | _ => raise Conv.UNCHANGED),
       (empty_tm, constant EMPTY_applied), (univ_tm, constant UNIV_applied)]
    end

  val update_read = specialise combinTheory.APPLY_UPDATE_THM
  val update_hit = specialise combinTheory.UPDATE_APPLY1
  val const_read = specialise combinTheory.K_THM
  val cond_read = specialise boolTheory.COND_RATOR
  val eq_at_choice = specialise HolSmtTheory.smt_array_eq_at_choice
  val cond_eq_left = specialise HolSmtTheory.smt_cond_eq_left
  val cond_eq_right = specialise HolSmtTheory.smt_cond_eq_right
  val membership = specialise pred_setTheory.SPECIFICATION
  val subset = specialise pred_setTheory.SUBSET_INTER_ABSORPTION
  fun last_clause th =
    let val (vs, law) = Library.specialised_law th
    in (vs, List.last (Drule.CONJUNCTS law)) end
  val or_idem = last_clause boolTheory.OR_CLAUSES
  val and_idem = last_clause boolTheory.AND_CLAUSES

  fun function_type t = Lib.total Type.dom_rng (Term.type_of t)

  fun constructor head =
    Term.same_const head update_tm orelse
    Term.same_const head const_array_tm orelse
    Term.same_const head pred_setSyntax.gspec_tm orelse
    List.exists (fn (operator, _) => Term.same_const head operator) set_reads

  fun select_read order t =
    let
      val (f, j) = Term.dest_comb t
    in
      if combinSyntax.is_update_comb f then
        let val ((i, v), a) = combinSyntax.dest_update_comb f in
          if order (i, j) = EQUAL then instance update_hit [i, v, a]
          else instance update_read [a, i, v, j]
        end
      else if Term.is_abs f then Thm.Beta (Thm.REFL t)
      else if boolSyntax.is_cond f then
        let val (b, l, r) = boolSyntax.dest_cond f in
          instance cond_read [b, l, r, j]
        end
      else
        let val (head, args) = boolSyntax.strip_comb f in
          if Term.same_const head const_array_tm then
            (case args of [v] => instance const_read [v, j]
             | _ => raise Conv.UNCHANGED)
          else if Term.same_const head pred_setSyntax.gspec_tm then
            let
              val x = Term.genvar (Term.type_of j)
              val theorem = Thm.INST [{redex = x, residue = j}]
                (pred_setLib.SET_SPEC_CONV (pred_setSyntax.mk_in (x, f)))
            in Thm.TRANS (Thm.SYM (instance membership [f, j])) theorem end
          else case List.find (fn (operator, _) =>
                        Term.same_const head operator) set_reads of
            SOME (_, prove) => prove (args, j)
          | NONE => raise Conv.UNCHANGED
        end
    end

  type pointwise_rules =
    {rewrite : Conv.conv option,
     constructor : Term.term -> bool,
     parts : Term.term -> (Term.term option * Term.term list) option}

  val no_extra_rules : pointwise_rules =
    {rewrite = NONE, constructor = fn _ => false, parts = fn _ => NONE}

  (* Lower each observed read through its store, set constructor, or
     abstraction. Memoize the conversion at both the source node and the
     read, including the observations introduced by a law. *)
  fun read_normalizer rewrite =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      fun new_pairs () = SmtPointerTable.new
        {hint = fn (f, x) => Word.+ (SmtResource.pointer_code f,
                                     SmtResource.pointer_code x),
         initial = 31, plateau = 4093}
      fun same_pair ((f, x), (g, y)) =
        Portable.pointer_eq (f, g) andalso Portable.pointer_eq (x, y)
      val reads = new_pairs ()
      val comparisons = new_pairs ()
      val steps = SmtReplayCanon.new_pointer_table ()
      val rebuilt = SmtReplayCanon.new_pointer_table ()
      fun exposed t = List.mapPartial Lib.I
        [SmtPointerTable.lookup steps t, SmtPointerTable.lookup rebuilt t]
      fun idempotent dest theorem t =
        let val (l, r) = dest t in
          if order (l, r) = EQUAL then instance theorem [l]
          else raise Conv.UNCHANGED
        end
      fun array_law t =
        if pred_setSyntax.is_in t then
          let val (j, f) = pred_setSyntax.dest_in t
          in instance membership [f, j] end
        else if pred_setSyntax.is_subset t then
          let val (l, r) = pred_setSyntax.dest_subset t
          in instance subset [l, r] end
        else if boolSyntax.is_eq t then
          let
            val (l, r) = boolSyntax.dest_eq t
            fun branch law conditional other =
              let val (p, x, y) = boolSyntax.dest_cond conditional in
                instance law [p, x, y, other]
              end
          in
            if order (l, r) = EQUAL then Drule.EQT_INTRO (Thm.REFL l)
            else if Option.isSome (function_type l) then raise Conv.UNCHANGED
            else if boolSyntax.is_cond l then branch cond_eq_left l r
            else if boolSyntax.is_cond r then branch cond_eq_right r l
            else raise Conv.UNCHANGED
          end
        else if boolSyntax.is_disj t then
          idempotent boolSyntax.dest_disj or_idem t
        else if boolSyntax.is_conj t then
          idempotent boolSyntax.dest_conj and_idem t
        else select_read order t
      val law = case rewrite of NONE => array_law
        | SOME reduce => fn t => reduce t handle Conv.UNCHANGED => array_law t
      val seen = SmtReplayCanon.new_pointer_table ()
      fun visit t = SmtPointerTable.memo seen t (fn () =>
        if boolSyntax.is_select t then NONE
        else if Term.is_abs t then
          let val (v, body) = Term.dest_abs t in
            Option.map (Thm.ABS v) (visit body)
          end
        else if Term.is_comb t then
          (* Peel a read before walking the unevaluated array operand.
             Use the same memo when a rewritten operator exposes a read. *)
          (case read t of
             SOME theorem => SOME theorem
           | NONE =>
               let
                 val (f, x) = Term.dest_comb t
                 val below = case (visit f, visit x) of
                     (NONE, NONE) => NONE
                   | (SOME feq, NONE) => SOME (Thm.AP_THM feq x)
                   | (NONE, SOME xeq) => SOME (Thm.AP_TERM f xeq)
                   | (SOME feq, SOME xeq) => SOME (Thm.MK_COMB (feq, xeq))
                 fun follow theorem =
                   let
                     val next = thm_rhs theorem
                     val () = SmtPointerTable.insert rebuilt t next
                   in case read next of NONE => theorem
                      | SOME result => Thm.TRANS theorem result
                   end
               in Option.map follow below end)
        else NONE)
      and read t =
        let
          (* A split builds new equality spines over existing operands. *)
          val (table, operands) =
            if boolSyntax.is_eq t then (comparisons, boolSyntax.dest_eq t)
            else (reads, Term.dest_comb t)
          val conversion = SmtPointerTable.memo_with same_pair table
            operands (fn () =>
              (let
                 val equation = law t
                 val raw = thm_rhs equation
               in SOME (raw, case visit raw of NONE => equation
                            | SOME rest => Thm.TRANS equation rest) end
               handle Conv.UNCHANGED => NONE
                    | Feedback.HOL_ERR _ => NONE))
        in
          Option.map (fn (raw, theorem) =>
            (SmtPointerTable.insert steps t raw;
             SmtReplayTermBridge.exact_left t theorem)) conversion
        end

    in (visit, exposed) end

  (* An opaque curried read can expose a series of intermediate equality
     names, each used only to pass agreement to the next argument. Compose
     the checked implications or equivalences before sending the goal to
     the scalar provers. Names used in the goal or inside another atom
     keep their observations. Branches keep their shared intermediate. *)
  fun compact_observations names view facts =
    let
      datatype relation = Implies | Equivalent
      type edge = {left : Term.term, right : Term.term, relation : relation,
                   theorem : Thm.thm, index : int}
      val order = SmtSkeletonProve.new_semantic_order ()
      val terms = HOLset.empty order
      val anonymous = List.foldl (fn ((v, t), found) =>
        if boolSyntax.is_eq t andalso
           Option.isSome (function_type (boolSyntax.lhs t)) then
          HOLset.add (found, v)
        else found) terms names
      val protected = ref terms
      val seen = SmtReplayCanon.new_pointer_table ()
      fun protect t =
        if not (SmtPointerTable.mark seen t) then ()
        else if Term.is_comb t then
          (protect (Term.rator t); protect (Term.rand t))
        else if HOLset.member (anonymous, t) then
          protected := HOLset.add (!protected, t)
        else ()
      val () = protect view
      val pairs = Lib.pair_compare (order, order)
      val equivalent = ref (HOLset.empty pairs)
      fun classify ((t, theorem), (index, records)) =
        let
          fun add relation (left, right) =
            (if relation = Equivalent then
               equivalent := HOLset.add (!equivalent, (left, right))
             else ();
             if Term.is_var left then () else protect left;
             if Term.is_var right then () else protect right;
             (index + 1,
              (SOME {left = left, right = right, relation = relation,
                     theorem = theorem, index = index},
               (t, theorem)) :: records))
        in
          if boolSyntax.is_imp_only t then
            add Implies (boolSyntax.dest_imp_only t)
          else if boolSyntax.is_eq t andalso
                  Term.type_of (boolSyntax.lhs t) = Type.bool then
            add Equivalent (boolSyntax.dest_eq t)
          else (protect t; (index, (NONE, (t, theorem)) :: records))
        end
      val (count, reversed) = List.foldl classify (0, []) facts
      fun redundant ({left, right, relation, ...} : edge) =
        relation = Implies andalso HOLset.member (!equivalent, (left, right))
      val records = List.filter (fn (edge, _) =>
        case edge of SOME e => not (redundant e) | NONE => true)
        (List.rev reversed)
      val incoming = ref (Redblackmap.mkDict order)
      val outgoing = ref (Redblackmap.mkDict order)
      fun attach table term edge =
        table := Redblackmap.insert (!table, term,
          edge :: Option.getOpt (Redblackmap.peek (!table, term), []))
      val () = List.app (fn (edge, _) =>
        case edge of NONE => ()
        | SOME (e as {left, right, ...}) =>
            (attach incoming right e; attach outgoing left e)) records
      fun adjacent select relation t =
        if not (HOLset.member (anonymous, t)) orelse
           HOLset.member (!protected, t) then NONE
        else
          case (Redblackmap.peek (!incoming, t),
                Redblackmap.peek (!outgoing, t)) of
            (SOME [a], SOME [b]) =>
              if #relation a = relation andalso #relation b = relation
              then SOME (select (a, b)) else NONE
          | _ => NONE
      val used = Array.array (count, false)
      fun compose Equivalent first next =
            Thm.TRANS first
              (SmtReplayTermBridge.exact_left (thm_rhs first) next)
        | compose Implies first next =
            let val premise = #1 (boolSyntax.dest_imp (Thm.concl first)) in
              Thm.DISCH premise (SmtReplayTermBridge.match_mp next
                (Thm.MP first (Thm.ASSUME premise)))
            end
      fun follow ({left, right, relation, theorem, index} : edge) =
        let
          val () = Array.update (used, index, true)
          fun finish right th =
            case adjacent #2 relation right of
              SOME e => if Array.sub (used, #index e) then (right, th)
                        else (Array.update (used, #index e, true);
                              finish (#right e)
                                (compose relation th (#theorem e)))
            | NONE => (right, th)
          val (end_term, proof) = finish right theorem
          val make = case relation of Implies => boolSyntax.mk_imp
                                     | Equivalent => boolSyntax.mk_eq
        in (make (left, end_term), proof) end
      fun root ((NONE, fact), found) = fact :: found
        | root ((SOME (e as {left, relation, ...}), _), found) =
            if Option.isSome (adjacent #1 relation left) then found
            else follow e :: found
      val chains = List.foldl root [] records
      fun remaining ((SOME {index, ...}, fact), found) =
            if Array.sub (used, index) then found else fact :: found
        | remaining ((NONE, _), found) = found
    in List.rev (List.foldl remaining chains records) end

  (* A function equation is represented by a truth variable. At every
     observed index, agreement follows from that variable. At its own
     fresh index, agreement is equivalent to that variable, so this also
     handles negative occurrences in arbitrary Boolean contexts.

     Names are local to the reduced goal. The inverse substitutes their
     source terms and applies the observation theorems. Observe a
     function-valued read in turn at its smaller range type. *)
  fun reduce_body (rules : pointwise_rules) congruences target =
    let
      val (normalize, exposed) = read_normalizer (#rewrite rules)
      fun owned head = constructor head orelse #constructor rules head
      val normal = normalize target
      val term = case normal of NONE => target
                | SOME th => boolSyntax.rhs (Thm.concl th)
      val order = SmtSkeletonProve.new_semantic_order ()
      val terms = ref (Redblackmap.mkDict order)
      val witnesses = SmtReplayCanon.new_pointer_table ()
      val seen = SmtReplayCanon.new_pointer_table ()
      val names = ref []
      val indices = ref (Redblackmap.mkDict Type.compare)
      val array_heads = ref (HOLset.empty order)
      val equations = ref (HOLset.empty order)
      val challenged = ref (HOLset.empty order)
      val positives = ref (HOLset.empty order)
      val active = ref (HOLset.empty order)
      val projections = ref []
      val challenges = ref []
      val heights = ref (Redblackmap.mkDict Type.compare)
      val facts = ref []

      fun fresh source =
        let val v = Term.genvar (Term.type_of source) in
          names := (v, source) :: !names;
          v
        end

      fun name source =
        case Redblackmap.peek (!terms, source) of
          SOME v => v
        | NONE =>
            let val v = fresh source in
              terms := Redblackmap.insert (!terms, source, v);
              v
            end

      fun height ty =
        case Redblackmap.peek (!heights, ty) of
          SOME n => n
        | NONE =>
            let
              val n = case Lib.total Type.dom_rng ty of
                NONE => 0
              | SOME (dom, rng) => 1 + Int.max (height dom, height rng)
            in heights := Redblackmap.insert (!heights, ty, n); n end

      type trail = (int * int) list
      datatype observation =
          Source | Challenge of int | Projection of int * int * trail
      type equation =
        {rank : int, origin : int, support : trail, source : bool,
         formula : Term.term, left : Term.term, right : Term.term}
      val serial = ref 0
      val edges = ref (Redblackmap.mkDict order :
                        (Term.term, equation list) Redblackmap.dict)
      val demands = ref (Redblackmap.mkDict order :
        (Term.term, (Term.term, trail list) Redblackmap.dict) Redblackmap.dict)
      val related = ref (Redblackmap.mkDict order)
      val related_nodes = SmtReplayCanon.new_pointer_table ()
      val work = ref ([] : (equation * Term.term * trail) list)
      val instances =
        ref (Redblackmap.mkDict (Lib.pair_compare (order, order)))

      fun get table key fallback =
        Option.getOpt (Redblackmap.peek (table, key), fallback)

      (* A shorter dependency trail can specialize every source that a
         longer one can. Retain only the incomparable trails for a read. *)
      fun subsumes trail other = List.all (fn x => Lib.mem x other) trail
      fun add_trail trail trails =
        if List.exists (fn old => subsumes old trail) trails then NONE
        else SOME (trail :: List.filter (not o subsumes trail) trails)

      fun enqueue equation index trail =
        work := (equation, index, trail) :: !work

      fun demand endpoint index trail =
        let
          val args = get (!demands) endpoint (Redblackmap.mkDict order)
        in
          case add_trail trail (get args index []) of
            NONE => ()
          | SOME trails =>
              (demands := Redblackmap.insert (!demands, endpoint,
                 Redblackmap.insert (args, index, trails));
               List.app (fn equation => enqueue equation index trail)
                 (get (!edges) endpoint []);
               HOLset.app (fn other => demand other index trail)
                 (get (!related) endpoint (HOLset.empty order)))
        end

      fun normalized t = case normalize t of NONE => t | SOME eq => thm_rhs eq

      fun for_demands endpoint f =
        Redblackmap.app (fn (index, trails) => List.app (f index) trails)
          (get (!demands) endpoint (Redblackmap.mkDict order))

      fun constructor_parts t =
        let
          fun keyed (j, a) = SOME (SOME j, [a])
          fun both (a, b) = SOME (NONE, [a, b])
        in
          if combinSyntax.is_update_comb t then
            let val ((j, _), a) = combinSyntax.dest_update_comb t
            in keyed (j, a) end
          else if pred_setSyntax.is_insert t then
            keyed (pred_setSyntax.dest_insert t)
          else if pred_setSyntax.is_delete t then
            let val (a, j) = pred_setSyntax.dest_delete t in keyed (j, a) end
          else if pred_setSyntax.is_union t then
            both (pred_setSyntax.dest_union t)
          else if pred_setSyntax.is_inter t then
            both (pred_setSyntax.dest_inter t)
          else if pred_setSyntax.is_diff t then
            both (pred_setSyntax.dest_diff t)
          else if pred_setSyntax.is_compl t then
            SOME (NONE, [pred_setSyntax.dest_compl t])
          else if boolSyntax.is_cond t then
            let val (_, a, b) = boolSyntax.dest_cond t in both (a, b) end
          else #parts rules t
        end

      (* A read reads through a store or an ordinary set constructor at
         the same index. The analogous dependency is explicit in a lambda
         body when its bound variable is passed unchanged to a free array.
         Share demands across these links without assuming array equality. *)
      fun link_reads t =
        if not (SmtPointerTable.mark related_nodes t) then ()
        else
          let
            fun lambda t =
              let
                val (v, body) = Term.dest_abs t
                val seen = SmtReplayCanon.new_pointer_table ()
                fun scan u found =
                  if not (SmtPointerTable.mark seen u) orelse
                     not (Term.is_comb u) orelse boolSyntax.is_select u then
                    found
                  else
                    let
                      val (f, x) = Term.dest_comb u
                      val rest = scan f (scan x found)
                    in
                      if Term.term_eq v x andalso
                         not (SmtResource.exists_dag (Term.term_eq v) f)
                      then HOLset.add (rest, f) else rest
                    end
              in HOLset.listItems (scan body (HOLset.empty order)) end
            val sources =
              case constructor_parts t of SOME (_, arrays) => arrays
              | NONE => if Term.is_abs t then lambda t else []
            fun connect raw =
              let
                val u = normalized raw
                fun add a b = related := Redblackmap.insert (!related, a,
                  HOLset.add (get (!related) a (HOLset.empty order), b))
              in
                add t u; add u t;
                link_reads u;
                for_demands t (demand u);
                for_demands u (demand t)
              end
          in List.app connect sources end

      fun link (item as {left, right, ...} : equation) =
        let
          fun add endpoint =
            (link_reads endpoint;
             edges := Redblackmap.insert (!edges, endpoint,
               item :: get (!edges) endpoint []);
             for_demands endpoint (enqueue item))
        in add left; add right end

      fun register role positive formula l r =
        let
          val rank = height (Term.type_of l)
          val admitted = case role of Source => true
                     | Challenge level => rank < level
                     | Projection (_, level, _) => rank < level
          val seek_witness = case role of Projection _ => false | _ => true
          fun item () =
            let
              val (origin, support) = case role of
                  Projection (origin, level, trail) =>
                    (origin, (origin, level) :: trail)
                | _ => (serial := !serial + 1; (!serial, []))
            in {rank = rank, origin = origin, support = support,
                source = (case role of Source => true | _ => false),
                formula = formula, left = l, right = r} end
          fun record t =
            let val (head, _) = boolSyntax.strip_comb t in
              if Term.is_const head andalso not (owned head) andalso
                 not (boolSyntax.is_cond t) then
                array_heads := HOLset.add (!array_heads, head)
              else ()
            end
        in
          if admitted andalso not (HOLset.member (!equations, formula)) then
            (record l; record r;
             equations := HOLset.add (!equations, formula))
          else ();
          if positive andalso HOLset.member (!equations, formula) andalso
             not (HOLset.member (!positives, formula)) then
            let val eq = item () in
              positives := HOLset.add (!positives, formula);
              projections := eq :: !projections;
              link eq
            end
          else ();
          if seek_witness andalso not positive andalso
             HOLset.member (!equations, formula) andalso
             not (HOLset.member (!challenged, formula)) then
            (challenged := HOLset.add (!challenged, formula);
             challenges := item () :: !challenges)
          else ()
        end

      (* Read a Boolean context by polarity. Arguments of an opaque
         operator can use an equality in either polarity. *)
      fun inventory role signs target =
        let
          val yes = SmtReplayCanon.new_pointer_table ()
          val no = SmtReplayCanon.new_pointer_table ()
          fun visit positive t =
            if not (SmtPointerTable.mark (if positive then yes else no) t)
            then ()
            else if boolSyntax.is_neg t then
              visit (not positive) (boolSyntax.dest_neg t)
            else if boolSyntax.is_imp_only t then
              let val (l, r) = boolSyntax.dest_imp_only t in
                visit (not positive) l; visit positive r
              end
            else if boolSyntax.is_conj t orelse boolSyntax.is_disj t then
              (visit positive (Term.rand (Term.rator t));
               visit positive (Term.rand t))
            else if Term.is_comb t then
              let
                val () =
                  if boolSyntax.is_eq t then
                    let val (l, r) = boolSyntax.dest_eq t in
                      if Option.isSome (function_type l)
                      then register role positive t l r else ()
                    end
                  else ()
                val (_, operands) = boolSyntax.strip_comb t
              in List.app (fn u => (visit true u; visit false u)) operands
              end
            else ()
        in List.app (fn sign => visit sign target) signs end

      fun observe index =
        let
          val ty = Term.type_of index
          val known = get (!indices) ty (HOLset.empty order)
        in
          indices :=
            Redblackmap.insert (!indices, ty, HOLset.add (known, index))
        end

      (* Abstractions are opaque while collecting observations; a select
         from a lambda opens its body at the index before this traversal. *)
      fun encode t = SmtPointerTable.memo seen t (fn () =>
        case SmtPointerTable.lookup witnesses t of
          SOME v => v
        | NONE =>
          case Redblackmap.peek (!terms, t) of
            SOME v => v
          | NONE =>
              if boolSyntax.is_eq t then
                let val (l, r) = boolSyntax.dest_eq t in
                  case function_type l of
                    NONE => combination t
                  | SOME _ => name t
                end
              else if Term.is_abs t orelse boolSyntax.is_select t then name t
              else if Term.is_comb t andalso
                      owned (#1 (boolSyntax.strip_comb t)) then name t
              else if Term.is_comb t then combination t
              else if owned t orelse is_set_syntax t then name t
              else t)
      and combination t =
        let
          val (f, x) = Term.dest_comb t
          val f' = encode f
          val x' = encode x
        in
          if Portable.pointer_eq (f, f') andalso Portable.pointer_eq (x, x')
          then t else Term.mk_comb (f', x')
        end

      (* Collect only concrete applications. Following a checked rewrite
         exposes the body of a lambda at its actual argument. A bare
         abstraction is not opened by this walk. *)
      fun read_indices (seen, read, key) root =
        let
          fun visit t =
            if not (SmtPointerTable.mark seen t) orelse
               not (Term.is_comb t) orelse boolSyntax.is_select t then ()
            else
              let
                val (f, x) = Term.dest_comb t
                val (head, _) = boolSyntax.strip_comb f
                fun at a j = read (normalized a) (normalized j)
              in
                (case constructor_parts t of
                   SOME (SOME j, _) => key t j
                 | _ =>
                   if pred_setSyntax.is_in t then
                     let val (j, a) = pred_setSyntax.dest_in t in at a j end
                   else if Term.same_const f pred_setSyntax.insert_tm then
                     key t x
                   else if Term.is_var head orelse Term.is_abs head orelse
                           Option.isSome (constructor_parts f) orelse
                           Term.is_comb f andalso
                             (Term.same_const head const_array_tm orelse
                              Term.same_const head pred_setSyntax.gspec_tm)
                           orelse
                           Term.same_const f pred_setSyntax.empty_tm orelse
                           Term.same_const f pred_setSyntax.univ_tm orelse
                           HOLset.member (!array_heads, head) then at f x
                   else ());
                visit f; visit x; List.app visit (exposed t)
              end
        in visit root end

      (* A constructor's own keys are relevant to the array it builds.
         Do not descend into store values: reads of those values belong
         to a different argument path. *)
      val key_nodes = SmtReplayCanon.new_pointer_table ()
      fun equality_keys abstraction =
        let
          val (v, body) = Term.dest_abs abstraction
          val seen = SmtReplayCanon.new_pointer_table ()
          fun scan node found =
            if not (SmtPointerTable.mark seen node) orelse
               not (Term.is_comb node) orelse boolSyntax.is_select node then
              found
            else
              let
                val below =
                  scan (Term.rator node) (scan (Term.rand node) found)
                fun key a b =
                  if Term.term_eq v a andalso
                     not (SmtResource.exists_dag (Term.term_eq v) b) then
                    HOLset.add (below, normalized b)
                  else below
              in
                if boolSyntax.is_eq node then
                  let val (a, b) = boolSyntax.dest_eq node in
                    if Term.term_eq v a then key a b else key b a
                  end
                else below
              end
        in scan body (HOLset.empty order) end
      fun keys t = SmtPointerTable.memo key_nodes t (fn () =>
        let val empty = HOLset.empty order in
          case constructor_parts t of
            NONE => if Term.is_abs t then equality_keys t else empty
          | SOME (own, arrays) =>
              List.foldl (fn (a, found) => HOLset.union (keys a, found))
                (case own of NONE => empty
                 | SOME j => HOLset.add (empty, normalized j)) arrays
        end)
      fun seed_keys ({left, right, ...} : equation) trail =
        List.app (fn t => HOLset.app (fn j => demand t j trail) (keys t))
          [left, right]

      val source_nodes = SmtReplayCanon.new_pointer_table ()
      fun source t = read_indices
        (source_nodes, fn a => fn j => (observe j; demand a j []),
         fn _ => observe o normalized) t
      val () = inventory Source [false] term
      val () = List.app (inventory Source [true] o Thm.concl) congruences
      val () =
        if HOLset.isEmpty (!equations) then ()
        else (source target; source term;
              List.app (source o Thm.concl) congruences)
      val () = List.app (fn eq => seed_keys eq []) (!projections)
      val view = encode term

      fun fact role signs theorem =
        let
          val raw = Thm.concl theorem
          val theorem = case normalize raw of NONE => theorem
                      | SOME equation => Thm.EQ_MP equation theorem
          val actual = Thm.concl theorem
          val old = !projections
          val result = Term.rand actual
          val () = inventory role signs result
          fun added projections = if Portable.pointer_eq (projections, old)
            then [] else List.hd projections :: added (List.tl projections)
          val () = facts := (encode actual, theorem) :: !facts
        in (Term.rand raw, result, added (!projections)) end

      fun collect trail (raw, result, new) =
        let
          val seen = SmtReplayCanon.new_pointer_table ()
          val reader = (seen, fn a => fn j => demand a j trail,
                        fn a => fn j =>
                          case function_type a of
                            SOME (ty, _) => if ty = Term.type_of j then
                              demand (normalized a) (normalized j) trail
                            else ()
                          | NONE => ())
        in
          read_indices reader raw;
          read_indices reader result;
          List.app (fn item => seed_keys item trail) new
        end

      fun witness ({rank, left = l, right = r, ...} : equation) =
        let
          val law = Library.law_specl eq_at_choice [l, r]
          val comparison = boolSyntax.rhs (Thm.concl law)
          val (first, second) = boolSyntax.dest_eq comparison
          val selected = Term.rand first
          val alignment = Thm.AP_TERM (Term.rator comparison)
            (Thm.AP_TERM r (Thm.ALPHA (Term.rand second) selected))
        in
          SmtPointerTable.insert witnesses selected (fresh selected);
          collect []
            (fact (Challenge rank) [true, false] (Thm.TRANS law alignment))
        end

      (* The choice at each range is part of its enclosing read path. It
         never becomes a type-wide argument for unrelated projections. *)
      fun discover () =
        case !challenges of
          [] => ()
        | item :: rest => (challenges := rest; witness item; discover ())
      val () = discover ()
      val () = List.app (fn theorem =>
        facts := (encode (Thm.concl theorem), theorem) :: !facts) congruences

      fun project (item : equation, index, path) =
        let
          val {rank, origin, support, formula, left, right, ...} = item
          val trail = Lib.union support path
        in
        if Lib.mem (origin, rank) trail then ()
        else
          let
            val key = (formula, index)
            val prior = Redblackmap.peek (!instances, key)
            val trails = case prior of NONE => [] | SOME (_, trails) => trails
          in
            case add_trail trail trails of
              NONE => ()
            | SOME trails =>
                let
                  val result = case prior of SOME (result, _) => result
                    | NONE => fact (Projection (origin, rank, trail)) [true]
                        (Thm.DISCH formula
                          (Thm.AP_THM (Thm.ASSUME formula) index))
                  val () = instances :=
                    Redblackmap.insert (!instances, key, (result, trails))
                  val () = active := HOLset.add (!active, formula)
                in
                  demand left index trail;
                  demand right index trail;
                  collect ((origin, rank) :: trail) result
                end
          end
        end

      val defaults = ref (Redblackmap.mkDict Type.compare)
      fun representative dom =
        case Redblackmap.peek (!defaults, dom) of
          SOME j => j
        | NONE =>
            let val j = Term.genvar dom in
              defaults := Redblackmap.insert (!defaults, dom, j); j
            end
      fun seed_default (item as {formula, left, source, ...} : equation) =
        let
          val (dom, rng) = Type.dom_rng (Term.type_of left)
          val used = HOLset.member (!active, formula)
          fun default () =
            if used then () else enqueue item (representative dom) []
        in
          if Lib.can Type.dom_rng rng orelse (used andalso not source) then
            default ()
          else case Redblackmap.peek (!indices, dom) of
            NONE => default ()
          | SOME indices => HOLset.app (fn j => enqueue item j []) indices
        end

      (* Keep the typed source basis for scalar source equations even
         when exact reads were already observed. Curried projections only
         use their own paths, or one arbitrary point if none was observed. *)
      fun expand () =
        case !work of
          job :: rest => (work := rest; project job; expand ())
        | [] =>
            case !projections of
              [] => ()
            | item :: rest =>
                (projections := rest; seed_default item; expand ())
      val () = expand ()
      val facts =
        case !facts of [] => []
        | found => compact_observations (!names) view (List.rev found)
    in
      if Option.isSome normal orelse not (List.null facts) then
        let
          val observations = List.map #1 facts
          val (defs, goal, restore) = SmtCongruence.instantiate_shared (!names)
            (boolSyntax.list_mk_imp (observations, view))
          fun back theorem = List.foldl
            (fn ((_, fact), th) => SmtReplayTermBridge.match_mp th fact)
            (restore theorem) facts
          fun original theorem =
            case normal of NONE => theorem
            | SOME eq =>
                SmtReplayTermBridge.match_eq_mp (Thm.SYM eq) theorem
        in {defs = defs, observations = observations, goal = goal,
            back = back, original = original, normalize = normalize} end
      else raise Conv.UNCHANGED
    end

  fun pointwise_obligations rules congruences target =
    let
      val (variables, body) =
        if boolSyntax.is_forall target then boolSyntax.strip_forall target
        else ([], target)
      val {defs, goal, back, original, ...} =
        reduce_body rules (congruences body) body
    in
      (defs, goal, fn theorem => Thm.GENL variables (original (back theorem)))
    end

  fun reduce_pointwise rules congruences target =
    let val (defs, goal, back) = pointwise_obligations rules congruences target
    in (boolSyntax.list_mk_imp (defs, goal), back) end

  (* Supply read observations as local facts for the scalar proof. Close
     just these and the auxiliary definitions before instantiating the
     scalar names. The remaining hypotheses are projected source facts. *)
  fun contextual_pointwise rules (simplify, combine, use_combination)
                            context target =
    let
      val input = boolSyntax.list_mk_imp (context, target)
      val {defs, observations, goal, back, normalize, ...} =
        reduce_body rules [] input
      fun peel [] term = ([], term)
        | peel (_ :: pending) term =
            let val (premise, rest) = boolSyntax.dest_imp_only term
                val (premises, conclusion) = peel pending rest
            in (premise :: premises, conclusion) end
      fun source p =
        let val assumption = Thm.ASSUME p in
          case normalize p of NONE => assumption
          | SOME eq => SmtReplayTermBridge.match_eq_mp eq assumption
        end
      val sources = Susp.delay (fn () => List.map source context)
      fun simple () =
        if List.null observations then
          raise ERR "contextual_pointwise" "no additional observations"
        else
          let
            val (observed, body) = peel observations goal
            val (premises, conclusion) = peel context body
            val auxiliary = defs @ observed
            val proof = simplify (auxiliary @ premises, conclusion)
            val projected = back (List.foldr (fn (p, th) => Thm.DISCH p th)
              proof auxiliary)
          in restore_context_facts (Susp.force sources) projected end
      fun combined () =
        List.foldl (fn (fact, th) => SmtReplayTermBridge.match_mp th fact)
          (back (combine defs goal)) (Susp.force sources)
      fun original theorem =
        case normalize target of NONE => theorem
        | SOME eq => SmtReplayTermBridge.match_eq_mp (Thm.SYM eq) theorem
    in SmtResource.or_else (original o simple)
         (fn () => use_combination (original o combined)) end

  val reduce_with = reduce_pointwise no_extra_rules
  val reduce = reduce_with (fn _ => [])

  fun has_update_comb t =
    SmtResource.contains combinSyntax.is_update_comb t

  fun is_function_equality t =
    boolSyntax.is_eq t andalso
    Option.isSome (function_type (boolSyntax.lhs t))

  (* Whether some disjunct of [t] is an equality between functions, as in an
     extensionality lemma. *)
  fun has_function_equality_disjunct t =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      fun visit tm =
        case SmtPointerTable.probe seen tm of
          SmtPointerTable.Bound () => false
        | SmtPointerTable.Unbound place =>
            let
              val found =
                case Lib.total boolSyntax.dest_disj tm of
                  SOME (left, right) => visit left orelse visit right
                | NONE => is_function_equality tm
            in SmtPointerTable.settle seen place tm (); found end
    in visit t end

  (* Z3's array-map captures beta-reduce to base-typed equalities, while
     retaining their non-Boolean array variables. *)
  fun is_array_variable tm =
    Term.is_var tm andalso
    (case Lib.total Type.dom_rng (Term.type_of tm) of
       SOME (_, range) => Type.compare (range, Type.bool) <> EQUAL
     | NONE => false)

  fun is_array_structure tm =
    is_array_variable tm orelse is_set_syntax tm orelse is_set_variable tm

  fun is_array_family_node tm =
    combinSyntax.is_update_comb tm orelse is_array_structure tm orelse
    is_function_equality tm

  datatype rewrite_admission =
      NoArray
    | EarlyArray
    | EarlySimplifiers
    | DeferredArray

  fun structured_read tm =
    Term.same_const tm const_array_tm orelse
    (Term.is_comb tm andalso
     let val operator = Term.rator tm in
       Term.is_abs operator orelse boolSyntax.is_cond operator
     end)

  (* Native Array or Set structure and direct extensionality can use
     the full early attempt. Opaque array variables alone justify the
     established simplifiers, with reduction still available later.
     Under quantified Boolean structure, prefer congruence unless
     there is a store. Other nested function equalities stay deferred. *)
  fun classify_rewrite quantified t =
    if not quantified andalso has_function_equality_disjunct t then EarlyArray
    else
      let
        val variable = ref false
        val equality = ref false
        val read = ref false
        fun early tm =
          if combinSyntax.is_update_comb tm then true
          else if is_set_syntax tm then
            if quantified then (equality := true; false) else true
          else
            (if not (!variable) andalso
                (is_array_variable tm orelse is_set_variable tm)
             then variable := true else ();
             if not (!equality) andalso is_function_equality tm
             then equality := true else ();
             if not quantified andalso not (!read) andalso structured_read tm
             then read := true else ();
             not quantified andalso !variable andalso (!equality orelse !read))
      in
        if SmtResource.contains early t then EarlyArray
        else if !equality orelse (quantified andalso !variable) then
          DeferredArray
        else if !variable then EarlySimplifiers
        else NoArray
      end

  (* Reflexive Boolean or equality conclusions close by kernel truth or
     reflexivity before array-shape admission. *)
  fun trivial_prove t =
    if Term.aconv t boolSyntax.T then boolTheory.TRUTH
    else
      let val (l, r) = boolSyntax.dest_eq t
      in if Term.aconv l r then Thm.REFL l else raise ERR "trivial_prove" ""
      end

  fun beta_prove t =
    Tactical.TAC_PROOF (([], t),
      bossLib.SIMP_TAC boolSimps.bool_ss [])

  (* Keep the array simplifiers out of other theory steps. *)
  fun has_array_family t =
    has_function_equality_disjunct t orelse
    SmtResource.contains is_array_family_node t

  (* Extensional rewriting can loop through several function equations.
     Alias edges alone are harmless. Look for an expanding equation on a
     cycle, leaving such equations to the finite observation scheduler. *)
  fun recursive_equations t =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      val equations = ref []
      val defined = ref (HOLset.empty order)
      val expanding = ref false
      fun binding v body =
        if not (Term.is_var v) then ()
        else (defined := HOLset.add (!defined, v);
              equations := (v, body) :: !equations;
              if Term.is_var body then () else expanding := true)
      fun inspect node =
        if not (boolSyntax.is_eq node) then ()
        else
          let val (l, r) = boolSyntax.dest_eq node in
            if Option.isSome (function_type l) then (binding l r; binding r l)
            else ()
          end
      val () = SmtResource.app_dag inspect t
    in
      !expanding andalso
      let
        val graph = ref (Redblackmap.mkDict order)
        val expansions = ref []
        val empty = HOLset.empty order
        fun next v = Option.getOpt (Redblackmap.peek (!graph, v), empty)
        fun insert (v, body) =
          let
            val refs = ref empty
            fun note u =
              if Term.is_var u andalso HOLset.member (!defined, u)
              then refs := HOLset.add (!refs, u) else ()
            val () = SmtResource.app_dag note body
            val () = graph := Redblackmap.insert (!graph, v,
                         HOLset.union (next v, !refs))
          in
            if Term.is_var body then ()
            else HOLset.app (fn u => expansions := (v, u) :: !expansions)
                   (!refs)
          end
        val () = List.app insert (!equations)
        fun cycle (start, first) =
          let
            val seen = ref empty
            fun visit node =
              if order (start, node) = EQUAL then true
              else if HOLset.member (!seen, node) then false
              else (seen := HOLset.add (!seen, node);
                    List.exists visit (HOLset.listItems (next node)))
          in visit first end
      in List.exists cycle (!expansions) end
    end

  fun admitted_array_prove decline t =
    let
      fun extensional sets =
        if recursive_equations t then decline t
        else profile "array(5)(general)" general_prove t
             handle Feedback.HOL_ERR _ =>
               if sets then profile "array(4)(set-extensional)"
                 set_extensional_prove t
                 handle Feedback.HOL_ERR _ => decline t
               else decline t
    in
      profile "array(2)(beta)" beta_prove t
      handle Feedback.HOL_ERR _ =>
        if has_set_term t orelse has_set_variable t then
          array_fastpath "array(3)(set-simp)"
            "Array keyed Set simplification" set_simp_prove t
          handle Feedback.HOL_ERR _ => extensional true
        else extensional false
    end

  fun array_prove_update update admitted decline t =
    (* E1(c): this redundant cache keeps its pre-admission position so
       base-typed translated store conclusions remain fast and covered. *)
    array_fastpath "array(1)(update-simp)"
      "Array UPDATE simplification" update t
    handle Feedback.HOL_ERR _ =>
      if admitted t then admitted_array_prove decline t else decline t

  val array_prove_unbounded =
    array_prove_update simp_prove_update (fn _ => true) unsupported

  fun array_entry admitted prove t =
    (* Solver preprocessing can erase every Array term from a trivial
       th-lemma conclusion.  Kernel truth/reflexivity is theory-neutral and
       bounded, so retain it before admission; only actual Array/Set work may
       consume the Array-specific resource budget. *)
    profile "array(0)(reflexive)" trivial_prove t
    handle Feedback.HOL_ERR _ =>
      if admitted t then prove t else unsupported t

  fun reduced_prove t =
    let val (reduced, back) = reduce t
    in back (propositional_prove reduced) end

  fun array_propositional simplify t =
    simplify t
    handle error as Feedback.HOL_ERR _ =>
      (reduced_prove t handle Conv.UNCHANGED => raise error)

  fun replay_prove simplify =
    with_replay_budget "array-replay" (array_propositional simplify)

  val array_prove =
    array_entry has_array_family (replay_prove array_prove_unbounded)

  (* The rewrite ladder already classified the original term and reports
     the obligation itself if the ladder fails. *)
  fun decline_rewrite _ = raise ERR "array_prove" "unsupported Array rewrite"
  val simplify_rewrite =
    array_prove_update simp_prove_update (fn _ => true) decline_rewrite
  val admitted_rewrite_prove =
    array_entry (fn _ => true) (replay_prove simplify_rewrite)
  val admitted_rewrite_simplify =
    array_entry (fn _ => true)
      (with_replay_budget "array-replay" simplify_rewrite)
  val admitted_rewrite_reduce = with_replay_budget "array-replay" (fn t =>
    reduced_prove t handle Conv.UNCHANGED =>
      raise ERR "reduced_prove" "no Array observations")

  local
    val label = "array-replay"
    val limit = SmtResource.max_bitblast_term_nodes
    fun budgeted t =
      case SmtResource.try_resource_step_time "Array" label
        (fn goal =>
           ((SmtResource.check_nodes label SmtResource.term_nodes_up_to
               limit goal
             handle e as Feedback.HOL_ERR _ =>
               (SmtResource.budget_breached (); raise e));
            array_prove_unbounded goal)) t of
        SOME theorem => theorem
      | NONE =>
          (SmtResource.budget_breached ();
           SmtResource.raise_step_time_limit "Array" label
             (SmtResource.max_step_time_for "Array"))
    val rules = SmtSharedSimp.rules array_ss
    (* This worker runs only in the existing unbudgeted Array retry. A
       faster bounded attempt could displace a later checked rewrite. *)
    val retry_update =
      array_prove_update retry_prove_update has_array_family unsupported
    fun compact t =
      SmtSharedSimp.on_named_operands
        (fn _ => profile "array(named)" retry_update)
        (fn context => SmtSharedSimp.on_normal_form rules context
          (fn _ => retry_update)) [] t
    fun routed t = array_entry has_array_family (fn goal =>
      case SmtResource.current_budget () of
        SmtResource.Budgeted => budgeted goal
      | SmtResource.Unbudgeted => compact goal) t
  in
    fun array_rung t = SmtResource.budget_rung (fn () => routed t)
    fun array_steered t =
      SmtResource.steering_rung_keep_error (fn () => routed t)
  end

end
