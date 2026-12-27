(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-neutral checked replay support for SMT-LIB ArraysEx lemmas. *)

structure SmtArrayProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtArrayProve"

  fun profile name f x = Profile.profile_with_exn_name name f x

  fun array_fastpath name component prove t =
    Library.require_fastpath component t (profile name prove) t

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
        (fn u => boolSyntax.is_cond u andalso Term.type_of u = intSyntax.int_ty)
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
    if boolSyntax.is_eq t andalso
       Term.type_of (boolSyntax.lhs t) = Type.bool andalso
       SmtResource.exists_dag
         (fn s => boolSyntax.is_forall s orelse boolSyntax.is_exists s) t then
      quantified_simplify t
      handle Feedback.HOL_ERR _ => general_array_prove t
    else general_array_prove t

  val update_tm = Term.prim_mk_const {Thy = "combin", Name = "UPDATE"}
  val const_array_tm = Term.prim_mk_const {Thy = "combin", Name = "K"}

  fun specialise theorem =
    Library.specialised_law (Drule.GEN_ALL theorem)

  fun instance law = Library.law_specl law

  fun thm_rhs theorem = boolSyntax.rhs (Thm.concl theorem)

  val set_reads =
    let
      open pred_setTheory pred_setSyntax
      fun applied th = specialise (Rewrite.PURE_REWRITE_RULE [SPECIFICATION] th)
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

  (* Lower each observed read through its store, set constructor, or
     abstraction. Memoize the conversion at both the source node and the
     read, including the observations introduced by a law. *)
  fun read_normalizer () =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      val reads = SmtPointerTable.new
        {hint = fn (f, x) => Word.+ (SmtResource.pointer_code f,
                                     SmtResource.pointer_code x),
         initial = 31, plateau = 4093}
      fun same_read ((f, x), (g, y)) =
        Portable.pointer_eq (f, g) andalso Portable.pointer_eq (x, y)
      fun idempotent dest theorem t =
        let val (l, r) = dest t in
          if order (l, r) = EQUAL then instance theorem [l]
          else raise Conv.UNCHANGED
        end
      fun law t =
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
                   case read (boolSyntax.rhs (Thm.concl theorem)) of
                     NONE => theorem
                   | SOME next => Thm.TRANS theorem next
               in Option.map follow below end)
        else NONE)
      and read t =
        SmtPointerTable.memo_with same_read reads (Term.dest_comb t) (fn () =>
          (let
             val equation = law t
           in
             SOME (case visit (thm_rhs equation) of
                     NONE => equation
                   | SOME rest => Thm.TRANS equation rest)
           end
           handle Conv.UNCHANGED => NONE
                | Feedback.HOL_ERR _ => NONE))

    in visit end

  (* A function equation is represented by a truth variable. At every
     observed index, agreement follows from that variable. At its own
     fresh index, agreement is equivalent to that variable, so this also
     handles negative occurrences in arbitrary Boolean contexts.

     Names are local to the reduced goal. The inverse substitutes their
     source terms and applies the observation theorems. Observe a
     function-valued read in turn at its smaller range type. *)
  fun reduce_body congruences target =
    let
      val normalize = read_normalizer ()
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
      val projected = ref (HOLset.empty order)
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

      datatype observation = Source | Challenge of int | Projection of int

      fun register role positive equation l r =
        let
          val rank = height (Term.type_of l)
          val admitted = case role of Source => true
                     | Challenge level => rank < level
                     | Projection level => rank < level
          val seek_witness = case role of Projection _ => false | _ => true
          val item = (rank, equation, l, r)
          fun record t =
            let val (head, _) = boolSyntax.strip_comb t in
              if Term.is_const head andalso not (constructor head) andalso
                 not (boolSyntax.is_cond t) then
                array_heads := HOLset.add (!array_heads, head)
              else ()
            end
        in
          if admitted andalso not (HOLset.member (!equations, equation)) then
            (record l; record r;
             equations := HOLset.add (!equations, equation))
          else ();
          if positive andalso HOLset.member (!equations, equation) andalso
             not (HOLset.member (!projected, equation)) then
            (projected := HOLset.add (!projected, equation);
             projections := item :: !projections)
          else ();
          if seek_witness andalso not positive andalso
             HOLset.member (!equations, equation) andalso
             not (HOLset.member (!challenged, equation)) then
            (challenged := HOLset.add (!challenged, equation);
             challenges := item :: !challenges)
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

      fun observe j =
        let
          val ty = Term.type_of j
          val key = Option.getOpt (SmtPointerTable.lookup witnesses j, j)
          val known = Option.getOpt (Redblackmap.peek (!indices, ty),
                                     Redblackmap.mkDict order)
        in
          indices := Redblackmap.insert (!indices, ty,
                       Redblackmap.insert (known, key, j))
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
                      constructor (#1 (boolSyntax.strip_comb t)) then name t
              else if Term.is_comb t then combination t
              else if constructor t orelse is_set_syntax t then name t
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

      (* Collect source keys, elements and reads even when normalization
         erases them. A witness comparison can expose reads under beta
         reduction. Ordinary projections never grow this index inventory. *)
      val read_nodes = SmtReplayCanon.new_pointer_table ()
      fun read_indices root =
        let
          fun index j =
            observe (case normalize j of NONE => j | SOME eq => thm_rhs eq)
          fun visit t =
            if not (SmtPointerTable.mark read_nodes t) orelse
               not (Term.is_comb t) orelse boolSyntax.is_select t then ()
            else
              let
                val (f, x) = Term.dest_comb t
                val (head, _) = boolSyntax.strip_comb f
              in
                if combinSyntax.is_update_comb t then
                  index (#1 (#1 (combinSyntax.dest_update_comb t)))
                else if pred_setSyntax.is_in t then
                  index (#1 (pred_setSyntax.dest_in t))
                else if pred_setSyntax.is_insert t then
                  index (#1 (pred_setSyntax.dest_insert t))
                else if pred_setSyntax.is_delete t then
                  index (#2 (pred_setSyntax.dest_delete t))
                else if Term.is_var head orelse Term.is_abs head orelse
                        combinSyntax.is_update_comb f orelse
                        boolSyntax.is_cond f orelse
                        Term.is_comb f andalso
                          (Term.same_const head const_array_tm orelse
                           Term.same_const head pred_setSyntax.gspec_tm) orelse
                        pred_setSyntax.is_insert f orelse
                        pred_setSyntax.is_delete f orelse
                        pred_setSyntax.is_union f orelse
                        pred_setSyntax.is_inter f orelse
                        pred_setSyntax.is_diff f orelse
                        pred_setSyntax.is_compl f orelse
                        Term.same_const f pred_setSyntax.empty_tm orelse
                        Term.same_const f pred_setSyntax.univ_tm orelse
                        HOLset.member (!array_heads, head) then index x
                else ();
                visit f; visit x
              end
        in visit root end

      val () = inventory Source [false] term
      val () = List.app (inventory Source [true] o Thm.concl) congruences
      val () =
        if HOLset.isEmpty (!equations) then ()
        else (read_indices target; read_indices term;
              List.app (read_indices o Thm.concl) congruences)
      val view = encode term

      fun fact role signs theorem =
        let
          val raw = Thm.concl theorem
          val theorem = case normalize raw of NONE => theorem
                      | SOME equation => Thm.EQ_MP equation theorem
          val actual = Thm.concl theorem
          val result = Term.rand actual
          val () = inventory role signs result
          val () = case role of
               Challenge _ =>
                 (read_indices (Term.rand raw); read_indices result)
             | _ => ()
        in facts := (encode actual, theorem) :: !facts end

      fun witness (rank, _, l, r) =
        let
          val law = Library.law_specl eq_at_choice [l, r]
          val comparison = boolSyntax.rhs (Thm.concl law)
          val (first, second) = boolSyntax.dest_eq comparison
          val selected = Term.rand first
          val alignment = Thm.AP_TERM (Term.rator comparison)
            (Thm.AP_TERM r (Thm.ALPHA (Term.rand second) selected))
        in
          SmtPointerTable.insert witnesses selected (fresh selected);
          observe selected;
          fact (Challenge rank) [true, false] (Thm.TRANS law alignment)
        end

      (* Freeze the set of challenges before projecting equations. New
         equalities from either phase descend to a smaller function type.
         Each equation is projected once, over the complete index basis. *)
      fun discover () =
        case !challenges of
          [] => ()
        | item :: rest => (challenges := rest; witness item; discover ())
      val () = discover ()
      val () = List.app (fn theorem =>
        facts := (encode (Thm.concl theorem), theorem) :: !facts) congruences
      val defaults = ref (Redblackmap.mkDict Type.compare)
      fun representative dom =
        case Redblackmap.peek (!defaults, dom) of
          SOME j => j
        | NONE =>
            let val j = Term.genvar dom in
              defaults := Redblackmap.insert (!defaults, dom, j); j
            end
      fun project (rank, equation, l, _) =
        let
          val dom = #1 (Type.dom_rng (Term.type_of l))
          val eq = Thm.ASSUME equation
          fun at j = fact (Projection rank) [true]
            (Thm.DISCH equation (Thm.AP_THM eq j))
        in
          case Redblackmap.peek (!indices, dom) of
            SOME indices => Redblackmap.app (at o #2) indices
          | NONE => at (representative dom)
        end
      fun expand () =
        case !projections of
          [] => ()
        | item :: rest => (projections := rest; project item; expand ())
      val () = expand ()
      val facts = List.rev (!facts)
    in
      if Option.isSome normal orelse not (List.null facts) then
        let
          val (goal, restore) = SmtCongruence.instantiate_shared (!names)
            (boolSyntax.list_mk_imp (List.map #1 facts, view))
          fun back theorem =
            let val restored = List.foldl
                  (fn ((_, fact), th) => SmtReplayTermBridge.match_mp th fact)
                  (restore theorem) facts
            in case normal of NONE => restored
               | SOME eq =>
                   SmtReplayTermBridge.match_eq_mp (Thm.SYM eq) restored
            end
        in (goal, back) end
      else raise Conv.UNCHANGED
    end

  fun reduce_with congruences target =
    let
      val (variables, body) =
        if boolSyntax.is_forall target then boolSyntax.strip_forall target
        else ([], target)
      val (reduced, back) = reduce_body (congruences body) body
    in
      (reduced, fn theorem => Thm.GENL variables (back theorem))
    end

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

  fun is_array_family_node tm =
    combinSyntax.is_update_comb tm orelse is_array_variable tm orelse
    is_set_syntax tm orelse is_set_variable tm orelse is_function_equality tm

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

  (* Extensional rewriting may use an equation as a rewrite at every
     argument. A recursive function equation belongs in the finite set of
     observations, where its applications are taken only at source indices. *)
  fun recursive_equation t =
    boolSyntax.is_eq t andalso
    let
      val (l, r) = boolSyntax.dest_eq t
      fun recursive variable body =
        Term.is_var variable andalso not (Term.is_var body) andalso
        SmtResource.exists_dag (Term.term_eq variable) body
    in
      Option.isSome (function_type l) andalso
      (recursive l r orelse recursive r l)
    end

  fun admitted_array_prove t =
    let
      fun extensional sets =
        if SmtResource.exists_dag recursive_equation t then unsupported t
        else profile "array(5)(general)" general_prove t
             handle Feedback.HOL_ERR _ =>
               if sets then profile "array(4)(set-extensional)"
                 set_extensional_prove t
                 handle Feedback.HOL_ERR _ => unsupported t
               else unsupported t
    in
      if has_array_family t then
        profile "array(2)(beta)" beta_prove t
        handle Feedback.HOL_ERR _ =>
          if has_set_term t orelse has_set_variable t then
            array_fastpath "array(3)(set-simp)"
              "Array keyed Set simplification" set_simp_prove t
            handle Feedback.HOL_ERR _ => extensional true
          else extensional false
      else unsupported t
    end

  fun array_prove_update update t =
    (* E1(c): this redundant cache keeps its pre-admission position so
       base-typed translated store conclusions remain fast and covered. *)
    array_fastpath "array(1)(update-simp)"
      "Array UPDATE simplification" update t
    handle Feedback.HOL_ERR _ => admitted_array_prove t

  val array_prove_unbounded = array_prove_update simp_prove_update

  fun array_entry prove t =
    (* Solver preprocessing can erase every Array term from a trivial
       th-lemma conclusion.  Kernel truth/reflexivity is theory-neutral and
       bounded, so retain it before admission; only actual Array/Set work may
       consume the Array-specific resource budget. *)
    profile "array(0)(reflexive)" trivial_prove t
    handle Feedback.HOL_ERR _ =>
      if has_array_family t then
        prove t
      else
        unsupported t


  fun array_propositional t =
    array_prove_unbounded t
    handle error as Feedback.HOL_ERR _ =>
      ((let val (reduced, back) = reduce t
        in back (propositional_prove reduced) end)
       handle Conv.UNCHANGED => raise error)

  val array_prove =
    array_entry (with_replay_budget "array-replay" array_propositional)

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
    val retry_update = array_prove_update retry_prove_update
    fun compact t =
      SmtSharedSimp.on_named_operands
        (fn _ => profile "array(named)" retry_update)
        (fn context => SmtSharedSimp.on_normal_form rules context
          (fn _ => retry_update)) [] t
    fun routed t = array_entry (fn goal =>
      case SmtResource.current_budget () of
        SmtResource.Budgeted => budgeted goal
      | SmtResource.Unbudgeted => compact goal) t
  in
    fun array_rung t = SmtResource.budget_rung (fn () => routed t)
    fun array_steered t =
      SmtResource.steering_rung_keep_error (fn () => routed t)
  end

end
