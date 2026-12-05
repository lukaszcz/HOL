(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-neutral checked replay support for SMT-LIB ArraysEx lemmas. *)

structure SmtArrayProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtArrayProve"

  fun profile name f x = Profile.profile_with_exn_name name f x

  fun array_fastpath name component prove t =
    Library.require_fastpath component t (profile name prove) t

  (* METIS on the array-replay path runs under the shared replay limit, 1 s
     of the replaying thread's CPU time, so that a hard or unprovable goal
     cannot hang proof reconstruction; past it the rung fails with a
     HOL_ERR. *)
  val with_metis_limit = SmtResource.with_metis_limit

  fun unsupported t =
    raise ERR "array_prove"
      ("unsupported th-lemma shape: theory=array; checked replay is only " ^
       "implemented for function-update select/store/extensionality lemmas; " ^
       "conclusion=" ^ Library.term_to_string t)

  (* A simplification prover that deals with function (i.e., array) updates
     when the indices are integer or word literals. *)
  val simp_prove_update =
  let
    val word_type = wordsSyntax.mk_word_type Type.alpha
    val x = Term.mk_var ("x", word_type)
    val y = Term.mk_var ("y", word_type)
    val pat = boolSyntax.mk_eq (x, y)
  in
    simpLib.SIMP_PROVE (simpLib.&& (simpLib.++
    (intSimps.int_ss, simpLib.std_conv_ss {name = "word_EQ_CONV",
      pats = [pat], conv = wordsLib.word_EQ_CONV}),
    [combinTheory.UPDATE_def, boolTheory.EQ_SYM_EQ])) []
  end

  (* Keep replay support indexed by the operator that occurs in the goal.
     Besides avoiding an ever-growing global simp set, this table is an
     executable statement of which native Set operators checked replay
     supports. *)
  val set_fact_table = [
    ("IN", pred_setSyntax.in_tm, [pred_setTheory.SPECIFICATION]),
    ("INSERT", pred_setSyntax.insert_tm,
      [pred_setTheory.IN_INSERT, pred_setTheory.IN_SING,
       pred_setTheory.SING_DEF]),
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

  val supported_set_operator_names_for_test =
    List.map (fn (name, _, _) => name) set_fact_table

  fun set_rewrites_for t =
    [pred_setTheory.EXTENSION,
     pred_setTheory.SPECIFICATION,
     pred_setTheory.EMPTY_applied,
     pred_setTheory.NOT_IN_EMPTY,
     boolTheory.FUN_EQ_THM] @
    Library.goal_directed_rewrites set_fact_table t

  fun set_simp_prove t =
    simpLib.SIMP_PROVE boolSimps.bool_ss (set_rewrites_for t) t

  fun with_replay_budget label prove t =
    SmtResource.with_resource_step_time "Array" label
      (fn t =>
        (SmtResource.check_nodes label SmtResource.term_nodes_up_to
           SmtResource.max_bitblast_term_nodes t;
         prove t)) t

  (* Set extensionality reduces pointwise through keyed Set rewrites and then
     closes with bounded checked METIS. *)
  fun set_extensional_prove t =
    with_metis_limit (fn () =>
      Tactical.default_prover (t,
        Tactical.THEN
          (bossLib.RW_TAC (bossLib.srw_ss()) (set_rewrites_for t),
          bossLib.METIS_TAC []))) ()

  fun has_set_term t =
    let
      fun is_set_constant tm =
        Term.is_const tm andalso
        let val {Thy, ...} = Term.dest_thy_const tm
        in Thy = "pred_set" end
      fun is_set_syntax tm =
        pred_setSyntax.is_in tm orelse is_set_constant tm
    in
      SmtResource.contains is_set_syntax t
    end

  (* A Z3 Set is an Array with Bool range, so a pointwise map lemma can
     contain only free Set variables and applications, without any native
     [pred_set] syntax.  Such a variable is enough for the array prover's
     local admission; do not use it for CPC trust classification, where a
     higher-order equality constant can otherwise look Set-shaped. *)
  fun has_set_variable t =
    SmtResource.contains
      (fn tm => Term.is_var tm andalso
        pred_setSyntax.is_set_type (Term.type_of tm)) t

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

  fun general_array_prove t =
    with_metis_limit (fn () =>
      Tactical.default_prover (t,
        Tactical.THEN (bossLib.RW_TAC array_ss [
            combinTheory.UPDATE_def,
            combinTheory.APPLY_UPDATE_THM,
            boolTheory.EQ_SYM_EQ
          ], bossLib.METIS_TAC []))) ()

  fun has_update_comb t =
    SmtResource.contains combinSyntax.is_update_comb t

  (* Genuine array lemmas either contain an UPDATE (store) combinator, or are
     extensionality equalities between function-typed terms.  Arithmetic goals
     such as `... = 0` are equalities at a base type (:int/:real/:bool), for
     which `Type.dom_rng (type_of lhs)` fails.  Gating on this predicate lets
     array_prove fail fast on non-array goals, so its unbounded RW_TAC/METIS
     tactics never run on arithmetic/word/boolean goals. *)
  fun is_array_goal t =
    has_update_comb t orelse
    List.exists
      (fn lit =>
        case Lib.total boolSyntax.dest_eq lit of
          SOME (l, _) => Lib.can Type.dom_rng (Term.type_of l)
        | NONE => false)
      (boolSyntax.strip_disj t)

  (* Z3's array-map captures beta-reduce to base-typed equalities, while
     retaining their non-Boolean array variables. *)
  fun has_array_variable t = SmtResource.contains (fn tm =>
    Term.is_var tm andalso
    (case Lib.total Type.dom_rng (Term.type_of tm) of
       SOME (_, range) => Type.compare (range, Type.bool) <> EQUAL
     | NONE => false)) t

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

  fun has_array_family t =
    is_array_goal t orelse has_array_variable t orelse has_set_term t orelse
    has_set_variable t

  fun admitted_array_prove t =
    if has_array_family t then
      (* E1(a): Boolean simplification decides admitted beta-redex goals. *)
      profile "array(2)(beta)" beta_prove t
      handle Feedback.HOL_ERR _ =>
      if has_set_term t orelse has_set_variable t then
        (* E1(c): keyed simplification is a redundant measured cache for the
           general Set extensionality procedure. *)
        array_fastpath "array(3)(set-simp)"
          "Array keyed Set simplification" set_simp_prove t
        handle Feedback.HOL_ERR _ =>
        (* E1(b): translated Boolean arrays first use the general proved
           UPDATE/Boolean procedure before the Set-specific METIS close. *)
        profile "array(5)(general)" general_array_prove t
        handle Feedback.HOL_ERR _ =>
        (* E1(b): keyed extensional rewriting plus bounded METIS handles the
           admitted native Set family and fails loudly outside it. *)
        profile "array(4)(set-extensional)" set_extensional_prove t
        handle Feedback.HOL_ERR _ => unsupported t
      else
        (* E1(b): proved UPDATE/Boolean rewriting plus bounded METIS handles
           the admitted general array family and fails loudly outside it. *)
        profile "array(5)(general)" general_array_prove t
        handle Feedback.HOL_ERR _ => unsupported t
    else
      unsupported t

  fun array_prove_unbounded t =
    (* E1(c): this redundant cache keeps its pre-admission position so
       base-typed translated store conclusions remain fast and covered. *)
    array_fastpath "array(1)(update-simp)"
      "Array UPDATE simplification" simp_prove_update t
    handle Feedback.HOL_ERR _ => admitted_array_prove t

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


  val array_prove =
    array_entry (with_replay_budget "array-replay" array_prove_unbounded)

  local
    val label = "array-replay"
    val limit = SmtResource.max_bitblast_term_nodes
    fun budgeted t =
      case SmtResource.try_resource_step_time "Array" label
        (fn goal =>
           (if SmtResource.term_nodes_up_to limit goal > limit then
              (SmtResource.budget_breached ();
               SmtResource.raise_limit label
                 ("more than " ^ Int.toString limit ^ " nodes"))
            else array_prove_unbounded goal)) t of
        SOME theorem => theorem
      | NONE =>
          (SmtResource.budget_breached ();
           SmtResource.raise_step_time_limit "Array" label
             (SmtResource.max_step_time_for "Array"))
    val rules = SmtSharedSimp.rules array_ss
    fun compact t =
      SmtSharedSimp.on_named_operands
        (fn _ => profile "array(named)" array_prove_unbounded)
        (fn context => SmtSharedSimp.on_normal_form rules context
          (fn _ => array_prove_unbounded)) [] t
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
