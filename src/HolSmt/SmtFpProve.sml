(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-neutral checked replay support for SMT-LIB FloatingPoint rewrites. *)

structure SmtFpProve =
struct


  val ERR = Feedback.mk_HOL_ERR "SmtFpProve"

  fun profile name f x = Profile.profile_with_exn_name name f x

  (* Dispatch is not Type admission. A bounded physical hot cache avoids
     expanding shared annotation suffixes without an unbounded linear lookup
     over independent annotations. Misses use the original syntax query:
     no new refusal, structural Type comparison or proof inference. *)
  fun new_type_mentions_fp () =
    let
      val seen = ref ([] : (Type.hol_type * bool) list)
      fun visit ty =
        if Type.is_vartype ty then false else
          let val {Thy, Tyop, Args} = Type.dest_thy_type ty
          in
            if Thy = "smtfloat" andalso
                (Tyop = "smtfp" orelse Tyop = "smt_rounding") then true
            else if null Args then false
            else case SmtResource.recent_pointer_lookup seen ty of
              SOME result => result
            | NONE =>
                let val result = List.exists visit Args
                    val _ = seen := (ty,result) ::
                      List.take (!seen,Int.min (7,length (!seen)))
                in result end
          end
    in visit end

  fun type_mentions_fp ty = new_type_mentions_fp () ty

  fun is_fp_theory_term_using mentions tm =
    mentions (Term.type_of tm) orelse
    (Term.is_const tm andalso
      let val {Thy, ...} = Term.dest_thy_const tm
      in Thy = "smtfloat" end)

  fun new_is_fp_theory_term () =
    is_fp_theory_term_using (new_type_mentions_fp ())

  (* Dispatch examines both the types and the constants below an equation.
     The type check is essential for a rewrite between proof-local FP
     variables, where no smtfloat constant need occur. *)
  fun has_fp_theory_term t =
    SmtResource.exists_dag (new_is_fp_theory_term ()) t

  (* Close the generic beta redexes BEFORE specializing Types or inserting
     an FP source. A source may be a SELECT with an opaque/shared body; its
     interior must not become a TOP_DEPTH_CONV operand. *)
  val canonical_fields_schema = Conv.CONV_RULE
    (Conv.TOP_DEPTH_CONV Thm.BETA_CONV)
    smtfloatReplayRoundingTheory.smtfp_rep_canonical_fields

  fun canonical_fields source =
    Drule.ISPECL [source] (Drule.GEN_ALL canonical_fields_schema)

  fun unsupported t =
    raise ERR "unsupported"
      ("unsupported rewrite shape: theory=fp; supported fragment: proved " ^
       "proforma rewrites, closed executable FP terms, parser-recorded " ^
       "packed decompositions, selected symbolic FP predicates, " ^
       "comparisons, and abs/neg conversions, fp.to_real arithmetic, " ^
       "and symbolic add/sub/mul circuits below packed width 32; " ^
       "capability refusal: symbolic FP operations outside those named " ^
       "families or identities outside the proved schemas have no " ^
       "checked reconstruction procedure; resource refusal: selected " ^
       "symbolic predicates, comparisons, and abs/neg conversions and " ^
       "add/sub/mul circuits can exceed the term-size or time caps, and " ^
       "symbolic add/sub/mul at packed width 32 or greater is refused; " ^
       "conclusion=" ^ Library.term_to_string t)

  (* The arbitrary-format classification probes compare [abs x] with itself.
     Z3 still prints a Boolean word formula for that false atom.  The general
     Tier-2 bit-blast rung closes this family; this direct irreflexivity proof
     is only its D1-gated performance cache. *)
  fun reflexive_lt_prove_unbounded t =
  let
    val (lhs, rhs) = boolSyntax.dest_eq t
    val (head, args) = boolSyntax.strip_comb lhs
    val {Thy, Name, ...} = Term.dest_thy_const head
    val _ =
      case args of
        [left, right] =>
          if Term.aconv left right then ()
          else raise ERR "reflexive_lt_prove" "different operands"
      | _ => raise ERR "reflexive_lt_prove" "binary comparison expected"
    val _ = Thy = "smtfloat" andalso Name = "smtfp_lt" orelse
      raise ERR "reflexive_lt_prove" "smtfp_lt expected"
    val lhs_not = Drule.INST_TY_TERM
      (Term.match_term (Thm.concl smtfloatTheory.smtfp_lt_irrefl)
        (boolSyntax.mk_neg lhs))
      smtfloatTheory.smtfp_lt_irrefl
    val rhs_not = simpLib.SIMP_PROVE (bossLib.srw_ss()) []
      (boolSyntax.mk_neg rhs)
  in
    Thm.TRANS (Drule.EQF_INTRO lhs_not)
      (Thm.SYM (Drule.EQF_INTRO rhs_not))
  end

  fun reflexive_lt_prove t =
    Library.require_fastpath "FP reflexive less-than" t
      (profile "fp(1)(reflexive-lt)" reflexive_lt_prove_unbounded) t

  fun proforma_prove t =
    ((Z3_ProformaThms.prove Z3_ProformaThms.fp_thms t
      handle Feedback.HOL_ERR _ =>
        Z3_ProformaThms.prove Z3_ProformaThms.rewrite_thms t
      handle Feedback.HOL_ERR _ =>
        reflexive_lt_prove t))
    handle Feedback.HOL_ERR holerr =>
      raise ERR "proforma_prove"
        ("proforma lookup failed: " ^ Feedback.message_of holerr)

  (* Keep replay evaluation isolated from clients that extend the global
     compset.  smtfloatLib installs only certifying conversions: in
     particular, neither native_ieeeLib nor fp64_machineLib is involved. *)
  val ground_eval_compset =
    smtfloatLib.add_smtfloat_to_compset
      (computeLib.copy (computeLib.the_compset()))

  (* Admission predicates must inspect a shared circuit as a DAG, not as its
     potentially exponential expanded tree.  Finding a witness ends the
     scan; absence is certified only after the bounded DAG is complete. *)
  fun dag_find case_id predicate t =
    let
      exception Found of Term.term
      fun inspect node =
        if predicate node then raise Found node else ()
    in
      (let
         val summary = SmtResource.bounded_structure_with_inspector
           inspect SmtResource.max_bitblast_term_nodes t
       in
          if #complete summary then NONE
          else SmtResource.raise_limit case_id ("DAG exceeds " ^
            Int.toString SmtResource.max_bitblast_term_nodes ^ " nodes")
       end)
      handle Found node => SOME node
    end

  fun dag_contains case_id predicate t =
    Option.isSome (dag_find case_id predicate t)

  (* HOL bound variables are not [is_var]. *)
  fun ground_eval_closed t =
    not (dag_contains "fp-ground-domain" Term.is_var t)

  fun ground_eval_prove t =
    if ground_eval_closed t then
      Drule.EQT_ELIM (computeLib.CBV_CONV ground_eval_compset t)
      handle Conv.UNCHANGED =>
        raise ERR "ground_eval_prove"
          "ground evaluation did not change the conclusion"
           | Feedback.HOL_ERR holerr =>
        raise ERR "ground_eval_prove"
          ("ground evaluation failed: " ^ Feedback.message_of holerr)
           | Fail message =>
        raise ERR "ground_eval_prove"
          ("ground evaluation failed: " ^ message)
    else
      raise ERR "ground_eval_prove"
        "ground evaluation requires a closed conclusion"

  type bit_decomposition = {
    fp_var : Term.term,
    bv_var : Term.term,
    equation : Term.term
  }

  fun exact_decomposition decompositions t =
    case List.filter
        (fn ({equation, ...} : bit_decomposition) => Term.aconv equation t)
        decompositions of
      [decomposition] => decomposition
    | [] => raise ERR "bit_decomposition_prove"
        "no fresh parser-recorded decomposition matches the rewrite"
    | _ => raise ERR "bit_decomposition_prove"
        "ambiguous parser-recorded decomposition"

  (* The theorem used here is constructor surjectivity in packed form.  The
     sole hypothesis introduced below defines Z3's fresh BV skolem; replay
     records it in [definition_hyps], just like an intro-def hypothesis. *)
  fun bit_decomposition_prove decompositions t =
  let
    val {fp_var, bv_var, ...} = exact_decomposition decompositions t
    fun is_pack tm =
      Term.is_comb tm andalso
      let
        val (head, _) = Term.dest_comb tm
        val {Thy, Name, ...} = Term.dest_thy_const head
      in
        Thy = "smtfloat" andalso Name = "smtfp_pack_bv"
      end
      handle Feedback.HOL_ERR _ => false
    val packed_schema = smtfloatTheory.smtfp_bits_pack_bv
    val (_, quantified) =
      boolSyntax.dest_imp (Thm.concl packed_schema)
    val (schema_var, _) = boolSyntax.dest_forall quantified
    val packed_schema = Drule.INST_TY_TERM
      (Term.match_term schema_var fp_var) packed_schema
    val (_, quantified) =
      boolSyntax.dest_imp (Thm.concl packed_schema)
    val (_, schema_body) = boolSyntax.dest_forall quantified
    val schema_pack = HolKernel.find_term is_pack schema_body
    val schema_word = Term.mk_var
      ("packed_word", Term.type_of schema_pack)
    val packed_schema = Drule.INST_TY_TERM
      (Term.match_term schema_word bv_var) packed_schema
    val packed_schema =
      bossLib.SIMP_RULE (bossLib.srw_ss()) [] packed_schema
    val packed = Thm.SPEC fp_var packed_schema
    val (_, packed_fields) = boolSyntax.dest_eq (Thm.concl packed)
    val pack = HolKernel.find_term is_pack packed_fields
    val (_, packed_value) = Term.dest_comb pack
    val _ = Term.aconv packed_value fp_var orelse
      raise ERR "bit_decomposition_prove"
        "packed representative has the wrong FP variable"
    val definition = boolSyntax.mk_eq (bv_var, pack)
    val definition_thm = Thm.ASSUME definition
    val (_, rewrite_fields) = boolSyntax.dest_eq t
    val context = Term.mk_abs (bv_var, rewrite_fields)
    val fields_equal = Thm.AP_TERM context definition_thm
    val fields_equal = Conv.CONV_RULE
      (Conv.TOP_DEPTH_CONV Thm.BETA_CONV) fields_equal
    val thm = Thm.TRANS packed (Thm.SYM fields_equal)
    val _ = Term.aconv (Thm.concl thm) t orelse
      raise ERR "bit_decomposition_prove"
        "recorded extracts do not match the packed IEEE layout"
  in
    thm
  end

  (* fp(5)(tier2-bitblast) is intentionally guarded before either size
     check.  An unrelated, even very large, FP rewrite belongs to the
     fp(7)(unsupported) boundary rather than to a bit-blast budget. *)
  val tier2_atom_names =
    Redblackset.addList
      (Redblackset.empty (Lib.pair_compare
        (String.compare, String.compare)),
       List.map (fn name => ("smtfloat", name))
         ["smtfp_is_normal", "smtfp_is_subnormal", "smtfp_is_zero",
          "smtfp_is_infinite", "smtfp_is_nan", "smtfp_is_negative",
          "smtfp_is_positive", "smtfp_abs", "smtfp_neg", "smtfp_eq",
          "smtfp_lt", "smtfp_le", "smtfp_gt", "smtfp_ge"])

  fun is_tier2_atom_const tm =
    Term.is_const tm andalso
    let val {Thy, Name, ...} = Term.dest_thy_const tm
    in Redblackset.member (tier2_atom_names, (Thy, Name)) end

  fun is_smtfp_bits tm =
    let
      val (head, _) = boolSyntax.strip_comb tm
      val {Thy, Name, ...} = Term.dest_thy_const head
    in
      Thy = "smtfloat" andalso Name = "smtfp_bits"
    end
    handle Feedback.HOL_ERR _ => false

  fun is_bits_equality tm =
    let
      val (left, right) = boolSyntax.dest_eq tm
    in
      type_mentions_fp (Term.type_of left) andalso
      type_mentions_fp (Term.type_of right) andalso
      is_smtfp_bits left andalso is_smtfp_bits right
    end
    handle Feedback.HOL_ERR _ => false

  fun is_tier2_atom_conversion t =
    dag_contains "fp-tier2-domain"
      (fn node => is_tier2_atom_const node orelse is_bits_equality node) t

  val tier2_rewrites =
    let open smtfloatTheory
    in
      [smtfloatTheory.smtfp_is_normal_bits,
       smtfloatTheory.smtfp_is_subnormal_bits,
       smtfloatTheory.smtfp_is_zero_bits,
       smtfloatTheory.smtfp_is_infinite_bits,
       smtfloatTheory.smtfp_is_nan_bits,
       smtfloatTheory.smtfp_is_negative_bits,
       smtfloatTheory.smtfp_is_positive_bits,
       smtfloatTheory.smtfp_abs_bits,
       smtfloatTheory.smtfp_neg_bits,
       smtfloatTheory.smtfp_equality_bits,
       smtfloatTheory.smtfp_eq_bits,
       smtfloatTheory.smtfp_lt_bits,
       smtfloatTheory.smtfp_le_bits,
       smtfloatTheory.smtfp_gt_bits,
       smtfloatTheory.smtfp_ge_bits,
       smtfloatTheory.smtfp_comparison_duals,
       smtfloatTheory.smtfp_nan_pattern_def,
       smtfloatTheory.smtfp_mag_lt_def,
       smtfloatTheory.smtfp_word_equal_def,
       smtfloatTheory.smtfp_word_fp_eq_def,
       smtfloatTheory.smtfp_word_lt_def,
       smtfloatTheory.smtfp_word_le_def,
       smtfloatTheory.smtfp_word_gt_def,
       smtfloatTheory.smtfp_word_ge_def]
    end

  (* This is the th-lemma-bv recipe specialized to the large fpa2bv
     residues: WORD_BIT_EQ simplification, conditional rewriting, then
     BBLAST.  Running TAUT between the first and last stages is counter-
     productive here because it treats every word comparison as an unrelated
     atom and can exhaust the whole step-time cap before BBLAST starts. *)
  val tier2_bv_prove =
    let
      val word_ss = simpLib.++
        (simpLib.++ (bossLib.std_ss, wordsLib.WORD_ss),
         wordsLib.WORD_BIT_EQ_ss)
      val COND_REWRITE_TAC = simpLib.SIMP_TAC simpLib.empty_ss
        [boolTheory.COND_RAND, boolTheory.COND_RATOR]
    in
      fn t =>
        (* E1(a): direct BBLAST decides the finite fixed-width BV residue. *)
        (Library.replay_BBLAST_PROVE t
         handle Feedback.HOL_ERR _ =>
           let
             (* E1(a): semantics-preserving word normalization followed by
                TAUT or BBLAST remains a decision procedure for that same
                finite fixed-width Boolean/word fragment. *)
             val normalized = simpLib.SIMP_CONV word_ss [] t
               handle Conv.UNCHANGED => Thm.REFL t
             val residue = boolSyntax.rhs (Thm.concl normalized)
             val residue_thm =
               if Term.aconv residue boolSyntax.T then boolTheory.TRUTH
               else tautLib.TAUT_PROVE residue
                 handle Feedback.HOL_ERR _ =>
                   Tactical.default_prover (residue, Tactical.THEN
                     (COND_REWRITE_TAC, Library.replay_BBLAST_TAC))
           in
             Thm.EQ_MP (Thm.SYM normalized) residue_thm
           end)
        handle HolSatLib.SAT_cex _ =>
          raise ERR "tier2_bv_prove" "word residue is not valid"
    end

  (* Shared word circuits must not be unfolded by BBLAST's tree visitor.
     Normalize the entire circuit in one checked word-graph invocation, so
     operators shared by different atoms share their projection proofs too.
     Discharge the resulting Boolean graph by checked CNF/SAT replay. *)
  val tier2_word_graph_prove = SmtWordGraph.prove

  fun word_circuit_prove_with word_prover t =
    if Term.aconv t boolSyntax.T then boolTheory.TRUTH
    else if SmtResource.term_nodes_up_to 257 t > 256 then
      let
        (* Opaque word atoms suffice for purely Boolean certificate steps.
           Their embedded word circuits need not enter the word normalizer
           at all.  A satisfiable abstraction is only an ordinary decline. *)
        val measure = SmtSkeletonProve.term_measure t
        val propositional =
          if #dag_nodes measure > SmtResource.max_skeleton_replay_dag_nodes
          then NONE
          else (SOME (SmtSkeletonProve.propositional_prove t)
            handle HolSatLib.SAT_cex _ => NONE
                 | HolSatLib.SAT_satisfiable _ => NONE)
      in
        case propositional of SOME theorem => theorem
        | NONE => word_prover t
      end
    else tier2_bv_prove t

  val tier2_case_id = "tier2-atom"
  val tier2_residue_id = "tier2-fp-residue"
  val packed_bits_case_id = "tier2-packed-bits"

  fun pure_word_definition tm =
    let
      val (lhs, rhs) = boolSyntax.dest_eq tm
    in
      Term.is_var lhs andalso
      (Term.type_of lhs = Type.bool orelse
       wordsSyntax.is_word_type (Term.type_of lhs)) andalso
      (* Capped: an oversized right side is left out of the definitions. *)
      not (SmtResource.contains (new_is_fp_theory_term ()) rhs)
    end
    handle Feedback.HOL_ERR _ => false

  (* Z3 rewrites Tier-2 word formulas over its packed BV skolems into
     formulas over per-bit Boolean skolems.  fp(3)(bit-decomposition) already
     defines each packed word as the FP representative; checked per-bit
     definitions below connect Z3's later Boolean formula to that word
     formula. *)
  fun definition_bitblast_uncapped_with word_prover definitions t =
  let
    val _ = SmtResource.exists_dag
      (wordsSyntax.is_word_type o Term.type_of) t orelse
      raise ERR "definition_bitblast_prove" "no packed word in conclusion"
    val free_vars = SmtReplayImport.free_variables_dag t
    fun relevant definition =
      pure_word_definition definition andalso
      HOLset.member (free_vars, Lib.fst (boolSyntax.dest_eq definition))
    val definitions = List.filter relevant definitions
    val _ = if List.null definitions then
        raise ERR "definition_bitblast_prove" "no packed-bit definition"
      else ()
    val definition_thms = List.map Thm.ASSUME definitions
    val normalized =
      Library.checked_definition_rewrite_conv definition_thms t
    val residue = boolSyntax.rhs (Thm.concl normalized)
    val residue_thm = word_circuit_prove_with word_prover residue
  in
    Thm.EQ_MP (Thm.SYM normalized) residue_thm
  end

  fun definition_bitblast_prove_with word_prover definitions t =
    (* Once the FP atom has been lowered to its packed bit-vector residue,
       charge the replay against the larger bit-vector budget.  Using the
       small FP-admission budget here incorrectly rejects valid wider-format
       comparisons during their final Boolean replay. *)
    SmtResource.with_resource_step_time "BitVector" packed_bits_case_id
      (fn t =>
        (* Definition conversion traverses the stored DAG under the existing
           BV source-size bound.  The subsequent Boolean or word procedure
           checks its own graph before constructing a SAT certificate. *)
        (SmtResource.check_nodes packed_bits_case_id
           SmtResource.dag_nodes_up_to SmtResource.max_bv_replay_term_nodes t;
         definition_bitblast_uncapped_with word_prover definitions t)) t

  fun tier2_bitblast_uncapped decompositions t =
  let
    val decomposition_thms = List.map
      (fn ({equation, ...} : bit_decomposition) =>
        bit_decomposition_prove decompositions equation)
      decompositions
    val normalized =
      simpLib.SIMP_CONV (bossLib.srw_ss())
        (decomposition_thms @ tier2_rewrites) t
      handle Conv.UNCHANGED => Thm.REFL t
    val residue = boolSyntax.rhs (Thm.concl normalized)
    val () = SmtResource.check_nodes tier2_case_id
      SmtResource.term_nodes_up_to SmtResource.max_bitblast_term_nodes residue
    (* The word prover has no laws for floating-point terms.  The retained
       rung lowers the ones that the rewrites above leave. *)
    val () = if has_fp_theory_term residue then
        raise ERR tier2_residue_id "floating-point terms remain"
      else ()
    val residue_thm =
      if Term.aconv residue boolSyntax.T then boolTheory.TRUTH
      else tier2_bv_prove residue
  in
    Thm.EQ_MP (Thm.SYM normalized) residue_thm
  end

  fun tier2_bitblast_attempt time decompositions t =
    if not (is_tier2_atom_conversion t) then
      raise ERR "tier2_bitblast_prove" "not a Tier-2 atom conversion"
    else
      time tier2_case_id
        (fn t =>
          (SmtResource.check_nodes tier2_case_id SmtResource.term_nodes_up_to
             SmtResource.max_bitblast_term_nodes t;
           tier2_bitblast_uncapped decompositions t)) t

  fun tier2_retained_prove word_prover decompositions target =
    let
      val facts = List.map (fn ({equation, ...} : bit_decomposition) =>
        bit_decomposition_prove decompositions equation) decompositions
      val packed = if null facts then Thm.REFL target else
        Library.checked_definition_rewrite_conv facts target
      (* The FP atom classifier only admits unary and binary applications.
         Inspect that fixed spine before asking for the registered head. *)
      fun candidate head =
        Term.is_const head orelse
        (Term.is_comb head andalso Term.is_const (Term.rator head))
      fun lower term =
        if Term.is_comb term andalso candidate (Term.rator term) andalso
           SmtFpGraph.lower_atom_domain term then
          (SmtFpGraph.lower_atom term
           handle SmtFpGraph.Declined _ => raise Conv.UNCHANGED)
        else raise Conv.UNCHANGED
      val lowered = SmtReplayCanon.dag_orientation_conv lower
        (boolSyntax.rhs (Thm.concl packed))
      val equality = Thm.TRANS packed lowered
      val residue = boolSyntax.rhs (Thm.concl equality)
      val proof = word_circuit_prove_with word_prover residue
    in Thm.EQ_MP (Thm.SYM equality) proof end
    handle HolSatLib.SAT_cex _ =>
        raise ERR "tier2_retained_prove" "word residue is not valid"
         | HolSatLib.SAT_satisfiable _ =>
        raise ERR "tier2_retained_prove" "word residue is not valid"

  fun mentions_to_real t =
    dag_contains "fp-to-real-domain"
      (fn tm =>
        Term.is_const tm andalso
        let val {Thy, Name, ...} = Term.dest_thy_const tm
        in Thy = "smtfloat" andalso Name = "smtfp_to_real" end) t

  fun to_real_arith_prove arith_prove t =
    if mentions_to_real t then arith_prove t
    else raise ERR "to_real_arith_prove" "no fp.to_real residue"

  val addsub_names =
    Redblackset.addList
      (Redblackset.empty (Lib.pair_compare
        (String.compare, String.compare)),
       [("smtfloat", "smtfp_add"), ("smtfloat", "smtfp_sub")])

  fun is_addsub_const tm =
    Term.is_const tm andalso
    let val {Thy, Name, ...} = Term.dest_thy_const tm
    in Redblackset.member (addsub_names, (Thy, Name)) end

  (* Classification needs exactly three applications of a constant.
     Follow only those rators. Stripping each complete operator spine
     repeats work on every prefix of a long application. *)
  fun is_ternary_app is_constant term =
    let
      fun head 0 tm = is_constant tm
        | head remaining tm =
            Term.is_comb tm andalso head (remaining - 1) (Term.rator tm)
    in head 3 term end

  val is_addsub_app = is_ternary_app is_addsub_const

  fun addsub_result_type t =
    case dag_find "fp-addsub-domain" is_addsub_app t of
      SOME operation => Term.type_of operation
    | NONE => raise ERR "addsub_result_type" "no FP add/sub operation"

  fun addsub_format_dimensions t =
    let
      val {Thy, Tyop, Args, ...} =
        Type.dest_thy_type (addsub_result_type t)
      val _ = Thy = "smtfloat" andalso Tyop = "smtfp" orelse
        raise ERR "addsub_format_dimensions" "smtfp result expected"
      val (fraction, exponent) =
        case Args of
          [fraction, exponent] => (fraction, exponent)
        | _ => raise ERR "addsub_format_dimensions" "wrong smtfp arity"
    in
      (fcpSyntax.dest_int_numeric_type fraction,
       fcpSyntax.dest_int_numeric_type exponent)
    end

  fun addsub_format_width t =
    let val (fraction, exponent) = addsub_format_dimensions t
    in 1 + fraction + exponent end

  val mul_names =
    Redblackset.addList
      (Redblackset.empty (Lib.pair_compare
        (String.compare, String.compare)),
       [("smtfloat", "smtfp_mul")])

  fun is_mul_const tm =
    Term.is_const tm andalso
    let val {Thy, Name, ...} = Term.dest_thy_const tm
    in Redblackset.member (mul_names, (Thy, Name)) end

  val is_mul_app = is_ternary_app is_mul_const

  fun mul_result_type t =
    case dag_find "fp-mul-domain" is_mul_app t of
      SOME operation => Term.type_of operation
    | NONE => raise ERR "mul_result_type" "no FP multiplication"

  fun mul_format_dimensions t =
    let
      val {Thy, Tyop, Args, ...} =
        Type.dest_thy_type (mul_result_type t)
      val _ = Thy = "smtfloat" andalso Tyop = "smtfp" orelse
        raise ERR "mul_format_dimensions" "smtfp result expected"
      val (fraction, exponent) =
        case Args of
          [fraction, exponent] => (fraction, exponent)
        | _ => raise ERR "mul_format_dimensions" "wrong smtfp arity"
    in
      (fcpSyntax.dest_int_numeric_type fraction,
       fcpSyntax.dest_int_numeric_type exponent)
    end

  fun mul_format_width t =
    let val (fraction, exponent) = mul_format_dimensions t
    in 1 + fraction + exponent end

  val addsub_case_id = "addsub-circuit"
  val mul_case_id = "mul-circuit"

  val addsub_rewrites =
    let open smtfloatTheory
    in
      [smtfloatTheory.smtfp_add_circuit_correspondence,
       smtfloatTheory.smtfp_sub_circuit_correspondence,
       smtfloatTheory.smtfp_add_circuit_RNE_comm,
       smtfloatTheory.smtfp_add_circuit_RTN_pzero,
       smtfloatTheory.smtfp_add_circuit_RTN_right_zero_bits,
       smtfloatTheory.smtfp_add_circuit_nan,
       smtfloatTheory.smtfp_sub_circuit_nan,
       smtfloatTheory.smtfp_bits_pzero,
       smtfloatTheory.smtfp_pzero_bits,
       smtfloatTheory.smtfp_bits_nzero,
       smtfloatTheory.smtfp_nzero_bits]
    end

  val idempotence_laws =
    [smtfloatTheory.smtfp_min_idem, smtfloatTheory.smtfp_max_idem]

  (* Laws by which an operation returns one of its operands. *)
  val value_rewrites = smtfloatTheory.smtfp_mul_one :: idempotence_laws

  (* An equation whose sides the idempotence laws make equal.  A goal without
     a multiplication is not simplified with these laws otherwise: where they
     do not close it, the full circuit would be tried in vain. *)
  local
    val heads = List.map (fn law =>
      Lib.fst (boolSyntax.strip_comb (boolSyntax.lhs
        (#2 (boolSyntax.strip_forall (Thm.concl law)))))) idempotence_laws
    fun is_head term =
      Term.is_const term andalso
      List.exists (fn head => Term.same_const head term) heads
    val law_conv = Conv.FIRST_CONV (List.map Conv.REWR_CONV idempotence_laws)
    fun collapse term =
      if Term.is_comb term andalso Term.is_comb (Term.rator term) andalso
         is_head (Term.rator (Term.rator term)) then
        (law_conv term handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED)
      else raise Conv.UNCHANGED
  in
    fun idempotence_prove t =
      if not (boolSyntax.is_eq t andalso
              dag_contains "fp-idempotence-domain" is_head t) then NONE
      else
        let
          val collapsed = SmtReplayCanon.dag_orientation_conv collapse t
          val (left, right) =
            boolSyntax.dest_eq (boolSyntax.rhs (Thm.concl collapsed))
        in
          if Term.aconv left right then
            SOME (Thm.EQ_MP (Thm.SYM collapsed) (Thm.REFL left))
          else NONE
        end
  end

  fun mul_one_prove t =
  let
    val theorem = smtfloatTheory.smtfp_mul_one
    val (_, consequent) = boolSyntax.dest_imp (Thm.concl theorem)
    val theorem = Drule.INST_TY_TERM (Term.match_term consequent t) theorem
    val (premise, _) = boolSyntax.dest_imp (Thm.concl theorem)
    val premise_thm = simpLib.SIMP_PROVE (bossLib.srw_ss())
      [binary_ieeeTheory.float_value_def,
       binary_ieeeTheory.float_to_real_def,
       smtfloatTheory.canon_def, smtfloatTheory.smtfp_nan_pattern_def,
       wordsTheory.UINT_MAX_def, wordsTheory.INT_MAX_def]
      premise
  in
    Thm.MP theorem premise_thm
  end

  fun is_mul_one_shape t =
    let
      val (_, consequent) =
        boolSyntax.dest_imp (Thm.concl smtfloatTheory.smtfp_mul_one)
    in
      Lib.can (Term.match_term consequent) t
    end

  (* Rewrite only arithmetic producers in a shared proof graph.  Running a
     whole-term simplifier over a large fpa2bv clause repeatedly traverses
     the same encoded Boolean circuit, even though the circuit contains no
     floating-point producer to rewrite. *)
  fun symbolic_arithmetic_dag_conv rewrites root =
    let
      val memo = ref (Redblackmap.mkDict Term.compare :
        (Term.term, Thm.thm) Redblackmap.dict)
      val arithmetic = fn term =>
        is_addsub_app term orelse is_mul_app term
      fun convert term =
        case Redblackmap.peek (!memo, term) of
          SOME theorem => theorem
        | NONE =>
            let
              val theorem =
                if arithmetic term then
                  (simpLib.SIMP_CONV (bossLib.srw_ss()) rewrites term
                   handle Conv.UNCHANGED => Thm.REFL term)
                else if Term.is_comb term then
                  Thm.MK_COMB
                    (convert (Term.rator term),
                     convert (Term.rand term))
                else if Term.is_abs term then
                  let val (variable, body) = Term.dest_abs term
                  in Thm.ABS variable (convert body) end
                else Thm.REFL term
              val _ = memo := Redblackmap.insert (!memo, term, theorem)
            in theorem end
    in convert root end

  fun symbolic_arithmetic_uncapped_with word_prover allow_direct_mul t =
  let
    fun trace_stage stage =
      if OS.Process.getEnv "HOL4_FP_TRACE" = SOME "1" then
        (Feedback.HOL_MESG ("FP symbolic circuit: " ^ stage ());
         TextIO.flushOut TextIO.stdOut)
      else ()
    val _ = trace_stage (fn () => "begin")
    val has_addsub = dag_contains "fp-addsub-domain" is_addsub_const t
    val has_mul = dag_contains "fp-mul-domain" is_mul_const t
    val _ = has_addsub orelse has_mul orelse
      raise ERR "symbolic_arithmetic_prove"
        "not an add/sub/mul rewrite"
    val case_id = if has_mul then mul_case_id else addsub_case_id
    val width =
      if has_mul then mul_format_width t else addsub_format_width t
    val rewrites = if has_mul then value_rewrites else addsub_rewrites
    (* The two-operand circuit scales exponentially in the packed width.
       Refuse standard Float32 and larger formats before expanding it. *)
    val () = if width < SmtResource.max_fp_arithmetic_circuit_width then ()
      else
      SmtResource.raise_limit case_id "packed width is 32 or more"
    (* The goals that need no circuit. *)
    val direct =
      if not has_mul then idempotence_prove t
      else if allow_direct_mul andalso is_mul_one_shape t then
        SOME (mul_one_prove t)
      else NONE
    val normalized =
      case direct of
        SOME theorem => Drule.EQT_INTRO theorem
      | NONE =>
          if SmtResource.dag_nodes_up_to 257 t > 256 then
            symbolic_arithmetic_dag_conv rewrites t
          else
            (simpLib.SIMP_CONV (bossLib.srw_ss()) rewrites t
             handle Conv.UNCHANGED => Thm.REFL t)
    val residue = boolSyntax.rhs (Thm.concl normalized)
    val _ = trace_stage (fn () =>
      ("normalized nodes=" ^ Int.toString
        (SmtResource.dag_nodes_up_to 200001 residue)))
    val residue_thm =
      if Term.aconv residue boolSyntax.T then boolTheory.TRUTH
      else if SmtResource.term_nodes_up_to 257 residue > 256 then
        (trace_stage (fn () => "word graph begin");
         word_prover residue)
      else
        (SmtResource.check_nodes case_id SmtResource.term_nodes_up_to
           SmtResource.max_bitblast_term_nodes residue;
         trace_stage (fn () => "bitblast begin"); tier2_bv_prove residue)
  in
    Thm.EQ_MP (Thm.SYM normalized) residue_thm
  end

  fun symbolic_arithmetic_prove_mode_with word_prover allow_direct_mul t =
    let
      val case_id =
        if dag_contains "fp-mul-domain" is_mul_const t then
          mul_case_id
        else addsub_case_id
    in
      SmtResource.with_bitblast_step_time case_id
        (symbolic_arithmetic_uncapped_with word_prover allow_direct_mul) t
    end

  val symbolic_arithmetic_prove_mode =
    symbolic_arithmetic_prove_mode_with tier2_word_graph_prove

  val symbolic_arithmetic_prove = symbolic_arithmetic_prove_mode true

  fun trace_rung message =
    if OS.Process.getEnv "HOL4_FP_TRACE" = SOME "1" then
      (Feedback.HOL_MESG ("FP prover: " ^ message);
       TextIO.flushOut TextIO.stdOut)
    else ()

  fun next_named_rung name prover t continuation =
    let
      val _ = trace_rung ("begin=" ^ name)
      val result = prover t
      val _ = trace_rung ("done=" ^ name)
    in result end
    handle Feedback.HOL_ERR _ =>
      (trace_rung ("declined=" ^ name);
       continuation ())

  fun fp_prove_with_context_mode word_prover symbolic_prover arith_prove
      eligible_decompositions all_decompositions t =
    let
      fun symbolic continuation =
        next_named_rung "symbolic-arithmetic"
          (* E1(b): checked circuit lowering and terminal BV decision
             handles selected add/sub/mul goals, subject to D4. *)
          (profile "fp(6)(symbolic-arithmetic)" symbolic_prover) t
          continuation
      fun unsupported_fallback () =
        profile "fp(7)(unsupported)" unsupported t
      fun later () =
        let
          val retry_tier2 = ref false
          fun budgeted target =
            (case tier2_bitblast_attempt
                (SmtResource.try_resource_step_time "FloatingPoint")
                all_decompositions target of
               SOME proof => proof
             | NONE =>
                 (retry_tier2 := true;
                  SmtResource.raise_step_time_limit "FloatingPoint"
                    tier2_case_id
                    (SmtResource.max_step_time_for "FloatingPoint")))
            handle error as Feedback.HOL_ERR detail =>
              (if Feedback.top_function_of detail = tier2_residue_id orelse
                  SmtResource.is_limit detail andalso
                  Feedback.top_function_of detail = tier2_case_id then
                 retry_tier2 := true
               else ();
               raise error)
          fun tier2 continuation =
            next_named_rung "tier2-bitblast"
              (profile "fp(5)(tier2-bitblast)" budgeted) t continuation
          fun final () =
            if !retry_tier2 then
              next_named_rung "tier2-retained"
                (profile "fp(5a)(tier2-retained)"
                  (tier2_retained_prove word_prover all_decompositions))
                t unsupported_fallback
            else unsupported_fallback ()
        in
          if dag_contains "fp-arithmetic-domain"
              (is_ternary_app
                (fn tm => is_addsub_const tm orelse is_mul_const tm)) t then
            symbolic (fn () => tier2 final)
          else
            tier2 (fn () => symbolic final)
        end
    in
      if not (has_fp_theory_term t) then
        unsupported t
      else
      next_named_rung "proforma"
        (* E1(a): theorem-net instantiation is the checked procedure for the
           proved FP rewrite schemas.  Its final reflexive-lt fallback is a
           separately D1-gated E1(c) cache. *)
        (profile "fp(1)(proforma)" proforma_prove) t (fn () =>
      next_named_rung "ground-eval"
        (* E1(a): CBV decides closed executable SMT floating-point terms. *)
        (profile "fp(2)(ground-eval)" ground_eval_prove) t (fn () =>
      next_named_rung "bit-decomposition"
        (* E1(a): exact lookup in the finite parser-recorded decomposition
           set plus the checked packed-fields theorem is complete. *)
        (profile "fp(3)(bit-decomposition)"
          (bit_decomposition_prove eligible_decompositions)) t (fn () =>
      next_named_rung "to-real-arith"
        (* E1(b): the supplied arithmetic procedure is general for selected
           fp.to_real residues and fails loudly outside that family. *)
        (profile "fp(4)(to-real-arith)"
          (to_real_arith_prove arith_prove)) t (fn () =>
      later ()))))
    end

  fun fp_prove_with_word_prover word_prover arith_prove
      eligible_decompositions all_decompositions =
    fp_prove_with_context_mode word_prover
      (symbolic_arithmetic_prove_mode_with word_prover false) arith_prove
      eligible_decompositions all_decompositions

  fun fp_prove_with_decompositions_and_arith arith_prove decompositions =
    fp_prove_with_context_mode tier2_word_graph_prove
      symbolic_arithmetic_prove arith_prove decompositions decompositions

end
