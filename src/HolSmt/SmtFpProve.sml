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
       "proforma rewrites, closed executable FP terms, checked " ^
       "packed decompositions, selected symbolic FP predicates, " ^
       "comparisons, abs/neg conversions, fp.to_real arithmetic, " ^
       "and symbolic add/sub/mul/div/sqrt, format conversion and " ^
       "word-to-FP " ^
       "circuits below packed width 32; " ^
       "capability refusal: symbolic FP operations outside those named " ^
       "families or identities outside the proved schemas have no " ^
       "checked reconstruction procedure; resource refusal: selected " ^
       "symbolic predicates, comparisons, and abs/neg conversions and " ^
       "rounded circuits can exceed the term-size or time caps, and " ^
       "rounded circuits with an FP format at packed width 32 or greater " ^
       "are refused; " ^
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

  val ground_eval_conv = SmtFpGraph.ground_eval_conv

  (* Admission predicates must inspect a shared circuit as a DAG, not as its
     potentially exponential expanded tree.  Finding a witness ends the
     scan; absence is certified only after the bounded DAG is complete. *)
  fun dag_find case_id predicate t =
    let
      exception Found of Term.term
      val maximum = SmtResource.scaled SmtResource.max_bitblast_term_nodes
      fun inspect node =
        if predicate node then raise Found node else ()
    in
      (let
         val summary = SmtResource.bounded_structure_with_inspector
           inspect maximum t
       in
          if #complete summary then NONE
          else SmtResource.raise_limit case_id ("DAG exceeds " ^
            Int.toString maximum ^ " nodes")
       end)
      handle Found node => SOME node
    end

  fun dag_contains case_id predicate t =
    Option.isSome (dag_find case_id predicate t)

  fun ground_eval_closed t =
    let
      val saw_binder = ref false
      (* The bounded scan opens abstraction bodies. Variables encountered
         before the first abstraction are free; use the binder-aware check
         after admitting a term that contains abstractions. *)
      fun exposed_variable node =
        if Term.is_abs node then (saw_binder := true; false)
        else not (!saw_binder) andalso Term.is_var node
    in
      not (dag_contains "fp-ground-domain" exposed_variable t) andalso
      (not (!saw_binder) orelse not (SmtReplayImport.has_free_variables_dag t))
    end

  fun ground_eval_prove t =
    if ground_eval_closed t then
      Drule.EQT_ELIM (ground_eval_conv t)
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

  val pack_bv = Term.prim_mk_const {Thy="smtfloat", Name="smtfp_pack_bv"}
  val from_ieee_bv =
    Term.prim_mk_const {Thy="smtfloat", Name="smtfp_from_ieee_bv"}

  fun packed_definition fp word =
    let
      val ty = Type.mk_type ("fun", [Term.type_of fp, Term.type_of word])
      val pack = Term.inst (Type.match_type (Term.type_of pack_bv) ty) pack_bv
    in
      boolSyntax.mk_eq (word, Term.mk_comb (pack, fp))
    end

  fun dest_packed_definition definition =
    let
      val (word, packed) = boolSyntax.dest_eq definition
    in
      if Term.is_comb packed andalso
         Term.same_const (Term.rator packed) pack_bv
      then SOME (Term.rand packed, word)
      else NONE
    end
    handle Feedback.HOL_ERR _ => NONE

  (* Unpacking the canonical representative also works when the source is
     NaN. Specialize the dimension side conditions on the schema before
     inserting the source term. *)
  fun packed_fields definition =
    let
      val (source, word) = valOf (dest_packed_definition definition)
      val source_ty = Term.type_of source
      val word_ty = Term.type_of word
      val schema = smtfloatTheory.smtfp_bits_pack_bv
      val (_, quantified) = boolSyntax.dest_imp (Thm.concl schema)
      val (fp, body) = boolSyntax.dest_forall quantified
      val pack = HolKernel.find_term
        (fn tm => Term.is_comb tm andalso
                  Term.same_const (Term.rator tm) pack_bv) body
      val ty = Type.match_type
        (Type.mk_type ("fun", [Term.type_of fp, Term.type_of pack]))
        (Type.mk_type ("fun", [source_ty, word_ty]))
      val schema = bossLib.SIMP_RULE (bossLib.srw_ss()) []
        (Thm.INST_TYPE ty schema)
      val fp = Term.genvar source_ty
      val bv = Term.genvar word_ty
      val placeholder = Term.genvar word_ty
      val fact = Thm.SPEC fp schema
      val local_definition = packed_definition fp bv
      val template = Term.subst
        [{redex=boolSyntax.rhs local_definition, residue=placeholder}]
        (Thm.concl fact)
      val unpacked = Thm.SUBST
        [{redex=placeholder, residue=Thm.SYM (Thm.ASSUME local_definition)}]
        template fact
    in
      Thm.INST [{redex=fp, residue=source}, {redex=bv, residue=word}] unpacked
    end

  type packed_witness = {source : Term.term, word : Term.term,
                         definition : Term.term, fields : Thm.thm Susp.susp}

  fun witness_fields (witnesses : packed_witness list) =
    List.map (Susp.force o #fields) witnesses

  (* Two packed words of the same source have the same canonical payload.
     Compose the active definitions with checked, sharing-aware transport
     in case the packed source occurrences were allocated independently. *)
  fun packed_alias definition representative =
    let
      val other = Thm.ASSUME definition
      val canonical = Thm.SYM (Thm.ASSUME representative)
      val canonical =
        SmtSkeletonProve.nodewise_exact_left (boolSyntax.rhs definition)
          canonical
    in
      Thm.TRANS other canonical
    end

  fun rewrite_packed [] target = Thm.REFL target
    | rewrite_packed (witnesses : packed_witness list) target =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      fun group (witness, groups) =
        let val source = #source witness in
          Redblackmap.insert (groups, source,
            witness :: Option.getOpt (Redblackmap.peek (groups, source), []))
        end
      val groups = List.foldl group (Redblackmap.mkDict order) witnesses
      val occurrences = Susp.delay (fn () =>
        let
          val words = HOLset.addList (Term.empty_tmset,
            List.map #word witnesses)
          val positions = ref (Redblackmap.mkDict Term.compare)
          fun record tm =
            if Term.is_var tm andalso HOLset.member (words, tm)
               andalso not (Option.isSome (Redblackmap.peek (!positions, tm)))
            then positions := Redblackmap.insert
              (!positions, tm, Redblackmap.numItems (!positions))
            else ()
          val () = SmtResource.app_dag record target
        in !positions end)
      fun index (source, group, rules) =
        let
          val (canonical, others) =
            case group of
              [only] => (only, [])
            | _ =>
                let
                  val positions = Susp.force occurrences
                  val present = List.mapPartial (fn witness =>
                    Option.map (fn n => (n, witness))
                      (Redblackmap.peek (positions, #word witness))) group
                in
                  case Listsort.sort
                    (fn ((a, _), (b, _)) => Int.compare (a, b)) present of
                    [] => (List.hd group, [])
                  | (_, first) :: rest => (first, List.map #2 rest)
                end
          fun alias (witness, rules) =
            Redblackmap.insert (rules, #word witness, Susp.delay (fn () =>
              packed_alias (#definition witness) (#definition canonical)))
        in
          List.foldl alias
            (Redblackmap.insert (rules, source, #fields canonical)) others
        end
      val rules = Redblackmap.foldl index (Redblackmap.mkDict order) groups
      fun rewrite tm =
        case Redblackmap.peek (rules, tm) of
          SOME fact => Susp.force fact
        | NONE => raise Conv.UNCHANGED
    in SmtReplayCanon.dag_orientation_conv rewrite target end

  (* Both encodings of the unpacked IEEE word have the same three fields.
     Instantiate onto a variable and normalize only its fixed-depth spine. *)
  fun ieee_fields tm =
    let
      val (head, word) = Term.dest_comb tm
      val _ = Term.same_const head from_ieee_bv orelse raise Conv.UNCHANGED
      val schema = smtfloatTheory.smtfp_from_ieee_bv_fields
      val (_, quantified) = boolSyntax.dest_imp (Thm.concl schema)
      val (_, body) = boolSyntax.dest_forall quantified
      val schema = bossLib.SIMP_RULE (bossLib.srw_ss()) []
        (Thm.INST_TYPE (Type.match_type
           (Term.type_of (Term.rator (boolSyntax.lhs body)))
           (Term.type_of head)) schema)
      val input = Term.genvar (Term.type_of word)
      val fact = Thm.SPEC input schema
    in
      if wordsSyntax.is_w2w word then
        let
          val source = Lib.fst (wordsSyntax.dest_w2w word)
          val v = Term.genvar (Term.type_of source)
          val resized = wordsSyntax.mk_w2w (v, wordsSyntax.dim_of word)
          val fields = bossLib.SIMP_RULE (bossLib.srw_ss())
            [wordsTheory.word_extract_w2w]
            (Thm.INST [{redex=input, residue=resized}] fact)
        in Thm.INST [{redex=v, residue=source}] fields end
      else Thm.INST [{redex=input, residue=word}] fact
    end

  fun packed_link_prove [] _ =
        raise ERR "packed_link_prove" "no checked packed link"
    | packed_link_prove facts target =
    let
      val (left, right) = boolSyntax.dest_eq target
      val compare = SmtSkeletonProve.new_semantic_order ()
      fun prove (left, right) =
        let
          val lowering = ieee_fields right
            handle Conv.UNCHANGED => Thm.REFL right
                 | Feedback.HOL_ERR _ => Thm.REFL right
          val fields = boolSyntax.rhs (Thm.concl lowering)
          fun matches fact =
            let val (source, packed) = boolSyntax.dest_eq (Thm.concl fact)
            in compare (source, left) = EQUAL andalso
               compare (packed, fields) = EQUAL
            end
        in
          case List.find matches facts of
            SOME fact => Thm.TRANS fact (Thm.SYM lowering)
          | NONE => raise ERR "packed_link_prove" "no checked packed link"
        end
      val theorem = prove (left, right)
        handle Feedback.HOL_ERR _ => Thm.SYM (prove (right, left))
    in
      SmtSkeletonProve.exact_conclusion target theorem
    end

  (* fp(5)(tier2-bitblast) is intentionally guarded before either size
     check.  An unrelated, even very large, FP rewrite belongs to the
     fp(7)(unsupported) boundary rather than to a bit-blast budget. *)
  fun is_tier2_atom_conversion t =
    dag_contains "fp-tier2-domain" SmtFpGraph.lower_atom_domain t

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

  (* Try BBLAST on the residue before simplifying and lifting word
     conditionals. *)
  val tier2_bv_prove =
    let
      val word_ss = simpLib.++
        (simpLib.++ (bossLib.std_ss, wordsLib.WORD_ss),
         wordsLib.WORD_BIT_EQ_ss)
      fun fallback t =
        let
          val normalized = simpLib.SIMP_CONV word_ss [] t
            handle Conv.UNCHANGED => Thm.REFL t
          val residue = boolSyntax.rhs (Thm.concl normalized)
          val residue_thm =
            if Term.aconv residue boolSyntax.T then boolTheory.TRUTH
            else tautLib.TAUT_PROVE residue
              handle Feedback.HOL_ERR _ =>
                SmtWordProve.expose_conditionals
                  (fn goal => Tactical.default_prover
                     (goal, Library.replay_BBLAST_TAC))
                  residue
        in Thm.EQ_MP (Thm.SYM normalized) residue_thm end
    in
      fn t =>
        case (SOME (Library.replay_BBLAST_PROVE_outcome t)
              handle Feedback.HOL_ERR _ => NONE) of
          SOME (Library.Sat_proved theorem) => theorem
        | SOME (Library.Sat_counterexample (SOME evaluation)) =>
            (* A checked false instance ends the search on this residue. *)
            if null (Thm.hyp evaluation) andalso
               boolSyntax.Feq (boolSyntax.rhs (Thm.concl evaluation)) then
              Library.sat_counterexample evaluation
            else fallback t
        | _ => fallback t
    end

  fun use_word_graph t = SmtResource.term_nodes_up_to 257 t > 256

  fun word_circuit_prove_with word_prover t =
    if Term.aconv t boolSyntax.T then boolTheory.TRUTH
    else if use_word_graph t then
      let
        (* Opaque word atoms suffice for purely Boolean certificate steps.
           Their embedded word circuits need not enter the word normalizer
           at all.  A satisfiable abstraction is only an ordinary decline. *)
        val measure = SmtSkeletonProve.term_measure t
        val propositional =
          if #dag_nodes measure > SmtResource.max_skeleton_replay_dag_nodes
          then NONE
          else
            case SmtSkeletonProve.propositional_prove_outcome_in
                (SmtSkeletonProve.new_sat_context ()) t of
              Library.Sat_proved theorem => SOME theorem
            | Library.Sat_counterexample _ => NONE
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

  (* Substitute the checked bit definitions before deciding the word
     formula. Packed FP witnesses stay abstract in this word-only rung. *)
  fun definition_bitblast_uncapped_with word_prover definitions t =
  let
    val _ = SmtResource.exists_dag
      (wordsSyntax.is_word_type o Term.type_of) t orelse
      raise ERR "definition_bitblast_prove" "no packed word in conclusion"
    val free_vars = SmtReplayImport.free_variables_dag t
    fun relevant definition =
      HOLset.member (free_vars, Lib.fst (boolSyntax.dest_eq definition))
      andalso pure_word_definition definition
    val definitions = List.filter relevant definitions
    val _ = if List.null definitions then
        raise ERR "definition_bitblast_prove" "no packed-bit definition"
      else ()
    val definition_thms = List.map Thm.ASSUME definitions
    val normalized =
      Library.checked_definition_rewrite_conv definition_thms t
    val residue = boolSyntax.rhs (Thm.concl normalized)
    val residue_thm =
      if not (use_word_graph residue) andalso
         SmtResource.exists_dag bitstringSyntax.is_v2w residue
      then SmtResource.or_else
        (fn () => word_prover residue)
        (fn () => tier2_bv_prove residue)
      else word_circuit_prove_with word_prover residue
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

  fun tier2_bitblast_uncapped packed =
  let
    val tm = boolSyntax.rhs (Thm.concl packed)
    val simplified =
      simpLib.SIMP_CONV (bossLib.srw_ss())
        (smtfloatTheory.smtfp_from_ieee_bv_fields ::
           wordsTheory.word_extract_w2w :: tier2_rewrites) tm
      handle Conv.UNCHANGED => Thm.REFL tm
    val normalized =
      if Portable.pointer_eq (boolSyntax.lhs (Thm.concl packed), tm)
      then simplified else Thm.TRANS packed simplified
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

  fun tier2_bitblast_attempt time packed t =
    if not (is_tier2_atom_conversion t) then
      raise ERR "tier2_bitblast_prove" "not a Tier-2 atom conversion"
    else
      time tier2_case_id
        (fn t =>
          (SmtResource.check_nodes tier2_case_id SmtResource.term_nodes_up_to
             SmtResource.max_bitblast_term_nodes t;
           tier2_bitblast_uncapped (Susp.force packed))) t

  fun tier2_retained_prove lower_atom word_prover packed =
    let
      (* The FP atom classifier only admits unary and binary applications.
         Inspect that fixed spine before asking for the registered head. *)
      fun candidate head =
        Term.is_const head orelse
        (Term.is_comb head andalso Term.is_const (Term.rator head))
      fun lower term =
        if Term.is_comb term andalso candidate (Term.rator term) then
          if SmtFpGraph.lower_atom_domain term then
            (lower_atom term
             handle SmtFpGraph.Declined _ => raise Conv.UNCHANGED)
          else ieee_fields term
               handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
        else raise Conv.UNCHANGED
      val lowered = SmtReplayCanon.dag_orientation_conv lower
        (boolSyntax.rhs (Thm.concl packed))
      val equality = Thm.TRANS packed lowered
      val residue = boolSyntax.rhs (Thm.concl equality)
      val proof = word_circuit_prove_with word_prover residue
    in Thm.EQ_MP (Thm.SYM equality) proof end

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

  local
    val mul_one = smtfloatTheory.smtfp_mul_one
    val mul_one_left = Conv.CONV_RULE
      (Conv.RAND_CONV (Conv.LAND_CONV
        (Conv.REWR_CONV smtfloatTheory.smtfp_mul_comm))) mul_one

    fun value_rule rewrite law =
      let
        val (_, equation) = boolSyntax.strip_imp (Thm.concl law)
        val (head, arguments) = boolSyntax.strip_comb (boolSyntax.lhs equation)
      in (head, length arguments, rewrite law) end

    fun idempotent law =
      let val rewrite = Conv.REWR_CONV law in
        fn tm =>
          let val (operator, right) = Term.dest_comb tm
              val left = Term.rand operator
          in
            if Portable.pointer_eq (left, right) then rewrite tm
            else
              let val aligned = Thm.AP_TERM operator
                    (SmtReplayTermBridge.nodewise_equality right left)
              in Thm.TRANS aligned
                   (rewrite (boolSyntax.rhs (Thm.concl aligned))) end
          end
      end

    val unconditional =
      List.map (value_rule Conv.REWR_CONV)
        [smtfloatWordRemTheory.smtfp_rem_pzero,
         smtfloatWordRemTheory.smtfp_rem_pinf,
         smtfloatTheory.smtfp_mul_neg_neg] @
      List.map (value_rule idempotent) idempotence_laws

    val translation_rewrites = List.map (value_rule Conv.REWR_CONV)
      (smtfloatWordMulTheory.smtfp_mul_nan_left ::
       smtfloatWordMulTheory.smtfp_mul_nan_right ::
       Drule.CONJUNCTS smtfloatTheory.smtfp_min_max_nan_values) @ unconditional

    (* Evaluate bottom-up, feeding the evaluator compact values. An opaque
       result is not handed back to it as part of a larger expression. *)
    fun new_factor_evaluation () =
      let
        val free_variables = SmtReplayCanon.new_pointer_table ()
        (* The free variables of a shared application are independent of
           which factor reaches it. Abstractions use the binder-aware check. *)
        fun has_free_variables tm =
          if Term.is_comb tm then
            SmtPointerTable.memo free_variables tm (fn () =>
              let val (operator, argument) = Term.dest_comb tm
              in has_free_variables operator orelse has_free_variables argument
              end)
          else if Term.is_abs tm then
            SmtPointerTable.memo free_variables tm (fn () =>
              SmtReplayImport.has_free_variables_dag tm)
          else Term.is_var tm
        val (reduce, value) = SmtFpGraph.new_ground_value_reduction ()
      in fn factor =>
        if has_free_variables factor then
          raise ERR "fp_value_condition" "identity factor is symbolic"
        else
          let
            val reduced = reduce factor
            val result = boolSyntax.rhs (Thm.concl reduced)
          in
            if value result then reduced
            else raise ERR "fp_value_condition" "identity factor is opaque"
          end
      end

    fun new_identity_rules () =
      let
        val conditions = SmtReplayCanon.new_pointer_table ()
        val evaluate = new_factor_evaluation ()
        fun prove_condition _ premise =
          let
            val value_eq = Lib.fst (boolSyntax.dest_conj (Term.rand premise))
            val representative =
              binary_ieeeSyntax.dest_float_value (boolSyntax.lhs value_eq)
            val factor = Term.rand representative
            fun prove () =
              let
                val factor_eq = evaluate factor
                val at_factor = Conv.LAND_CONV
                  (Conv.RAND_CONV (Conv.RAND_CONV (Lib.K factor_eq)))
                val reduced = Conv.RAND_CONV
                  (Conv.BINOP_CONV at_factor) premise
                val proof =
                  ground_eval_prove (boolSyntax.rhs (Thm.concl reduced))
              in Thm.EQ_MP (Thm.SYM reduced) proof end
          in
            case SmtPointerTable.memo conditions factor
                   (fn () => Lib.total prove ()) of
              SOME proof => proof
            | NONE => raise ERR "fp_value_condition" "factor is not one"
          end
        fun conditional law =
          Cond_rewr.COND_REWR_CONV ("fp-value", law) false prove_condition []
      in List.map (value_rule conditional) [mul_one, mul_one_left] end

    (* Select producers by their head and arity before applying a rule.
       Circuit terms are not candidates for recursive pattern matching. *)
    fun rewrite_value rules (head, arguments) tm =
      let
        val applicable = List.filter (fn (operator, arity, _) =>
          Term.same_const head operator andalso length arguments = arity)
          rules
      in Lib.total (Lib.tryfind (fn (_, _, rewrite) => rewrite tm))
           applicable end

    fun follow tm NONE next = next tm
      | follow _ (SOME first) next =
        case next (boolSyntax.rhs (Thm.concl first)) of
          NONE => SOME first
        | SOME second => SOME (Thm.TRANS first second)

    fun fp_value tm =
      let val ty = Term.type_of tm in
        not (Type.is_vartype ty) andalso
        let val {Thy, Tyop, ...} = Type.dest_thy_type ty in
          Thy = "smtfloat" andalso Tyop = "smtfp"
        end
      end

    (* Value laws can change floating-point subterms only. Compare the
       surrounding applications before normalizing their operands, so an
       equation relating a value operation to a word circuit can decline
       at the first differing operator. *)
    fun compatible_value_context pair =
      let
        val seen = Susp.delay (fn () => SmtPointerTable.new
          {hint = fn (left, right) => Word.xorb
             (SmtResource.pointer_code left, SmtResource.pointer_code right),
           initial = 1, plateau = Array.maxLen})
        fun same ((left, right), (other_left, other_right)) =
          Portable.pointer_eq (left, other_left) andalso
          Portable.pointer_eq (right, other_right)
        fun compare (pair as (left, right)) =
          if Portable.pointer_eq (left, right) then true
          else if fp_value left then fp_value right
          else if Term.is_comb left andalso Term.is_comb right then
            SmtPointerTable.memo_with same (Susp.force seen) pair (fn () =>
              let
                val (left_head, left_arg) = Term.dest_comb left
                val (right_head, right_arg) = Term.dest_comb right
              in
                compare (left_head, right_head) andalso
                compare (left_arg, right_arg)
              end)
          else if Term.is_abs left then Term.is_abs right
          else if Term.is_var left then
            Term.is_var right andalso Term.aconv left right
          else Term.same_const left right
      in compare pair end

    fun prove_normalized normalized =
      let
        val (left, right) =
          boolSyntax.dest_eq (boolSyntax.rhs (Thm.concl normalized))
      in
        Thm.EQ_MP (Thm.SYM normalized)
          (SmtReplayTermBridge.nodewise_equality left right)
      end
  in
    (* The circuit methods receive the original goal when these laws do not
       make the two sides equal. *)
    fun value_prove_using rewrites t =
      let
        val open_binder = SmtFpNormalize.binder_opener t
        fun strip depth tm =
          if boolSyntax.is_forall tm then
            let
              val (variable, body) = open_binder depth (Term.rand tm)
              val (rest, equation) = strip (depth+1) body
            in (variable :: rest, equation) end
          else ([], tm)
        val (variables, equation) = strip 0 t
        val _ = boolSyntax.is_eq equation orelse
          raise ERR "value_prove" "expected an equation"
        val (left, right) = boolSyntax.dest_eq equation
        val _ = compatible_value_context (left, right) orelse
          raise ERR "value_prove" "the sides have different contexts"
        val order = SmtFpNormalize.operand_order ()
        val identities = Susp.delay new_identity_rules
        val saw_multiplication = ref false
        val canonical = SmtReplayCanon.new_pointer_table ()
        fun inspect (head, [_, _, _]) =
              if is_mul_const head then saw_multiplication := true else ()
          | inspect _ = ()
        fun unconditional_node tm =
          if Option.isSome (SmtPointerTable.lookup canonical tm) then NONE
          else
            let
              val application = boolSyntax.strip_comb tm
              val _ = inspect application
              val ordered = Option.map (fn rewrite => rewrite tm)
                (order application)
              val result = follow tm ordered (fn current =>
                case rewrite_value rewrites application current of
                  NONE => NONE
                | SOME reduced => follow current (SOME reduced)
                    unconditional_node)
              val normal = case result of NONE => tm
                | SOME th => boolSyntax.rhs (Thm.concl th)
              val _ = ignore (SmtPointerTable.mark canonical normal)
            in result end
        (* A conditional collapse can expose a new unconditional rewrite
           at its parent. Reuse completed nodes and recheck changed ones. *)
        fun conditional_node tm =
          follow tm (unconditional_node tm) (fn current =>
            rewrite_value (Susp.force identities)
              (boolSyntax.strip_comb current) current)
        (* Each opened scope owns its memo. The same source node can
           acquire different bound names at different depths. *)
        fun normalize node =
          let
            fun visit depth tm =
              let
                fun whole input =
                  if Term.is_abs input then
                    let
                      val _ = SmtResource.term_children input
                      val (variable, body) = open_binder depth input
                    in SOME (Option.map (Thm.ABS variable)
                         (visit (depth+1) body)) end
                  else NONE
              in SmtReplayCanon.rewrite_shared {whole = whole, node = node}
                   tm end
          in visit (length variables) end
        fun prove_with_identities source =
          if !saw_multiplication then
            (case normalize conditional_node source of
               SOME normalized => prove_normalized normalized
             | NONE => raise ERR "value_prove" "no FP identity applies")
          else raise ERR "value_prove" "no FP multiplication"
        (* Equality after unconditional rewrites needs no side conditions.
           In particular, proving commutativity does not require evaluating
           either multiplication operand as a candidate for the identity. *)
        val proof =
          if Portable.pointer_eq (left, right) then Thm.REFL left
          else
            case normalize unconditional_node equation of
              NONE =>
                (SmtReplayTermBridge.nodewise_equality left right
                 handle Feedback.HOL_ERR _ => prove_with_identities equation)
            | SOME normalized =>
                (prove_normalized normalized
                 handle Feedback.HOL_ERR _ =>
                   Thm.EQ_MP (Thm.SYM normalized)
                     (prove_with_identities
                       (boolSyntax.rhs (Thm.concl normalized))))
      in
        List.foldr (fn (variable, th) => Thm.GEN variable th) proof variables
      end

    val value_prove = value_prove_using unconditional
    val translation_value_prove =
      let
        open smtfloatTheory
        val prove = value_prove_using translation_rewrites
        fun fp_const name = Term.prim_mk_const {Thy="smtfloat", Name=name}
        val nan = fp_const "smtfp_is_nan"
        val zero = fp_const "smtfp_is_zero"
        val lt = fp_const "smtfp_lt"
        val gt = fp_const "smtfp_gt"
        (* Compile the matchers only on closed schemas whose antecedent
           determines every term parameter. MATCH_MP also walks their
           actual operands and hypotheses for free variables. *)
        fun from_premise law =
          let
            val specialize = Drule.PART_MATCH
              (Lib.fst o boolSyntax.dest_imp) law
          in fn premise => Thm.MP (specialize (Thm.concl premise)) premise end
        val canonical_nan = from_premise (Drule.iffLR smtfp_is_nan_unique)
        val eq_refl = from_premise (Drule.iffRL smtfp_eq_refl)
        val strict_comparisons = from_premise smtfp_lt_comparisons
        val strict_extrema = from_premise smtfp_lt_extrema
        val greater_to_less = from_premise
          (Drule.iffLR (Thm.CONJUNCT1 (Thm.CONJUNCT2 smtfp_comparison_duals)))
        val zero_disjunction = from_premise (Drule.iffLR
          (Thm.CONJUNCT1 (Drule.SPEC_ALL boolTheory.DE_MORGAN_THM)))
        val zero_is_finite = from_premise smtfp_zero_is_finite
        val finite_from_not_nan = from_premise
          (Conv.CONV_RULE Conv.ANTE_CONJ_CONV
            (Drule.iffRL smtfp_is_finite_expansion))

        (* Open the mode binder on the small schema. Simultaneous
           substitution then leaves every inserted term, including a mode
           depending on either operand, untouched. *)
        val product_mode = #1 (boolSyntax.dest_forall
          (Thm.concl smtfp_mul_zero_finite))
        val product_schema = Thm.SPEC product_mode smtfp_mul_zero_finite
        val (product_zero, product_finite) =
          let
            val (premise, _) = boolSyntax.dest_imp (Thm.concl product_schema)
            val (is_zero, is_finite) = boolSyntax.dest_conj premise
          in (Term.rand is_zero, Term.rand is_finite) end
        fun product_zero_fact mode zero_fact finite_fact =
          let
            val zero_operand = Term.rand (Thm.concl zero_fact)
            val finite_operand = Term.rand (Thm.concl finite_fact)
            val types = Type.match_type
              (Term.type_of product_zero) (Term.type_of zero_operand)
            fun binding variable value =
              {redex = Term.inst types variable, residue = value}
            val instance = Thm.INST
              [binding product_mode mode, binding product_zero zero_operand,
               binding product_finite finite_operand]
              (Thm.INST_TYPE types product_schema)
          in Thm.MP instance (Thm.CONJ zero_fact finite_fact) end
        val bool_rewrite = Conv.FIRST_CONV
          (List.map Conv.REWR_CONV (List.concat (List.map
             (Drule.CONJUNCTS o Drule.SPEC_ALL)
             [boolTheory.NOT_CLAUSES, boolTheory.AND_CLAUSES,
              boolTheory.OR_CLAUSES, boolTheory.IMP_CLAUSES,
              boolTheory.COND_CLAUSES, boolTheory.EQ_CLAUSES])))
        fun predicate name value =
          Term.mk_comb (Term.mk_thy_const
            {Thy="smtfloat", Name=name,
             Ty=Type.--> (Term.type_of value, Type.bool)}, value)

        (* Values and predicates use the same exact, typed application
           keys. Only facts proved from the original premise enter the map. *)
        fun under_premise (premise,body) =
          let
            val index_term = SmtResource.new_bounded_term_index_with_types
              {admit_binder=fn _ => false, intern_type=NONE} Array.maxLen
            (* Binder refusal is permanent in this scope. Remember it on
               each shared subtree without caching failures of the index. *)
            val binder_checks = SmtReplayCanon.new_pointer_table ()
            fun binder_free term =
              SmtPointerTable.memo binder_checks term (fn () =>
                not (Term.is_abs term) andalso
                (not (Term.is_comb term) orelse
                 binder_free (Term.rator term) andalso
                 binder_free (Term.rand term)))
            fun index term = if binder_free term then index_term term
                             else NONE
            val seen = SmtReplayCanon.new_pointer_table ()
            val facts = ref (Redblackmap.mkDict Int.compare)
            fun save theorem =
              Option.app (fn id => facts := Redblackmap.insert
                (!facts,id,theorem))
                (index (boolSyntax.lhs (Thm.concl theorem)))
            fun fp_head head =
              Term.is_const head andalso
              #Thy (Term.dest_thy_const head) = "smtfloat"
            fun zero_atom term =
              Term.is_comb term andalso Term.same_const (Term.rator term) zero
            fun negated_zero term =
              boolSyntax.is_neg term andalso zero_atom (Term.rand term)
            fun joint_zero term =
              if boolSyntax.is_conj term then
                let val (left,right) = boolSyntax.dest_conj term
                in zero_atom left andalso zero_atom right end
              else if boolSyntax.is_disj term then
                let val (left,right) = boolSyntax.dest_disj term
                in negated_zero left andalso negated_zero right end
              else false
            fun known term =
              if fp_value term orelse
                 (Term.is_comb term andalso Term.type_of term = Type.bool
                  andalso fp_head (Lib.fst (boolSyntax.strip_comb term)))
                 orelse joint_zero term
              then Option.mapPartial
                (fn id => Redblackmap.peek (!facts,id)) (index term)
              else NONE
            fun record proof =
              if boolSyntax.is_neg (Thm.concl proof) then
                save (Drule.EQF_INTRO proof)
              else save (Drule.EQT_INTRO proof)
            fun order_facts proof =
              let
                val comparisons = strict_comparisons proof
                val left = Thm.CONJUNCT1 comparisons
                val remaining = Thm.CONJUNCT2 comparisons
                val right = Thm.CONJUNCT1 remaining
                val excluded = Thm.CONJUNCT1 (Thm.CONJUNCT2 remaining)
              in
                record proof;
                List.app save (Drule.CONJUNCTS (strict_extrema proof));
                List.app record (Drule.CONJUNCTS comparisons);
                record (zero_disjunction excluded);
                List.app (record o eq_refl) [left,right]
              end
            fun atomic proof =
              let
                val term = Thm.concl proof
                val positive = not (boolSyntax.is_neg term)
                val atom = if positive then term else Term.rand term
                val (head, args) = boolSyntax.strip_comb atom
              in
                if fp_head head andalso List.exists fp_value args andalso
                   binder_free atom then
                  if positive andalso Term.same_const head lt then
                    order_facts proof
                  else if positive andalso Term.same_const head gt then
                    order_facts (greater_to_less proof)
                  else
                    (record proof;
                     if Term.same_const head nan then
                       if positive then save (canonical_nan proof)
                       else record (eq_refl proof)
                     else ())
                else ()
              end
            fun collect proof =
              let val term = Thm.concl proof in
                if not (SmtPointerTable.mark seen term) then ()
                else if boolSyntax.is_conj term then
                  (collect (Thm.CONJUNCT1 proof);
                   collect (Thm.CONJUNCT2 proof))
                else atomic proof
              end
            val _ = collect (Thm.ASSUME premise)
            val _ = Redblackmap.numItems (!facts) > 0 orelse
              raise ERR "translation_value_prove" "no FP value premise"

            fun use_known introduction term = Option.mapPartial
              (fn theorem => Lib.total introduction theorem) (known term)
            val signed_zero = List.map (Drule.PART_MATCH Lib.I)
              (Drule.CONJUNCTS smtfp_zero_predicates)
            fun zero_fact value =
              let val query = predicate "smtfp_is_zero" value in
                case use_known Drule.EQT_ELIM query of
                  NONE => Lib.total (Lib.tryfind (fn rule => rule query))
                    signed_zero
                | proof => proof
              end
            fun finite_fact value =
              let val query = predicate "smtfp_is_finite" value in
                case use_known Drule.EQT_ELIM query of
                  SOME proof => SOME proof
                | NONE => case zero_fact value of
                    SOME proof =>
                      SOME (zero_is_finite proof)
                  | NONE =>
                      (case (use_known Drule.EQF_ELIM
                                 (predicate "smtfp_is_nan" value),
                             use_known Drule.EQF_ELIM
                                 (predicate "smtfp_is_infinite" value)) of
                         (SOME not_nan, SOME not_infinite) =>
                           let
                             val rule = finite_from_not_nan not_nan
                             val antecedent = Lib.fst
                               (boolSyntax.dest_imp (Thm.concl rule))
                             val proof = SmtSkeletonProve.exact_conclusion
                               antecedent not_infinite
                           in SOME (Thm.MP rule proof) end
                       | _ => NONE)
              end
            fun zero_product mode select left right =
              case zero_fact left of
                NONE => NONE
              | SOME is_zero =>
                  Option.map (fn is_finite => Drule.EQT_INTRO
                    (select (product_zero_fact mode is_zero is_finite)))
                    (finite_fact right)
            fun zero_producer_fact head arg =
              if Term.same_const head zero then
                (case boolSyntax.strip_comb arg of
                   (mul, [mode,left,right]) =>
                     if is_mul_const mul then
                       (case zero_product mode Thm.CONJUNCT1 left right of
                          NONE => zero_product mode Thm.CONJUNCT2 right left
                        | proof => proof)
                     else NONE
                 | _ => NONE)
              else NONE
            fun producer_fact head arg =
              case zero_producer_fact head arg of
                SOME theorem => SOME theorem
              | NONE =>
                  if fp_head head andalso fp_value arg then
                    (SOME (SmtFpGraph.simplify_producer_classification
                       known (Term.mk_comb (head, arg)))
                     handle Conv.UNCHANGED => NONE
                          | Feedback.HOL_ERR _ => NONE)
                  else NONE
            fun reflexivity left right =
              if not (fp_value left) then NONE
              else
                case (index left, index right) of
                  (SOME a, SOME b) =>
                    if a = b then SOME (Drule.EQT_INTRO
                      (SmtReplayTermBridge.nodewise_equality left right))
                    else NONE
                | _ => NONE
            fun node_result term =
              let
                val (head, arguments) = boolSyntax.strip_comb term
                fun bool_step () =
                  if List.exists (fn arg => Term.same_const arg boolSyntax.T
                          orelse Term.same_const arg boolSyntax.F) arguments
                  then Lib.total bool_rewrite term else NONE
              in
                case known term of
                  SOME theorem => SOME theorem
                | NONE =>
                    case arguments of
                      [arg] =>
                        (case producer_fact head arg of
                           NONE => bool_step () | some => some)
                    | [left,right] =>
                        if boolSyntax.is_eq term then
                          (case reflexivity left right of
                             NONE => bool_step () | some => some)
                        else bool_step ()
                    | _ => bool_step ()
              end
            fun whole term =
              if Term.is_abs term then SOME NONE
              else Option.map SOME (known term)
            (* A local step follows child congruence before the shared
               rewriter anchors the whole result. Give TRANS the rebuilt
               occurrence even when the indexed fact shares it differently. *)
            fun node term = Option.map (SmtReplayTermBridge.exact_left term)
              (node_result term)
            val rewrite = SmtReplayCanon.new_shared_rewriter
              SmtReplayTermBridge.exact_left {whole=whole,node=node}
            val conversion = case rewrite body of
                SOME theorem => theorem
              | NONE => raise ERR "translation_value_prove" "unchanged body"
            val result = boolSyntax.rhs (Thm.concl conversion)
            val theorem = if Term.same_const result boolSyntax.T
              then boolTheory.TRUTH else prove result
          in Thm.DISCH premise (Thm.EQ_MP (Thm.SYM conversion) theorem) end
      in fn target => if boolSyntax.is_imp target then
           under_premise (boolSyntax.dest_imp target)
         else prove target
      end

    fun symbolic_arithmetic_node has_mul =
      if has_mul then
        let
          val rules = new_identity_rules () @
            List.map (value_rule idempotent) idempotence_laws
        in fn tm => rewrite_value rules (boolSyntax.strip_comb tm) tm end
      else
        let
          val evaluate = new_factor_evaluation ()
          fun condition _ premise = Drule.EQT_ELIM (evaluate premise)
          fun conditional law = Cond_rewr.COND_REWR_CONV
            ("fp-arithmetic", law) false condition []
          val rules = List.map (value_rule conditional)
            [smtfloatTheory.smtfp_add_circuit_correspondence,
             smtfloatTheory.smtfp_sub_circuit_correspondence,
             smtfloatTheory.smtfp_add_circuit_RTN_pzero,
             smtfloatTheory.smtfp_add_circuit_RTN_right_zero_bits,
             smtfloatTheory.smtfp_bits_pzero,
             smtfloatTheory.smtfp_bits_nzero] @
            List.map (value_rule Conv.REWR_CONV)
              [smtfloatTheory.smtfp_add_circuit_nan,
               smtfloatTheory.smtfp_sub_circuit_nan]
          val order = Susp.delay
            (SmtReplayTermBridge.new_term_order_with_binder_order Term.compare)
          val commute = conditional smtfloatTheory.smtfp_add_circuit_RNE_comm
          val circuit = Term.prim_mk_const
            {Thy="smtfloat", Name="smtfp_addsub_circuit"}
          fun ordered (head,[operation]) tm =
                if Term.same_const head pairSyntax.snd_tm then
                  case boolSyntax.strip_comb operation of
                    (producer,[_,_,left,right]) =>
                      if Term.same_const producer circuit andalso
                         Susp.force order (left,right) = GREATER
                      then Lib.total commute tm else NONE
                  | _ => NONE
                else NONE
            | ordered _ _ = NONE
          fun node tm =
            let val application = boolSyntax.strip_comb tm in
              case rewrite_value rules application tm of
                SOME theorem => follow tm (SOME theorem) node
              | NONE => ordered application tm
            end
        in node end

    (* A shared FP equality needs both operands evaluated at the same
       closed assignment. The high finite/subnormal samples stress long
       quotients without inspecting the operation being rewritten. A
       counterexample only rejects this rewrite; it proves no symbolic
       negation. *)
    fun refutes_shared_fp_rewrite packed_facts target =
      let
        val (left,right) = boolSyntax.dest_eq target
        val _ = fp_value left andalso fp_value right orelse
          raise Conv.UNCHANGED
        val {Args = [fraction_type,exponent_type], ...} =
          Type.dest_thy_type (Term.type_of left)
        val fraction = fcpSyntax.dest_numeric_type fraction_type
        val exponent = fcpSyntax.dest_numeric_type exponent_type
        val width = Arbnum.plus1 (Arbnum.+ (fraction,exponent))
        val _ = Arbnum.>= (fraction,Arbnum.two) andalso
          Arbnum.>= (exponent,Arbnum.two) andalso
          Arbnum.<= (width,Arbnum.fromInt
            SmtResource.max_fp_arithmetic_circuit_width) orelse
          raise Conv.UNCHANGED
        val definitions = List.map
          (fn ({definition,...} : packed_witness) => definition)
          (packed_facts ())
        val defined = List.map (boolSyntax.lhs) definitions
        val free = List.foldl (fn (term,variables) =>
          HOLset.union (SmtReplayImport.free_variables_dag term,variables))
          Term.empty_tmset (target :: definitions)
        val inputs = List.filter (fn variable =>
          not (List.exists (Term.aconv variable) defined))
          (HOLset.listItems free)
        val _ = not (null inputs) andalso List.all (fn variable =>
          wordsSyntax.is_word_type (Term.type_of variable) andalso
          wordsSyntax.size_of variable = width) inputs
          orelse raise Conv.UNCHANGED
        val high = Arbnum.plus1 (Arbnum.*
          (Arbnum.- (Arbnum.pow (Arbnum.two,exponent),Arbnum.two),
           Arbnum.pow (Arbnum.two,fraction)))
        val anchors = List.take (inputs,Int.min
          (SmtResource.max_fp_counterexample_anchors,length inputs))
        val ordered_pairs = List.concat (List.map (fn first =>
          List.map (fn second => (first,second))
            (List.filter (fn variable =>
              not (Term.aconv first variable)) anchors)) anchors)
        val candidates = [] ::
          List.map (fn variable => [(variable,high)]) anchors @
          List.map (fn (first,second) =>
            [(first,high),(second,Arbnum.fromInt 3)]) ordered_pairs
        val samples = List.take (candidates,Int.min
          (SmtResource.max_fp_counterexample_samples,length candidates))
        fun closed definitions term =
          let val result = boolSyntax.rhs (Thm.concl
                (Library.checked_definition_rewrite_conv definitions term))
          in
            if SmtReplayImport.has_free_variables_dag result then
              raise Conv.UNCHANGED else result
          end
        fun check changes =
          let
            val evaluate = new_factor_evaluation ()
            fun assignment (variable,value) = Thm.ASSUME
              (boolSyntax.mk_eq (variable,wordsSyntax.mk_n2w
                (numSyntax.mk_numeral value,
                 wordsSyntax.dest_word_type (Term.type_of variable))))
            fun chosen variable =
              case List.find (fn (selected,_) =>
                Term.aconv selected variable) changes of
                SOME (_,value) => value | NONE => Arbnum.zero
            val primitive = List.map (fn variable =>
              assignment (variable,chosen variable)) inputs
            fun add_definition (definition,known) =
              let
                val (word,source) = boolSyntax.dest_eq definition
                val value = boolSyntax.rhs (Thm.concl
                  (evaluate (closed known source)))
                val _ = wordsSyntax.is_word_literal value orelse
                  raise Conv.UNCHANGED
              in known @ [Thm.ASSUME (boolSyntax.mk_eq (word,value))] end
            val assignments = List.foldl add_definition primitive definitions
            fun true_premise premise =
              let val proof = evaluate (closed assignments premise)
              in boolSyntax.Teq (boolSyntax.rhs (Thm.concl proof)) andalso
                 null (Thm.hyp proof) andalso
                 (Library.check_oracle_tags "SmtFpProve"
                    "concrete FP premise" proof; true)
              end
            val _ = List.all true_premise definitions orelse
              raise Conv.UNCHANGED
            val instance = closed assignments target
            val exposed = Conv.EVERY_CONV
              [Conv.REWR_CONV (Thm.SYM smtfloatTheory.smtfp_rep_11),
               Conv.REWR_CONV
                 binary_ieeeTheory.float_component_equality] instance
            val outcome = Thm.TRANS exposed
              (evaluate (boolSyntax.rhs (Thm.concl exposed)))
          in
            Library.check_oracle_tags "SmtFpProve"
              "concrete FP rewrite" outcome;
            null (Thm.hyp outcome) andalso
            boolSyntax.Feq (boolSyntax.rhs (Thm.concl outcome))
          end
          handle Feedback.HOL_ERR _ => false | Conv.UNCHANGED => false
      in List.exists check samples end
      handle Feedback.HOL_ERR _ => false | Conv.UNCHANGED => false

    (* Check that a concrete assignment makes the rewrite false while
       satisfying every packed definition available to the FP methods. *)
    fun refutes_word_rewrite packed_facts target =
      let
        val (left,right) = boolSyntax.dest_eq target
        val left_fp = has_fp_theory_term left
        val right_fp = has_fp_theory_term right
        val pure_word = not left_fp andalso not right_fp
        val _ = left_fp andalso right_fp orelse
          Term.type_of left = Type.bool orelse raise Conv.UNCHANGED
        val _ = left_fp andalso right_fp orelse
          left_fp <> right_fp orelse
          (pure_word andalso SmtWordProve.has_word_atom target) orelse
          raise Conv.UNCHANGED
        fun test () =
          if left_fp andalso right_fp then
            refutes_shared_fp_rewrite packed_facts target
          else
          let
            val _ = SmtResource.check_nodes "concrete-word-rewrite"
              SmtResource.dag_nodes_up_to SmtResource.max_bv_replay_term_nodes
              target
            val left_variables = SmtReplayImport.free_variables_dag left
            val right_variables = SmtReplayImport.free_variables_dag right
            val premises = if pure_word then [] else
              List.map (fn ({definition,...} : packed_witness) => definition)
                (packed_facts ())
            val fixed = List.foldl (fn (premise, variables) =>
              HOLset.union (SmtReplayImport.free_variables_dag premise,
                            variables)) Term.empty_tmset premises
            fun independent fp variables opposite =
              List.filter (fn variable => not fp orelse fp_value variable)
                (HOLset.listItems (HOLset.difference
                  (variables,HOLset.union (opposite,fixed))))
            val left_candidates = independent left_fp left_variables
              right_variables
            val right_candidates = independent right_fp right_variables
              left_variables
            (* The witness varies one input with the packed assignments
               fixed. Leave fully packed rewrites to contextual replay. *)
            val _ = null premises orelse not
              (null left_candidates andalso null right_candidates) orelse
              raise Conv.UNCHANGED
            val word_types = Susp.delay SmtWordGraph.new_type_admission
            fun literal alternate variable =
              let val ty = Term.type_of variable in
                if ty = Type.bool then
                  if alternate then boolSyntax.T else boolSyntax.F
                else if wordsSyntax.is_word_type ty then
                  let
                    val _ = SmtWordGraph.admit_primitive_type
                      (Susp.force word_types) ty
                    val dim = wordsSyntax.dest_word_type ty
                  in
                    if alternate then wordsSyntax.mk_word_T dim
                    else wordsSyntax.mk_n2w (numSyntax.zero_tm,dim)
                  end
                else if fp_value variable then
                  let
                    val name =
                      if alternate then "smtfp_pinf" else "smtfp_pzero"
                    val value = Term.prim_mk_const {Thy="smtfloat",Name=name}
                  in Term.inst (Type.match_type (Term.type_of value) ty) value
                  end
                else raise Conv.UNCHANGED
              end
            val evaluate = new_factor_evaluation ()
            fun packed_word definition =
              let
                val (word,source) = boolSyntax.dest_eq definition
                val inputs = HOLset.listItems
                  (SmtReplayImport.free_variables_dag source)
                fun assign variable = Thm.ASSUME
                  (boolSyntax.mk_eq (variable,literal false variable))
                val closed = boolSyntax.rhs (Thm.concl
                  (Library.checked_definition_rewrite_conv
                    (List.map assign inputs) source))
              in (word,boolSyntax.rhs (Thm.concl (evaluate closed))) end
            val packed = List.map packed_word premises
            val free = HOLset.union
              (HOLset.union (left_variables,right_variables),fixed)
            fun unconstrained variable = not (HOLset.member (fixed,variable))
            val left_inputs = List.filter unconstrained left_candidates
            val right_inputs = List.filter unconstrained right_candidates
            fun initial variable =
              case List.map #2 (List.filter
                     (fn (word,_) => Term.aconv word variable) packed) of
                [] => literal false variable
              | first::rest =>
                  if List.all (Term.aconv first) rest then first
                  else raise Conv.UNCHANGED
            val assignments = List.map (fn variable =>
              (variable,initial variable)) (HOLset.listItems free)
            val compare_fields = Conv.EVERY_CONV
              [Conv.REWR_CONV (Thm.SYM smtfloatTheory.smtfp_rep_11),
               Conv.REWR_CONV binary_ieeeTheory.float_component_equality]
            fun expose term =
              if boolSyntax.is_eq term andalso fp_value (boolSyntax.lhs term)
              then SOME (compare_fields term) else NONE
            val fields = SmtReplayCanon.new_shared_rewriter
              SmtSkeletonProve.anchor_left {whole=Lib.K NONE,node=expose}
            fun assumptions choose =
              List.map (fn (variable,value) => Thm.ASSUME
                (boolSyntax.mk_eq (variable,choose variable value)))
                assignments
            fun instance definitions source = boolSyntax.rhs (Thm.concl
              (Library.checked_definition_rewrite_conv definitions source))
            val base = assumptions (Lib.K Lib.I)
            (* The varied variables are absent from these premises. Check
               their truth once, then reuse it for each possible witness. *)
            val premise_proofs = List.map (evaluate o instance base) premises
            val _ = List.all (boolSyntax.Teq o boolSyntax.rhs o Thm.concl)
              premise_proofs orelse raise Conv.UNCHANGED
            fun false_implication (premise,result) =
              let val implication = Thm.MK_COMB
                (Thm.AP_TERM boolSyntax.implication premise,result)
              in Thm.TRANS implication
                (Rewrite.REWRITE_CONV [boolTheory.IMP_CLAUSES]
                  (boolSyntax.rhs (Thm.concl implication))) end
            fun evaluate_side definitions source =
              let
                val concrete = instance definitions source
                val exposed = case fields concrete of
                    SOME proof => proof
                  | NONE => Thm.REFL concrete
              in Thm.TRANS exposed
                (evaluate (boolSyntax.rhs (Thm.concl exposed))) end
            (* A changed input is exclusive to one side. Reuse the checked
               valuation of the other side across those assignments. *)
            val baseline_left = Susp.delay (fn () => evaluate_side base left)
            val baseline_right = Susp.delay (fn () => evaluate_side base right)
            val equality = Term.rator (Term.rator target)
            fun sample left_proof right_proof =
              let
                val applied = Thm.MK_COMB
                  (Thm.AP_TERM equality (left_proof ()),right_proof ())
                val outcome = Thm.TRANS applied
                  (evaluate (boolSyntax.rhs (Thm.concl applied)))
              in
                if boolSyntax.Feq (boolSyntax.rhs (Thm.concl outcome)) then
                  let
                    val proof = List.foldr false_implication outcome
                      premise_proofs
                  in
                    Library.check_oracle_tags "SmtFpProve"
                      "concrete rewrite" proof;
                    null (Thm.hyp proof) andalso
                    boolSyntax.Feq (boolSyntax.rhs (Thm.concl proof))
                  end
                else false
              end
              handle Feedback.HOL_ERR _ => false | Conv.UNCHANGED => false
            fun vary source selected () =
              evaluate_side (assumptions (fn variable => fn value =>
                if Term.aconv variable selected then literal true variable
                else value)) source
            (* A word circuit may respond only when several bits change.
               Try the upper endpoint of each independent side while
               retaining the checked assignment of the other side. *)
            fun at_maximum inputs source () =
              let val selected = HOLset.addList (Term.empty_tmset,inputs) in
                evaluate_side (assumptions (fn variable => fn value =>
                  if HOLset.member (selected,variable)
                  then literal true variable
                  else value)) source
              end
            fun simultaneous (_ :: _ :: _) = true
              | simultaneous _ = false
            fun left_base () = Susp.force baseline_left
            fun right_base () = Susp.force baseline_right
            fun check_left () = List.exists (fn variable =>
              sample (vary left variable) right_base) left_inputs
            fun check_right () = List.exists (fn variable =>
              sample left_base (vary right variable)) right_inputs
          in
            sample left_base right_base orelse
            (if right_fp then check_left () orelse check_right ()
             else check_right () orelse check_left ()) orelse
            (pure_word andalso
              (simultaneous left_inputs andalso
                 sample (at_maximum left_inputs left) right_base orelse
               simultaneous right_inputs andalso
                 sample left_base (at_maximum right_inputs right)))
          end
        val theory = if pure_word then "BitVector" else "FloatingPoint"
      in Option.getOpt (SmtResource.try_resource_step_time theory
           "concrete-word-rewrite" test (), false) end
      handle Feedback.HOL_ERR _ => false | Conv.UNCHANGED => false

    (* A context model is useful only as a Boolean non-entailment check.
       Assign every free input, then verify every closed assertion with
       kernel evaluation. Asserted equalities may supply candidate values
       for other variables, but none is trusted without that final check. *)
    fun has_checked_assertion_model assertions =
      let
        val _ = length assertions <=
          SmtResource.max_fp_counterexample_assertions orelse
          raise Conv.UNCHANGED
        val _ = List.app (SmtResource.check_nodes
          "concrete-fp-context" SmtResource.dag_nodes_up_to
          SmtResource.max_bv_replay_term_nodes) assertions
        fun definition assertion =
          case Lib.total boolSyntax.dest_eq assertion of
            SOME (variable,source) =>
              if Term.is_var variable andalso
                 not (HOLset.member
                   (SmtReplayImport.free_variables_dag source,variable))
              then SOME (Thm.ASSUME assertion) else NONE
          | NONE => NONE
        val definitions = List.mapPartial definition assertions
        val defined = List.map
          (boolSyntax.lhs o Thm.concl) definitions
        val free = List.foldl (fn (assertion,variables) =>
          HOLset.union
            (SmtReplayImport.free_variables_dag assertion,variables))
          Term.empty_tmset assertions
        val inputs = List.filter (fn variable =>
          not (List.exists (Term.aconv variable) defined))
          (HOLset.listItems free)
        fun supported variable =
          let val ty = Term.type_of variable in
            ty = Type.bool orelse fp_value variable orelse
            wordsSyntax.is_word_type ty
          end
        val _ = List.all supported inputs orelse raise Conv.UNCHANGED
        val anchors = List.take (inputs,Int.min
          (SmtResource.max_fp_counterexample_anchors,length inputs))
        fun unordered_pairs [] = []
          | unordered_pairs (first::rest) =
              List.map (fn second => [first,second]) rest @
              unordered_pairs rest
        val candidates = [] ::
          List.map (fn variable => [variable]) anchors @
          unordered_pairs anchors
        val samples = List.take (candidates,Int.min
          (SmtResource.max_fp_counterexample_samples,length candidates))
        fun literal alternate variable =
          let val ty = Term.type_of variable in
            if ty = Type.bool then
              if alternate then boolSyntax.T else boolSyntax.F
            else if wordsSyntax.is_word_type ty then
              wordsSyntax.mk_n2w
                (numSyntax.term_of_int (if alternate then 1 else 0),
                 wordsSyntax.dest_word_type ty)
            else if fp_value variable then
              let val name = if alternate then "smtfp_pinf"
                             else "smtfp_pzero"
                  val value = Term.prim_mk_const
                    {Thy="smtfloat",Name=name}
              in Term.inst (Type.match_type
                   (Term.type_of value) ty) value end
            else raise Conv.UNCHANGED
          end
        fun closed assignments term =
          let val result = boolSyntax.rhs (Thm.concl
                (Library.checked_definition_rewrite_conv
                  assignments term))
          in if SmtReplayImport.has_free_variables_dag result then
               raise Conv.UNCHANGED else result end
        val compare_fields = Conv.EVERY_CONV
          [Conv.REWR_CONV (Thm.SYM smtfloatTheory.smtfp_rep_11),
           Conv.REWR_CONV binary_ieeeTheory.float_component_equality]
        fun expose term =
          if boolSyntax.is_eq term andalso
             fp_value (boolSyntax.lhs term)
          then Lib.total compare_fields term else NONE
        fun check selected =
          let
            val chosen = HOLset.addList (Term.empty_tmset,selected)
            val primitive = List.map (fn variable => Thm.ASSUME
              (boolSyntax.mk_eq (variable,literal
                (HOLset.member (chosen,variable)) variable))) inputs
            val assignments = definitions @ primitive
            val fields = SmtReplayCanon.new_shared_rewriter
              SmtSkeletonProve.anchor_left
                {whole=Lib.K NONE,node=expose}
            val evaluate = new_factor_evaluation ()
            fun true_assertion assertion =
              let
                val instance = closed assignments assertion
                val exposed = case fields instance of
                    SOME theorem => theorem
                  | NONE => Thm.REFL instance
                val proof = Thm.TRANS exposed
                  (evaluate (boolSyntax.rhs (Thm.concl exposed)))
              in
                Library.check_oracle_tags "SmtFpProve"
                  "concrete FP context" proof;
                null (Thm.hyp proof) andalso
                boolSyntax.Teq (boolSyntax.rhs (Thm.concl proof))
              end
          in List.all true_assertion assertions end
          handle Feedback.HOL_ERR _ => false | Conv.UNCHANGED => false
        fun test () = List.exists check samples
      in Option.getOpt (SmtResource.try_resource_step_time
        "FloatingPoint" "concrete-fp-context" test (),false) end
      handle Feedback.HOL_ERR _ => false | Conv.UNCHANGED => false

  end

  (* Children settle before their producer can inspect its local rule.
     Neither multiplication conditions nor add/sub laws simplify an
     operand's entire shared expression as a term tree. *)
  fun symbolic_arithmetic_dag_conv has_mul =
    let
      val arithmetic = symbolic_arithmetic_node has_mul
      fun node term =
        if boolSyntax.is_eq term andalso Portable.pointer_eq
             (boolSyntax.lhs term,boolSyntax.rhs term) then
          SOME (Drule.EQT_INTRO (Thm.REFL (boolSyntax.lhs term)))
        else arithmetic term
    in
      SmtReplayCanon.new_shared_rewriter SmtSkeletonProve.anchor_left
        {whole=Lib.K NONE,node=node}
    end

  fun symbolic_arithmetic_uncapped_with word_prover t =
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
      SmtResource.refuse_limit case_id "packed width is 32 or more"
    val rewrite = simpLib.SIMP_CONV (bossLib.srw_ss ()) rewrites
    val normalized =
      if SmtResource.term_nodes_up_to 257 t > 256 then
        symbolic_arithmetic_dag_conv has_mul t
      else
        (let val theorem = rewrite t
         in if SmtReplayCanon.equality_operands_alpha_equal
              (Thm.concl theorem) then NONE else SOME theorem end
         handle Conv.UNCHANGED => NONE)
    val normalized =
      case normalized of SOME theorem => theorem
      | NONE => raise ERR "symbolic_arithmetic_prove"
          "floating-point arithmetic rewrites did not change the goal"
    val residue = boolSyntax.rhs (Thm.concl normalized)
    val _ = trace_stage (fn () =>
      ("normalized nodes=" ^ Int.toString
        (SmtResource.dag_nodes_up_to 200001 residue)))
    val residue_thm =
      if Term.aconv residue boolSyntax.T then boolTheory.TRUTH
      else if use_word_graph residue then
        (trace_stage (fn () => "word graph begin");
         (* The residue may keep floating-point terms, which the word prover
            takes as atoms: a model then does not refute the goal. *)
         word_prover residue)
      else
        (SmtResource.check_nodes case_id SmtResource.term_nodes_up_to
           SmtResource.max_bitblast_term_nodes residue;
         trace_stage (fn () => "bitblast begin"); tier2_bv_prove residue)
  in
    Thm.EQ_MP (Thm.SYM normalized) residue_thm
  end

  fun symbolic_arithmetic_prove_with word_prover t =
    let
      val case_id =
        if dag_contains "fp-mul-domain" is_mul_const t then
          mul_case_id
        else addsub_case_id
    in
      SmtResource.with_bitblast_step_time case_id
        (symbolic_arithmetic_uncapped_with word_prover) t
    end

  val symbolic_arithmetic_prove =
    symbolic_arithmetic_prove_with SmtWordGraph.prove_with_retained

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

  fun fp_prove_with_context_mode lower_atom word_prover symbolic_prover
      arith_prove refuted packed_facts t =
    let
      fun symbolic continuation =
        next_named_rung "symbolic-arithmetic"
          (* E1(b): checked circuit lowering and terminal BV decision
             handles selected add/sub/mul goals, subject to D4. *)
          (profile "fp(6)(symbolic-arithmetic)" symbolic_prover) t
          continuation
      fun unsupported_fallback () = profile "fp(7)(unsupported)" unsupported t
      fun later () =
        let
          val retry_tier2 = ref false
          val packed = Susp.delay (fn () => rewrite_packed (packed_facts ()) t)
          fun budgeted target =
            (case tier2_bitblast_attempt
                (SmtResource.try_resource_step_time "FloatingPoint")
                packed target of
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
                  (fn _ => tier2_retained_prove lower_atom word_prover
                     (Susp.force packed)))
                t unsupported_fallback
            else unsupported_fallback ()
        in
          (* The checked witness covers the goal and every active
             packed definition available to the remaining FP methods. *)
          if refuted () then
            raise ERR "fp_prove" "rewrite has a concrete counterexample"
          else if dag_contains "fp-arithmetic-domain"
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
      next_named_rung "value"
        (profile "fp(4a)(value)" value_prove) t (fn () =>
      next_named_rung "proforma"
        (* E1(a): theorem-net instantiation is the checked procedure for the
           proved FP rewrite schemas.  Its final reflexive-lt fallback is a
           separately D1-gated E1(c) cache. *)
        (profile "fp(1)(proforma)" proforma_prove) t (fn () =>
      next_named_rung "ground-eval"
        (* E1(a): CBV decides closed executable SMT floating-point terms. *)
        (profile "fp(2)(ground-eval)" ground_eval_prove) t (fn () =>
      next_named_rung "packed-definition"
        (profile "fp(3)(packed-definition)"
          (fn tm => packed_link_prove (witness_fields (packed_facts ())) tm))
        t (fn () =>
      next_named_rung "to-real-arith"
        (* E1(b): the supplied arithmetic procedure is general for selected
           fp.to_real residues and fails loudly outside that family. *)
        (profile "fp(4)(to-real-arith)"
          (to_real_arith_prove arith_prove)) t later))))
    end

  (* A change of witnesses affects field lowering and the word obligation.
     The preceding value and arithmetic rungs already saw the source. *)
  fun fp_prove_with_packed_witnesses word_prover facts t =
    packed_link_prove (witness_fields facts) t
    handle Feedback.HOL_ERR _ =>
      SmtResource.with_resource_step_time "FloatingPoint" "packed-witness"
        (fn target => tier2_retained_prove SmtFpGraph.lower_atom word_prover
          (rewrite_packed facts target)) t

  fun fp_prove_with_word_prover word_prover arith_prove refuted packed_facts =
    fp_prove_with_context_mode SmtFpGraph.lower_atom word_prover
      (symbolic_arithmetic_prove_with word_prover)
      arith_prove refuted packed_facts

  fun fp_prove_with_atom_lowering lower_atom arith_prove facts =
    fp_prove_with_context_mode lower_atom SmtWordGraph.prove_with_retained
      symbolic_arithmetic_prove arith_prove (Lib.K false) (fn () => facts)

  val fp_prove_with_decompositions_and_arith =
    fp_prove_with_atom_lowering SmtFpGraph.lower_atom

end
