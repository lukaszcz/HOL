(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-neutral checked replay support for SMT-LIB FloatingPoint rewrites. *)

structure SmtFpProve =
struct


  val ERR = Feedback.mk_HOL_ERR "SmtFpProve"

  fun profile name f x = Profile.profile_with_exn_name name f x

  val rounding_type =
    Type.mk_thy_type {Thy = "smtfloat", Tyop = "smt_rounding", Args = []}
  fun is_rounding_type ty = ty = rounding_type

  (* A rounding comparison can use the concrete code for either
     constructor. Evaluate only such codes, leaving symbolic modes opaque. *)
  fun prove_rounding_comparison target =
    let
      val (m, n) = boolSyntax.dest_eq (boolSyntax.lhs target)
      val law = Drule.SPECL [m, n]
        smtfloatReplayWordTheory.smtfp_cvc_rounding_compare
      fun code term =
        if Term.is_const (Term.rand term) then bossLib.EVAL term
        else Thm.REFL term
      val codes = Conv.RAND_CONV (Conv.RAND_CONV
        (Conv.THENC (Conv.LAND_CONV code, Conv.RAND_CONV code)))
    in
      if Term.aconv target (Thm.concl law) then law
      else SmtSkeletonProve.exact_conclusion target (Conv.CONV_RULE codes law)
    end

  (* Protect the selected FP operands during normalization and prove
     the resulting word circuit with checked canonical field laws. *)
  fun prove_retained_word_circuit
      {normalize, instantiate, prove_boolean} sources target =
    let
      (* Keep the actual operands through both word and Boolean passes.
         Abstracting the whole word circuit and INSTing it afterward
         unfolds the shared program; normalizing an unprotected field
         projection also descends into the source's choice body. *)
      val pairs = List.map (fn source =>
        (source,if Term.is_var source then source
                else Term.genvar (Term.type_of source))) sources
      val substitutions = List.mapPartial (fn (source,variable) =>
        if Portable.pointer_eq (source,variable) then NONE
        else SOME {redex=variable,residue=source}) pairs
      fun abstract term =
        case List.find (fn (source,_) =>
            Portable.pointer_eq (source,term)) pairs of
          SOME (_,variable) => variable
        | NONE => if Term.is_comb term then
            let
              val (operator,operand) = Term.dest_comb term
              val left = abstract operator
              val right = abstract operand
            in if Portable.pointer_eq (operator,left) andalso
                  Portable.pointer_eq (operand,right) then term
               else Term.mk_comb (left,right) end
          else term
      fun convert_node term =
        SmtFpGraph.convert_word_projection term
        handle Conv.UNCHANGED =>
          if not (SmtFpGraph.lower_atom_domain term) then
            raise Conv.UNCHANGED
          else
            let
              (* A canonical field constraint is parametric in the
                 entire FP value, including an arithmetic result. Lower
                 flags with that value opaque, not its add/sub circuit. *)
              val schema = abstract term
              val law = SmtFpGraph.convert_atom schema
              val _ = SmtResource.check_nodes "trust"
                SmtResource.term_nodes_up_to
                SmtResource.max_bv_replay_term_nodes (Thm.concl law)
            in SmtSkeletonProve.anchor_left term
              (if Portable.pointer_eq (schema,term) then law
               else instantiate substitutions law) end
      val normalized = normalize sources convert_node target
      val residue = boolSyntax.rhs (Thm.concl normalized)
      fun canonical_fact source =
        let
          val variable = Term.genvar (Term.type_of source)
          val base = Drule.ISPECL [variable]
            (Drule.GEN_ALL
              smtfloatReplayRoundingTheory.smtfp_rep_canonical_fields)
          val formula = Thm.concl base
          val beta = Conv.TOP_DEPTH_CONV
            (Conv.FIRST_CONV
              [Conv.REWR_CONV boolTheory.LET_THM,Thm.BETA_CONV]) formula
            handle Conv.UNCHANGED => Thm.REFL formula
          (* Only this bounded field law, before circuit realization,
             receives the actual source. No beta descent visits it. *)
        in instantiate [{redex=variable,residue=source}]
          (Thm.EQ_MP beta base) end
      val facts = List.map canonical_fact sources
      val implication = List.foldr boolSyntax.mk_imp residue
        (List.map Thm.concl facts)
      val circuit_proof = prove_boolean sources implication
      val proof = List.foldl
        (fn (fact, theorem) => Thm.MP theorem fact)
        circuit_proof facts
    in SmtSkeletonProve.exact_conclusion target
      (Thm.EQ_MP (Thm.SYM normalized) proof) end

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

  (* Size steers FP normalization to the shared word graph. *)
  val word_graph_threshold = 256
  fun use_word_graph t =
    SmtResource.term_nodes_up_to word_graph_threshold t > word_graph_threshold

  fun word_circuit_prove_with word_prover t =
    if Term.aconv t boolSyntax.T then boolTheory.TRUTH
    else if use_word_graph t then
      let
        (* Opaque word atoms suffice for purely Boolean certificate steps.
           Their embedded word circuits need not enter the word normalizer
           at all.  A satisfiable abstraction is only an ordinary decline. *)
        val measure = SmtSkeletonProve.term_measure t
        val propositional =
          if SmtResource.exceeds SmtResource.max_skeleton_replay_dag_nodes
              (#dag_nodes measure) then NONE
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
      if use_word_graph residue then
        word_circuit_prove_with word_prover residue
      else if SmtResource.exists_dag bitstringSyntax.is_v2w residue then
        SmtResource.or_else
          (fn () => word_prover residue)
          (fn () => tier2_bv_prove residue)
      else if SmtWordDivider.contains_division residue then
        SmtResource.or_else
          (fn () => tier2_bv_prove residue)
          (fn () => word_prover residue)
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

    (* A single concrete environment must satisfy the context and falsify
       the proposed rewrite.  Candidate values guide the search only: every
       result is checked again after all variables have been replaced. *)
    fun has_checked_joint_rewrite_model assertions definitions target =
      let
        val formulas = target :: assertions @ definitions
        val _ = length (assertions @ definitions) <=
          SmtResource.max_fp_counterexample_assertions orelse
          raise Conv.UNCHANGED
        val _ = List.app (SmtResource.check_nodes
          "concrete-fp-joint" SmtResource.dag_nodes_up_to
          SmtResource.max_bv_replay_term_nodes) formulas
        fun binding equation =
          case Lib.total boolSyntax.dest_eq equation of
            SOME (variable,source) =>
              if Term.is_var variable andalso
                 not (HOLset.member
                   (SmtReplayImport.free_variables_dag source,variable))
              then SOME (Thm.ASSUME equation) else NONE
          | NONE => NONE
        val bindings = List.mapPartial binding (assertions @ definitions)
        val defined = List.map (boolSyntax.lhs o Thm.concl) bindings
        val free = List.foldl (fn (formula,variables) =>
          HOLset.union
            (SmtReplayImport.free_variables_dag formula,variables))
          Term.empty_tmset formulas
        val inputs = List.filter (fn variable =>
          not (List.exists (Term.aconv variable) defined))
          (HOLset.listItems free)
        fun supported variable =
          let val ty = Term.type_of variable in
            ty = Type.bool orelse fp_value variable orelse
            wordsSyntax.is_word_type ty
          end
        val _ = List.all supported inputs orelse raise Conv.UNCHANGED
        val evaluate = new_factor_evaluation ()
        fun literal index variable =
          let val ty = Term.type_of variable in
            if ty = Type.bool then
              if index = 0 then boolSyntax.F else boolSyntax.T
            else if wordsSyntax.is_word_type ty then
              let val width = wordsSyntax.dest_word_type ty in
                if index = 2 then wordsSyntax.mk_word_T width
                else wordsSyntax.mk_n2w
                  (numSyntax.term_of_int (if index = 1 then 1 else 0),width)
              end
            else if fp_value variable then
              let val name = if index = 0 then "smtfp_pzero"
                             else "smtfp_pinf"
                  val value = Term.prim_mk_const
                    {Thy="smtfloat",Name=name}
              in Term.inst (Type.match_type
                   (Term.type_of value) ty) value end
            else raise Conv.UNCHANGED
          end
        fun packed_source word_type source =
          if not (fp_value source) orelse
             SmtReplayImport.has_free_variables_dag source then NONE
          else
            let
              val function_type = Type.mk_type
                ("fun",[Term.type_of source,word_type])
              val pack = Term.inst
                (Type.match_type (Term.type_of pack_bv) function_type)
                pack_bv
              val result = boolSyntax.rhs (Thm.concl
                (evaluate (Term.mk_comb (pack,source))))
            in if wordsSyntax.is_word_literal result then SOME result
               else NONE end
            handle Feedback.HOL_ERR _ => NONE | Conv.UNCHANGED => NONE
        fun candidates variable =
          let
            val ty = Term.type_of variable
            val basic = List.map (fn i => literal i variable) [0,1,2]
            val sourced = if wordsSyntax.is_word_type ty then
              List.mapPartial (fn theorem =>
                let val source = boolSyntax.rhs (Thm.concl theorem) in
                  if Term.type_of source = ty andalso
                     wordsSyntax.is_word_literal source then SOME source
                  else packed_source ty source
                end) bindings
              else []
            fun add (value,values) =
              if List.exists (Term.aconv value) values then values
              else values @ [value]
            val values = List.foldl add [] (sourced @ basic)
          in List.take (values,Int.min (4,length values)) end
        val choices = List.map (fn variable =>
          (variable,candidates variable)) inputs
        val count = Int.min (SmtResource.max_fp_counterexample_samples,
          List.foldl (fn ((_,values),product) =>
            Int.min (SmtResource.max_fp_counterexample_samples,
              product * length values)) 1 choices)
        (* The assumed equations select one environment.  The closed result
           is then evaluated afresh, with no evaluator hypotheses accepted.
           Every constraint and the exact target use these assignments. *)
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
        fun check index =
          let
            val remaining = ref index
            val primitive = List.map (fn (variable,values) =>
              let
                val digit = !remaining mod length values
                val () = remaining := !remaining div length values
              in Thm.ASSUME (boolSyntax.mk_eq
                   (variable,List.nth (values,digit))) end) choices
            val assignments = bindings @ primitive
            val fields = SmtReplayCanon.new_shared_rewriter
              SmtSkeletonProve.anchor_left
                {whole=Lib.K NONE,node=expose}
            fun value formula expected =
              let
                val instance = closed assignments formula
                val exposed = case fields instance of
                    SOME theorem => theorem
                  | NONE => Thm.REFL instance
                val proof = Thm.TRANS exposed
                  (evaluate (boolSyntax.rhs (Thm.concl exposed)))
              in
                Library.check_oracle_tags "SmtFpProve"
                  "concrete joint rewrite" proof;
                null (Thm.hyp proof) andalso
                Term.aconv expected (boolSyntax.rhs (Thm.concl proof))
              end
          in List.all (fn formula => value formula boolSyntax.T)
               (assertions @ definitions) andalso
             value target boolSyntax.F end
          handle Feedback.HOL_ERR _ => false | Conv.UNCHANGED => false
        fun search index =
          index < count andalso (check index orelse search (index + 1))
      in search 0 end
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
      if use_word_graph t then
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

  type atom_bridge_context =
    {fp_canonical_fact_laws :
       (Type.hol_type, Term.term * Thm.thm) Redblackmap.dict ref,
     fp_atom_lowerings : (Term.term, Thm.thm) Redblackmap.dict ref,
     fp_boolean_atom_normalizations :
       (Term.term, Thm.thm) Redblackmap.dict ref,
     source_checks : unit -> Term.term -> (unit -> bool) -> bool,
     fp_source_limit : Term.term -> int,
     get_lowering : unit -> SmtFpGraph.lowering,
     observed_inst : (Term.term, Term.term) Lib.subst -> Thm.thm -> Thm.thm,
     normalize_fp_word_data :
       Term.term list -> Conv.conv -> Conv.conv,
     prove_circuit : Term.term list -> Term.term -> Thm.thm,
     trace_enabled : unit -> bool,
     trust_error : string -> exn,
     opaque_hash : Term.term -> int,
     boolean_dag_bucket_count : int,
     max_cached_theorem_dag_nodes : int}

  fun prove_atom_bridge
      ({fp_canonical_fact_laws, fp_atom_lowerings,
        fp_boolean_atom_normalizations, source_checks, fp_source_limit,
        get_lowering, observed_inst, normalize_fp_word_data, prove_circuit,
        trace_enabled, trust_error, opaque_hash, boolean_dag_bucket_count,
        max_cached_theorem_dag_nodes} : atom_bridge_context) target =
    let
      val bridge_started = Time.now ()
      fun stage_message stage = "CPC FP bridge: " ^ stage ^
        " elapsed=" ^ Time.toString
          (Time.- (Time.now (),bridge_started))
      fun trace_start stage =
        if trace_enabled () then
          (Feedback.HOL_MESG (stage_message stage);
           TextIO.flushOut TextIO.stdOut)
        else ()
      val _ = trace_start "source collection begin"
      fun source_value term =
        SmtFpGraph.is_fp_input term orelse
        (is_rounding_type (Term.type_of term) andalso
         (Term.is_var term orelse boolSyntax.is_select term orelse
          boolSyntax.is_cond term))
      val source_admission =
        SmtSkeletonProve.new_type_admission_context ()
      val check_source = source_checks ()
      fun native_source source = check_source source (fn () =>
        Option.isSome (#raw_size source_admission
          (fp_source_limit source) source) andalso
        (#admit_abstraction source_admission
          "cpc-fp-source-identity" source; true))
      fun source_equal left right =
        Portable.pointer_eq (left,right) orelse
        (#type_id source_admission (Term.type_of left) =
         #type_id source_admission (Term.type_of right) andalso
         native_source left andalso native_source right andalso
         Term.aconv left right)
      val source_seen = Array.array
        (boolean_dag_bucket_count,[] : Term.term list)
      val pointer_bucket = SmtReplayImport.pointer_bucket
        4 boolean_dag_bucket_count
      val sources = ref ([] : Term.term list)
      val source_occurrences = ref ([] : Term.term list)
      fun collect_sources term =
        if List.exists (fn saved => Portable.pointer_eq (saved,term))
            (Array.sub (source_seen,pointer_bucket term)) then ()
        else
          (let val index = pointer_bucket term in
             Array.update (source_seen,index,
               term::Array.sub (source_seen,index))
           end;
           if source_value term then
             (source_occurrences := term :: !source_occurrences;
              if List.exists (fn saved =>
                  Portable.pointer_eq (saved,term)) (!sources) orelse
                 List.exists (fn saved => source_equal saved term)
                   (!sources) then ()
              else sources := term :: !sources)
           else List.app collect_sources
             (SmtResource.term_children term))
      (* Candidate bindings can put a different FP source only in
         the encoded word side. It too must be an opaque parameter:
         otherwise native alias searches and word normalization keep
         revisiting its large, unrelated Skolem body. *)
      val _ = collect_sources target
      val _ = trace_start "source collection complete"
      (* The bridge is parametric in FP operands.  Schematic
         sources keep a large Hilbert-choice/Skolem operand opaque
         while its checked canonical-field law is proved once for
         a variable and then instantiated by the kernel. *)
      val abstract_large =
        SmtResource.dag_nodes_up_to
          (max_cached_theorem_dag_nodes + 1) target >
          max_cached_theorem_dag_nodes orelse
        (let val (left, _) = boolSyntax.dest_eq target
         in Term.type_of left <> Type.bool end
         handle Feedback.HOL_ERR _ => false)
      fun trace_bridge stage =
        if abstract_large andalso
           trace_enabled () then
          (Feedback.HOL_MESG (stage_message stage);
           TextIO.flushOut TextIO.stdOut)
        else ()
      val _ = trace_bridge
        ("sources=" ^ Int.toString (List.length (!sources)))
      (* Source variables are already opaque parameters. Renaming
         them back after realization would make native INST unfold
         the shared circuit, even for a mere variable renaming. *)
      val source_variables = List.map
        (fn source => if Term.is_var source orelse
             not abstract_large then source
           else Term.genvar (Term.type_of source)) (!sources)
      val source_pairs = ListPair.zip (!sources, source_variables)
      (* The source may be a large choice term occurring inside many
         circuit nodes.  A shallow, alpha-invariant fingerprint
         avoids repeatedly alpha-comparing it with unrelated nodes;
         equal fingerprints are only a prefilter, never a proof of
         equality. *)
      fun source_hash _ term = pointer_bucket term
      val source_fingerprints = List.map
        (fn (source, variable) =>
          (source, variable, source_hash 5 source)) source_pairs
      fun source_replacement term =
        (* Even alpha-equal variable occurrences keep their actual
           pointers. They need no abstraction or final renaming. *)
        if Term.is_var term then NONE
        else if abstract_large then
          case List.find (fn (source,_,_) =>
              Portable.pointer_eq (source,term)) source_fingerprints of
            SOME (_,variable,_) => SOME variable
          | NONE =>
              let val fingerprint = source_hash 5 term in
                Option.map (fn (_,variable,_) => variable)
                  (List.find (fn (source,_,saved) =>
                    fingerprint = saved andalso
                    source_equal source term) source_fingerprints)
              end
        else NONE
      val abstraction_memo = Array.array
        (boolean_dag_bucket_count,[] : (Term.term * Term.term) list)
      fun abstraction_peek term = Option.map #2 (List.find
        (fn (saved,_) => Portable.pointer_eq (saved,term))
        (Array.sub (abstraction_memo,pointer_bucket term)))
      fun abstract_sources term =
        case abstraction_peek term of
          SOME result => result
        | NONE =>
            let
              val result =
                case source_replacement term of
                  SOME variable => variable
                | NONE =>
                    if Term.is_comb term then
                      let
                        val operator = Term.rator term
                        val operand = Term.rand term
                        val new_operator = abstract_sources operator
                        val new_operand = abstract_sources operand
                      in
                        if Portable.pointer_eq
                             (operator,new_operator) andalso
                           Portable.pointer_eq (operand,new_operand)
                        then term
                        else Term.mk_comb (new_operator,new_operand)
                      end
                    else term
              val index = pointer_bucket term
              val _ = Array.update (abstraction_memo,index,
                (term,result)::Array.sub (abstraction_memo,index))
            in result end
      val source_substitutions = List.mapPartial
        (fn (source,variable) =>
          if Portable.pointer_eq (source,variable) then NONE
          else SOME {redex=variable,residue=source}) source_pairs
      (* Specialize only bounded local conversion laws, BEFORE word
         and Boolean DAG realization. INST on the final theorem
         would unfold the whole circuit, even for a renaming. *)
      fun specialize_local theorem =
        if List.null source_substitutions then theorem
        else
          let
            val maximum = SmtResource.scaled
              SmtResource.max_skeleton_replay_dag_nodes
            val _ = Option.isSome
                (#raw_size source_admission maximum
                  (Thm.concl theorem)) orelse
              SmtResource.node_limit "trust" maximum
          in observed_inst source_substitutions theorem end
      val schematic_target = target
      val _ = trace_bridge "sources retained"
      val schematic_sources = !sources
      val arithmetic_leaf_ss = simpLib.++
        (bossLib.srw_ss(), wordsLib.WORD_BIT_EQ_ss)
      (* WordGraph realizes small producer laws at each node with
         the actual source opaque. Do not abstract and then INST a
         completed word conversion: that repeats whole-DAG work. *)
      val common_projection =
        if List.null source_substitutions andalso
           List.all Term.is_var (!source_occurrences) then
          fn term => SmtFpGraph.convert_word_projection_in
            (get_lowering ()) term
        else SmtFpGraph.convert_word_projection
      fun convert_word_node term =
        (common_projection term
         handle Conv.UNCHANGED =>
           let
             val (head, _) = boolSyntax.strip_comb term
             val _ = Term.is_const head orelse raise Conv.UNCHANGED
             val {Thy, Name, ...} = Term.dest_thy_const head
           in
             if Thy = "smtfloatReplayWord" andalso
                Name = "smtfp_cvc_unpacked_exponent" then
               Conv.REWR_CONV
                 smtfloatReplayWordTheory.smtfp_cvc_unpacked_exponent_def
                 term
             else if Thy = "smtfloatReplayWord" andalso
                     Name = "smtfp_cvc_unpacked_significand" then
               Conv.REWR_CONV
                 smtfloatReplayWordTheory.smtfp_cvc_unpacked_significand_def
                 term
             else if Thy = "words" andalso
                     Name = "word_compare" then
               Conv.REWR_CONV
                 wordsTheory.word_compare_def term
             else if Thy = "words" andalso
                     Name = "word_2comp" andalso
                     Term.type_of term =
                       wordsSyntax.mk_word_type
                         (fcpSyntax.mk_int_numeric_type 1)
                  then
               Conv.REWR_CONV
                 smtfloatReplayRoundingTheory.word1_neg term
             else if Thy = "fcp" then
               let
                 val (_, arguments) = boolSyntax.strip_comb term
                 val indexed = List.hd arguments
                 val (indexed_head, _) =
                   boolSyntax.strip_comb indexed
                 val _ = Term.is_const indexed_head orelse
                   raise Conv.UNCHANGED
                 val {Thy = indexed_theory,
                      Name = indexed_name, ...} =
                   Term.dest_thy_const indexed_head
               in
                 if indexed_theory = "words" andalso
                    indexed_name = "word_compare" then
                   Conv.REWR_CONV
                     smtfloatReplayRoundingTheory.word_compare_index
                     term
                 else if indexed_theory = "words" andalso
                         indexed_name = "word_add" then
                   (Conv.REWR_CONV
                      smtfloatReplayRoundingTheory.word_add_one_twice_index0
                      term
                    handle Feedback.HOL_ERR _ =>
                      Library.contain_sat blastLib.BIT_BLAST_CONV
                        term)
                 else if indexed_theory = "words" andalso
                         List.exists (fn name =>
                           indexed_name = name)
                           ["word_and", "word_or", "word_xor",
                            "word_1comp", "word_2comp"] then
                   Library.contain_sat blastLib.BIT_BLAST_CONV term
                 else raise Conv.UNCHANGED
               end
             else if List.exists (fn name => Thy = name)
                 ["bit", "prim_rec", "arithmetic"] then
               simpLib.SIMP_CONV arithmetic_leaf_ss [] term
             else raise Conv.UNCHANGED
           end)
        handle Empty => raise Conv.UNCHANGED
      fun local_conversion conversion term =
        let
          val schema = abstract_sources term
          val theorem = conversion schema
        in SmtSkeletonProve.anchor_left term
          (if Portable.pointer_eq (schema,term) then theorem
           else specialize_local theorem)
        end
      val convert_fp_atom =
        if List.null source_substitutions then
          SmtFpGraph.convert_atom_in
            (get_lowering ())
        else local_conversion SmtFpGraph.convert_atom
      (* Actual FP/rounding sources are lexical data leaves, not
         programs to normalize. Use the same exact stop list for
         every word pass, including the small/cost-1 path. *)
      fun normalize_fp_words term =
        normalize_fp_word_data (!source_occurrences)
          convert_word_node term
        handle error as Feedback.HOL_ERR _ =>
          (trace_bridge ("opaque word conversion failed: " ^
             Feedback.exn_to_string error); raise error)
      (* A single proof-local DAG walk determines whether a subtree
         changes while building its checked equality.  NONE means
         reflexivity suffices; only changed branches need MK_COMB.
         This avoids a separate occurrence scan of large word
         circuits before lowering their FP atoms. *)
      val fp_memo = Array.array
        (boolean_dag_bucket_count,
         [] : (Term.term * Thm.thm option) list)
      val fp_lower_nodes = ref 0
      fun fp_memo_index term =
        opaque_hash term
      fun fp_memo_peek term =
        case List.find (fn (saved, _) =>
            Portable.pointer_eq (saved, term))
            (Array.sub (fp_memo, fp_memo_index term)) of
          SOME (_, result) => SOME result
        | NONE => NONE
      fun fp_memo_insert term result =
        let val index = fp_memo_index term in
          Array.update (fp_memo, index,
            (term, result) :: Array.sub (fp_memo, index))
        end
      fun proof_or_refl term result =
        case result of
          SOME theorem => theorem
        | NONE => Thm.REFL term
      (* The instantiated equality constant carries the operand
         type; no traversal of either potentially large operand is
         needed to inspect it. *)
      fun equality_operand_type term =
        let
          val equality = Term.rator (Term.rator term)
          val (operand_type, _) =
            Type.dom_rng (Term.type_of equality)
        in operand_type end
      fun lower_fp_atoms term =
        case fp_memo_peek term of
          SOME (SOME theorem) =>
            SOME (SmtSkeletonProve.anchor_left term theorem)
        | SOME NONE => NONE
        | NONE =>
            let
              val _ = fp_lower_nodes := !fp_lower_nodes + 1
              val _ = if !fp_lower_nodes mod 1000 = 0 then
                  trace_bridge ("FP lowering nodes=" ^
                    Int.toString (!fp_lower_nodes))
                else ()
              val atom = SmtFpGraph.lower_atom_domain term
              val cacheable = atom andalso List.null
                source_substitutions
              val cached = if cacheable then
                  Redblackmap.peek (!(fp_atom_lowerings), term)
                else NONE
              val result =
                case cached of
                  SOME proof => SOME
                    (SmtSkeletonProve.anchor_left term proof)
                | NONE =>
                    if atom then
                      let
                        val _ = trace_bridge
                          "FP atom lowering begin"
                        val proof = convert_fp_atom term
                        val _ = trace_bridge
                          "FP atom lowering complete"
                      in SOME proof end
                    else if Term.is_comb term then
                      let
                        val operator = Term.rator term
                        val operand = Term.rand term
                        val operator_proof =
                          lower_fp_atoms operator
                        val operand_proof =
                          lower_fp_atoms operand
                      in
                        case (operator_proof, operand_proof) of
                          (NONE, NONE) => NONE
                        | _ => SOME (Thm.MK_COMB
                            (proof_or_refl operator operator_proof,
                             proof_or_refl operand operand_proof))
                      end
                    else NONE
              val result = Option.map
                (SmtSkeletonProve.anchor_left term) result
              val _ = fp_memo_insert term result
              val _ = if cacheable then
                  (case result of
                     SOME theorem =>
                       fp_atom_lowerings := Redblackmap.insert
                         (!(fp_atom_lowerings), term, theorem)
                   | NONE => ())
                else ()
            in result end
      (* A deferred CPC obligation may be a Boolean FP clause as
         well as an equality.  In the clause case the same checked
         atom conversion transports the proposition directly. *)
      val equality_target = boolSyntax.is_eq schematic_target
      val (left, right) =
        if equality_target then
          boolSyntax.dest_eq schematic_target
        else (schematic_target, boolSyntax.T)
      val _ = trace_bridge "FP lowering setup complete"
      val direct_fp_equality =
        equality_target andalso
        equality_operand_type schematic_target <> Type.bool
      val _ = trace_bridge "FP equality type classified"
      val left_conversion =
        if direct_fp_equality then Thm.REFL left
        else proof_or_refl left (lower_fp_atoms left)
      val _ = trace_bridge "left FP atoms lowered"
      val right_conversion =
        if direct_fp_equality then Thm.REFL right
        else proof_or_refl right (lower_fp_atoms right)
      val _ = trace_bridge "right FP atoms lowered"
      val left_residue = boolSyntax.rhs
        (Thm.concl left_conversion)
      val right_residue = boolSyntax.rhs
        (Thm.concl right_conversion)
      fun boolean_children term =
        case SmtSkeletonProve.skeleton_children term of
          SOME children => SOME children
        | NONE =>
            let
              val (head, arguments) = boolSyntax.strip_comb term
              val {Thy, Name, ...} = Term.dest_thy_const head
            in
              if Thy = "bool" andalso
                 List.exists (fn saved => Name = saved)
                   ["/\\", "\\/", "==>", "~"] then
                SOME arguments
              else NONE
            end
            handle Feedback.HOL_ERR _ => NONE
      fun normalize_words label passes term =
        let
          fun loop 0 current = current
            | loop remaining current =
                let
                  val residue = boolSyntax.rhs (Thm.concl current)
                  val direct = convert_word_node residue
                    handle Conv.UNCHANGED => Thm.REFL residue
                  val direct_residue = boolSyntax.rhs
                    (Thm.concl direct)
                  val generated_skeleton = Option.isSome
                    (boolean_children direct_residue)
                  val graph =
                    if generated_skeleton then Thm.REFL direct_residue
                    else SmtResource.with_bitblast_step_time label
                      normalize_fp_words direct_residue
                      handle Conv.UNCHANGED => Thm.REFL direct_residue
                  val next = Thm.TRANS direct graph
                  val next_residue = boolSyntax.rhs (Thm.concl next)
                in
                  if Term.aconv residue next_residue then current
                  else if generated_skeleton then
                    Thm.TRANS current next
                  else loop (remaining - 1)
                    (Thm.TRANS current next)
                end
        in loop passes (Thm.REFL term) end
      fun normalize_boolean_atoms term =
        let
          val memo = Array.array (boolean_dag_bucket_count,
            [] : (Term.term * Thm.thm) list)
          fun memo_peek term = Option.map #2 (List.find
            (fn (saved,_) => Portable.pointer_eq (saved,term))
            (Array.sub (memo,pointer_bucket term)))
          val word_equality_laws = ref
            ([] : (Type.hol_type * Term.term * Term.term *
                    Thm.thm) list)
          fun word_equality_schema_direct current =
            let
              val (left, right) = boolSyntax.dest_eq current
              val ty = equality_operand_type current
              val _ = wordsSyntax.is_word_type ty orelse
                raise trust_error "not a word equality"
              val width = Arbnum.toInt
                (fcpLib.index_to_num
                  (wordsSyntax.dest_word_type ty))
              val (left_var, right_var, law) =
                case List.find (fn (saved_type, _, _, _) =>
                    Type.compare (saved_type, ty) = EQUAL)
                    (!word_equality_laws) of
                  SOME (_, saved_left, saved_right, saved_law) =>
                    (saved_left, saved_right, saved_law)
                | NONE =>
                    let
                      val generic_left = Term.genvar ty
                      val generic_right = Term.genvar ty
                      fun bit word index = wordsSyntax.mk_word_bit
                        (numSyntax.mk_numeral
                           (Arbnum.fromInt index), word)
                      val bit_equalities = List.tabulate (width,
                        fn index => boolSyntax.mk_eq
                          (bit generic_left index,
                           bit generic_right index))
                      fun conjunction [] = boolSyntax.T
                        | conjunction [term] = term
                        | conjunction (term :: rest) =
                            boolSyntax.mk_conj
                              (term, conjunction rest)
                      val schema_goal = boolSyntax.mk_eq
                        (boolSyntax.mk_eq
                           (generic_left, generic_right),
                         conjunction bit_equalities)
                      val _ = trace_bridge ("word equality law " ^
                        Int.toString width ^ " begin")
                      val generic_law =
                        wordsLib.WORD_DECIDE schema_goal
                      val _ = trace_bridge "word equality law complete"
                      val _ = word_equality_laws :=
                        (ty, generic_left, generic_right,
                         generic_law) :: !word_equality_laws
                    in
                      (generic_left, generic_right, generic_law)
                    end
            in
              SOME (observed_inst
                [{redex = left_var, residue = left},
                 {redex = right_var, residue = right}] law)
            end
          fun word_equality_schema current =
            SmtResource.or_else
              (fn () => word_equality_schema_direct current)
              (fn () => NONE)
          exception UncacheableBinder
          fun native_cache_key current =
            (SmtResource.dag_nodes_up_to_with_inspector
               (fn node => if Term.is_abs node then
                   raise UncacheableBinder else ())
               max_cached_theorem_dag_nodes current <=
                 max_cached_theorem_dag_nodes andalso
             Option.isSome (SmtReplayImport.bounded_raw_size
               max_cached_theorem_dag_nodes current))
            handle UncacheableBinder => false
          fun walk current =
            case memo_peek current of
              SOME theorem =>
                SmtSkeletonProve.anchor_left current theorem
            | NONE =>
              let
                (* A structural cache key is native work too. Large
                   realized DAGs stay in the pointer-local memo. *)
                val cacheable = native_cache_key current
                val cached = if cacheable then Redblackmap.peek
                    (!(fp_boolean_atom_normalizations),current)
                  else NONE
              in case cached of
                   SOME theorem =>
                     SmtSkeletonProve.anchor_left current theorem
                 | NONE =>
                let
                  val theorem =
                    case boolean_children current of
                      SOME _ =>
                        let
                          val (head, arguments) =
                            boolSyntax.strip_comb current
                        in List.foldl
                          (fn (argument, function) =>
                            Thm.MK_COMB (function, walk argument))
                          (Thm.REFL head) arguments
                        end
                    | NONE =>
                        if Term.type_of current = Type.bool then
                          let
                            (* Normalize common word operands ONCE,
                               before splitting equality into bits.
                               Splitting first repeated a complete
                               word replay beneath each projection. *)
                            val base = normalize_words
                              "cpc-trust-fp-equality-atom" 32 current
                            val residue = boolSyntax.rhs
                              (Thm.concl base)
                          in
                            case boolean_children residue of
                              SOME _ => Thm.TRANS base (walk residue)
                            | NONE =>
                                (case word_equality_schema residue of
                                   NONE => base
                                 | SOME schema =>
                                     let val bits = boolSyntax.rhs
                                       (Thm.concl schema) in
                                       Thm.TRANS base
                                         (Thm.TRANS schema (walk bits))
                                     end)
                          end
                        else Thm.REFL current
                  val theorem =
                    SmtSkeletonProve.anchor_left current theorem
                  val index = pointer_bucket current
                  val _ = Array.update (memo,index,
                    (current,theorem)::Array.sub (memo,index))
                  val _ = if cacheable then
                    fp_boolean_atom_normalizations :=
                      Redblackmap.insert
                        (!(fp_boolean_atom_normalizations),
                         current,theorem)
                    else ()
                in theorem end
              end
        in walk term end
      val left_word =
        if direct_fp_equality then Thm.REFL left_residue
        else if abstract_large then Conv.QCONV
          normalize_fp_words left_residue
        else normalize_words
          "cpc-trust-fp-atom-normalize-left" 1 left_residue
      val _ = trace_bridge "left word atoms normalized"
      val right_word =
        if not equality_target orelse direct_fp_equality then
          Thm.REFL right_residue
        else if abstract_large then Conv.QCONV
          normalize_fp_words right_residue
        else normalize_words
          "cpc-trust-fp-atom-normalize-right" 32 right_residue
      val _ = trace_bridge "right word atoms normalized"
      val left_theorem = Thm.TRANS left_conversion left_word
      val right_theorem = Thm.TRANS right_conversion right_word
      val normalized =
        if direct_fp_equality then
          let
            val atom = convert_fp_atom schematic_target
            val atom_residue = boolSyntax.rhs (Thm.concl atom)
            val word = normalize_boolean_atoms atom_residue
          in Thm.TRANS atom word end
        else if equality_target then
          let
            val equality =
              Term.rator (Term.rator schematic_target)
          in Thm.MK_COMB
            (Thm.MK_COMB (Thm.REFL equality, left_theorem),
             right_theorem) end
        else left_theorem
      val normalized =
        SmtSkeletonProve.anchor_left schematic_target normalized
      val residue = boolSyntax.rhs (Thm.concl normalized)
      val _ = trace_bridge "FP bridge normalized"
      fun canonical_fact source =
        if not (Term.is_var source) andalso abstract_large then
          let
            val variable = #2 (valOf (List.find
              (fn (saved,_) =>
                Portable.pointer_eq (saved,source)) source_pairs))
          in specialize_local (canonical_fact variable) end
        else case if Term.is_var source then
            Redblackmap.peek
              (!(fp_canonical_fact_laws), Term.type_of source)
          else NONE of
          SOME (generic_source, theorem) =>
            observed_inst
              [{redex = generic_source, residue = source}] theorem
        | NONE => let
          val base = Drule.ISPECL [source]
            (Drule.GEN_ALL
              smtfloatReplayRoundingTheory.smtfp_rep_canonical_fields)
          val formula = Thm.concl base
          val beta = Conv.TOP_DEPTH_CONV Thm.BETA_CONV formula
            handle Conv.UNCHANGED => Thm.REFL formula
          val beta_residue = boolSyntax.rhs (Thm.concl beta)
          val lowered = proof_or_refl beta_residue
            (lower_fp_atoms beta_residue)
          val lowered_residue = boolSyntax.rhs (Thm.concl lowered)
          val word = normalize_boolean_atoms lowered_residue
          val theorem = Thm.EQ_MP word
            (Thm.EQ_MP lowered (Thm.EQ_MP beta base))
          val _ =
            if Term.is_var source then
              fp_canonical_fact_laws := Redblackmap.insert
                (!(fp_canonical_fact_laws), Term.type_of source,
                 (source, theorem))
            else ()
        in theorem end
      fun rounding_fact source =
        Drule.SPECL [source]
          smtfloatReplayRoundingTheory.smtfp_rounding_onehot
      val canonical_facts = List.map
        (fn source =>
          if is_rounding_type (Term.type_of source) then
            rounding_fact source
          else canonical_fact source) schematic_sources
      val _ = trace_bridge "canonical facts proved"
      fun prove_from assumptions proofs =
        let
          val implication = List.foldr boolSyntax.mk_imp
            residue assumptions
          val theorem = prove_circuit (!source_occurrences) implication
        in List.foldl
          (fn (proof, result) => Thm.MP result proof)
          theorem proofs
        end
      val proof = prove_from
        (List.map Thm.concl canonical_facts) canonical_facts
      val _ = trace_bridge "Boolean circuit proved"
      val schematic = Thm.EQ_MP (Thm.SYM normalized) proof
      val _ = trace_bridge "FP bridge transported"
      val _ = trace_bridge "FP bridge closed without final INST"
    in schematic end

end
