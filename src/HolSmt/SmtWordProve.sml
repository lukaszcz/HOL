(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtWordProve :> SmtWordProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtWordProve"

  fun profile name f x =
    Profile.profile_with_exn_name name f x

  local
    open wordsSyntax
    val blasted =
      [n2w_tm, word_add_tm, word_sub_tm, word_2comp_tm, word_mul_tm,
       word_and_tm, word_or_tm, word_xor_tm, word_1comp_tm, word_nand_tm,
       word_nor_tm, word_xnor_tm, word_lsl_tm, word_lsr_tm, word_asr_tm,
       word_ror_tm, word_rol_tm, word_lsl_bv_tm, word_lsr_bv_tm,
       word_asr_bv_tm, word_ror_bv_tm, word_rol_bv_tm, word_lt_tm,
       word_le_tm, word_gt_tm, word_ge_tm, word_lo_tm, word_ls_tm,
       word_hi_tm, word_hs_tm, word_msb_tm, word_lsb_tm, word_bit_tm,
       word_extract_tm, word_bits_tm, word_slice_tm, w2w_tm, sw2sw_tm,
       word_concat_tm, word_join_tm, word_reduce_tm, word_replicate_tm,
       word_reverse_tm]
  in
    fun decides t =
      let val head = #1 (boolSyntax.strip_comb t) in
        List.exists (Term.same_const head) blasted
      end
  end

  fun has_word_atom tm =
    Library.term_contains_type wordsSyntax.is_word_type tm

  fun require_bv_family function_name target =
    if has_word_atom target then ()
    else raise ERR function_name "goal is outside the bit-vector family"

  (* A counterexample means only that this decision procedure cannot prove
     the current goal.  Normalize that signal to the ladder's ordinary
     HOL_ERR failure so that the next procedure still gets a chance. *)
  fun word_decider_attempt name prove target =
    prove target
      handle HolSatLib.SAT_cex _ =>
        raise ERR name "word decision procedure found a counterexample"
           | HolSatLib.SAT_satisfiable _ =>
        raise ERR name "word decision procedure found a counterexample"

  (* A BV method among several: in the first pass its own size and time
     limits steer the current rung. A worker timeout retains its diagnostic
     without recording a breach of this envelope. *)
  fun bv_resource_prove_after_admission case_id prove target =
    case SmtResource.current_budget () of
      SmtResource.Unbudgeted => prove target
    | SmtResource.Budgeted =>
        let
          fun work target =
            let
              val maximum = SmtResource.max_bv_replay_term_nodes
              val _ = SmtResource.check_nodes case_id
                SmtResource.term_nodes_up_to maximum target
                handle e as Feedback.HOL_ERR _ =>
                  (SmtResource.budget_breached (); raise e)
            in prove target end
        in
          case SmtResource.try_resource_step_time "BitVector" case_id
                 work target of
            SOME theorem => theorem
          | NONE =>
              (SmtResource.budget_breached ();
               SmtResource.raise_step_time_limit "BitVector" case_id
                 (SmtResource.max_step_time_for "BitVector"))
        end

  fun bv_resource_prove case_id prove target =
    (require_bv_family case_id target;
     bv_resource_prove_after_admission case_id prove target)

  (* Whether a conditional may stay as [operand] of [head]: BBLAST reads the
     application, and the conditional either is a truth value or can be
     named (see [name_conditionals]). *)
  fun bblast_reads application head operand =
    let
      fun word_or_bool tm =
        Term.type_of tm = Type.bool orelse
        wordsSyntax.is_word_type (Term.type_of tm)
    in
      Term.is_const head andalso
      let val {Thy, Name, ...} = Term.dest_thy_const head
      in
        if Thy = "list" andalso Name = "CONS" then
          Term.type_of operand = Type.bool
        else
          word_or_bool operand andalso word_or_bool application andalso
          (Thy = "words" orelse Thy = "fcp" orelse
           List.exists (Term.same_const head)
             [boolSyntax.conjunction, boolSyntax.disjunction,
              boolSyntax.negation, boolSyntax.implication,
              boolSyntax.equality])
      end
    end

  (* The condition on which to split [tm]: that of a conditional function
     being applied, or of an argument BBLAST would not read. *)
  fun unread_condition tm =
    let
      val (head, arguments) = boolSyntax.strip_comb tm
      fun condition conditional = #1 (boolSyntax.dest_cond conditional)
    in
      if Term.same_const head boolSyntax.conditional then
        if List.length arguments > 3 then SOME (List.hd arguments) else NONE
      else
        Option.map condition
          (List.find (fn argument =>
             boolSyntax.is_cond argument andalso
             not (bblast_reads tm head argument)) arguments)
    end

  (* Takes a conditional on a condition whose [value], |- c = T or |- c = F,
     is known to the branch of [clause]. *)
  fun chosen (value, clause) =
    Conv.THENC
      (Conv.RATOR_CONV (Conv.RATOR_CONV (Conv.RAND_CONV
         (Conv.REWR_CONV value))),
       Conv.REWR_CONV clause)

  (* [decided] pairs each condition assumed on the path with the conversion
     that takes a conditional on it to the branch chosen. *)
  fun branch_of decided tm =
    case Lib.total boolSyntax.dest_cond tm of
      NONE => Thm.REFL tm
    | SOME (condition, _, _) =>
        case List.find (Term.aconv condition o Lib.fst) decided of
          NONE => Thm.REFL tm
        | SOME (_, choose) =>
            let val chosen = choose tm
            in Thm.TRANS chosen
                 (branch_of decided (boolSyntax.rhs (Thm.concl chosen)))
            end

  (* [branch_of] on an application: its function part and its arguments. *)
  fun apply_decided decided tm =
    let
      val chosen = branch_of decided tm
      val tm' = boolSyntax.rhs (Thm.concl chosen)
    in
      if Term.is_comb tm' andalso not (boolSyntax.is_cond tm') then
        Thm.TRANS chosen
          (Thm.MK_COMB (apply_decided decided (Term.rator tm'),
                        branch_of decided (Term.rand tm')))
      else chosen
    end

  (* |- tm = if c then .. else .., until no argument needs splitting.  A
     condition is split once on each path. *)
  fun split decided tm =
    case unread_condition tm of
      NONE => NONE
    | SOME condition =>
        let
          fun case_of (hypothesis, introduce, clause) =
            let
              val choose =
                chosen (introduce (Thm.ASSUME hypothesis), clause)
              val decided = (condition, choose) :: decided
              val resolved = apply_decided decided tm
              val result =
                case split decided (boolSyntax.rhs (Thm.concl resolved)) of
                  NONE => resolved
                | SOME further => Thm.TRANS resolved further
            in (result, choose) end
          val clauses = Drule.SPEC_ALL boolTheory.COND_CLAUSES
          val (yes, choose_yes) =
            case_of (condition, Drule.EQT_INTRO, Thm.CONJUNCT1 clauses)
          val (no, choose_no) =
            case_of (boolSyntax.mk_neg condition, Drule.EQF_INTRO,
                     Thm.CONJUNCT2 clauses)
          val lifted = boolSyntax.mk_cond
            (condition, boolSyntax.rhs (Thm.concl yes),
             boolSyntax.rhs (Thm.concl no))
          fun joined (result, choose) =
            Thm.TRANS result (Thm.SYM (choose lifted))
        in
          SOME (Thm.DISJ_CASES
            (Thm.SPEC condition boolTheory.EXCLUDED_MIDDLE)
            (joined (yes, choose_yes)) (joined (no, choose_no)))
        end

  (* A word conditional stands where BBLAST cannot read it, such as under
     a word equality or an adder.  Name each one by a variable, inner ones
     first, and assume each variable's two cases: BBLAST reads those.  The
     result is the goal on the names, with the proof of [tm] from a theorem
     of it; NONE where there is no word conditional.  Conditionals under a
     binder within [tm] stay. *)
  fun name_conditionals tm =
    let
      (* [strip_forall] copies a term that has no binder to strip, and the
         copy shares nothing *)
      val (binders, body) =
        if boolSyntax.is_forall tm then boolSyntax.strip_forall tm
        else ([], tm)
      (* each node with its conditionals named *)
      val seen = SmtReplayCanon.new_pointer_table ()
      (* equal conditionals share one name, so that the atoms around them
         stay equal *)
      val names = ref
        (Redblackmap.mkDict Term.compare :
          (Term.term, Term.term) Redblackmap.dict)
      (* last named first: the conditional, its parts after naming *)
      val named = ref []
      fun name_of conditional parts =
        case Redblackmap.peek (!names, conditional) of
          SOME name => name
        | NONE =>
            let val name = Term.genvar (Term.type_of conditional)
            in
              names := Redblackmap.insert (!names, conditional, name);
              named := (conditional, name, parts) :: !named;
              name
            end
      fun visit tm =
        case SmtPointerTable.probe seen tm of
          SmtPointerTable.Bound renamed => renamed
        | SmtPointerTable.Unbound place =>
            let
              val below =
                if Term.is_comb tm then
                  Term.mk_comb
                    (visit (Term.rator tm), visit (Term.rand tm))
                else tm
              val renamed =
                if boolSyntax.is_cond tm andalso
                   wordsSyntax.is_word_type (Term.type_of tm)
                then name_of tm (boolSyntax.dest_cond below)
                else below
            in SmtPointerTable.settle seen place tm renamed; renamed end
      val renamed = visit body
      fun cases_of (_, name, (c, a, b)) =
        boolSyntax.mk_conj
          (boolSyntax.mk_imp (c, boolSyntax.mk_eq (name, a)),
           boolSyntax.mk_imp
             (boolSyntax.mk_neg c, boolSyntax.mk_eq (name, b)))
      (* |- the two cases, for the conditional itself *)
      fun cases_hold (conditional, _, _) =
        let
          val (condition, _, _) = boolSyntax.dest_cond conditional
          val clauses = Drule.SPEC_ALL boolTheory.COND_CLAUSES
          fun case_holds (hypothesis, introduce, clause) =
            Thm.DISCH hypothesis
              (chosen (introduce (Thm.ASSUME hypothesis), clause)
                 conditional)
        in
          Thm.CONJ
            (case_holds (condition, Drule.EQT_INTRO, Thm.CONJUNCT1 clauses))
            (case_holds (boolSyntax.mk_neg condition, Drule.EQF_INTRO,
                         Thm.CONJUNCT2 clauses))
        end
    in
      if List.null (!named) then NONE
      else
        let
          val inner_first = List.rev (!named)
          val goal = boolSyntax.mk_imp
            (boolSyntax.list_mk_conj (List.map cases_of inner_first),
             renamed)
          val theta = List.map
            (fn (conditional, name, _) => {redex = name, residue = conditional})
            inner_first
          fun justify theorem =
            List.foldr (Lib.uncurry Thm.GEN)
              (Thm.MP (Thm.INST theta theorem)
                 (Drule.LIST_CONJ (List.map cases_hold inner_first)))
              binders
        in
          SOME (goal, justify)
        end
    end

  fun expose_conditionals prove tm =
    if not (SmtResource.exists_dag boolSyntax.is_cond tm) then prove tm
    else
      let
        val lifting = SmtReplayCanon.rewrite_shared
          {whole = fn _ => NONE, node = split []} tm
        val lifted =
          case lifting of
            NONE => tm
          | SOME equation => boolSyntax.rhs (Thm.concl equation)
        val theorem =
          case name_conditionals lifted of
            NONE => prove lifted
          | SOME (goal, justify) => justify (prove goal)
      in
        case lifting of
          NONE => theorem
        | SOME equation => Thm.EQ_MP (Thm.SYM equation) theorem
      end

  val bv_th_lemma_prove_raw =
  let
    val converter = blastLib.BBLAST_CONV_WITH_PROFILES
      (profile "th_lemma[bv](3)(COND_BBLAST:WORD_SIMP_CONV)"
         WordCancelLiteral.WORD_SIMP_CONV)
      (profile "th_lemma[bv](3)(COND_BBLAST:BIT_TAUT_CONV)")
    (* BBLAST_CONV looks for no counterexample, so declining is cheap and
       silent. *)
    fun prove t = Drule.EQT_ELIM (Conv.QCONV converter t)
  in
    profile "th_lemma[bv](3)(COND_BBLAST)" (expose_conditionals prove)
  end

  local
    (* Evaluation needs the actual integer argument of the cast.  Walk
       the graph and settle a cast as soon as its value is known. *)
    fun evaluate_i2w term =
      if integer_wordSyntax.is_i2w term andalso
         not (SmtReplayImport.has_free_variables_dag term) then
        Option.map SOME (Lib.total SmtReplayCanon.ground_evaluate_conv term)
      else NONE
    fun changed (SOME theorem) = theorem
      | changed NONE = raise Conv.UNCHANGED
    fun ground_casts term = changed (SmtReplayCanon.rewrite_shared
      {whole = evaluate_i2w, node = fn _ => NONE} term)
    val rules = SmtSharedSimp.rules (simpLib.++
      (boolSimps.bool_ss, simpLib.rewrites
        [wordsTheory.word_compare_def, HolSmtTheory.word1_conditional_bits]))
    fun simplify term = changed (SmtSharedSimp.normal_form rules [] term)
    val normalize = Conv.THENC (ground_casts, simplify)
    val word1 = wordsSyntax.mk_word_type (fcpSyntax.mk_int_numeric_type 1)
    fun relevant term =
      wordsSyntax.is_word_compare term orelse
      integer_wordSyntax.is_i2w term orelse
      (boolSyntax.is_cond term andalso Term.type_of term = word1)
  in
    fun normalized_blast base target =
      let
        fun unchanged () =
          raise ERR "normalized_blast" "word normalization is unchanged"
        val theorem =
          if SmtResource.exists_dag relevant target then
            (normalize target handle Conv.UNCHANGED => unchanged ())
          else unchanged ()
      in
        Thm.EQ_MP (Thm.SYM theorem)
          (base (boolSyntax.rhs (Thm.concl theorem)))
      end
  end

  fun bv_concat_schema_prove target =
    let
      val _ = boolSyntax.is_eq target orelse
        raise ERR "bv_concat_schema_prove"
          "not a word equality"
      val (left, _) = boolSyntax.dest_eq target
      val _ = wordsSyntax.is_word_type (Term.type_of left) orelse
        raise ERR "bv_concat_schema_prove"
          "equality is not over words"
      val substitutions = ref
        ([] : {redex : Term.term, residue : Term.term} list)
      val sources = ref ([] : (Term.term * Term.term) list)
      val memo = ref
        (Redblackmap.mkDict Term.compare :
          (Term.term, Term.term) Redblackmap.dict)
      fun payload term =
        if wordsSyntax.is_word_literal term then term
        else
          case List.find (fn (source, _) => Term.aconv source term)
              (!sources) of
            SOME (_, variable) => variable
          | NONE =>
              let
                val variable = Term.genvar (Term.type_of term)
                val _ = sources := (term, variable) :: !sources
                val _ = substitutions :=
                  {redex = variable, residue = term} :: !substitutions
              in variable end
      fun abstract term =
        case Redblackmap.peek (!memo, term) of
          SOME result => result
        | NONE =>
            let
              val result =
                if wordsSyntax.is_word_concat term then
                  let
                    val (first, second) =
                      wordsSyntax.dest_word_concat term
                    fun argument part =
                      if wordsSyntax.is_word_concat part then
                        abstract part
                      else payload part
                  in wordsSyntax.mk_word_concat
                    (argument first, argument second) end
                else if Term.is_comb term then
                  Term.mk_comb
                    (abstract (Term.rator term),
                     abstract (Term.rand term))
                else term
              val _ = memo := Redblackmap.insert (!memo, term, result)
            in result end
      val schematic = abstract target
      val _ = List.null (!substitutions) andalso
        raise ERR "bv_concat_schema_prove"
          "no concatenation payload to abstract"
      val _ = if OS.Process.getEnv "HOL4_Z3_REPLAY_TRACE" = SOME "1" then
        (Feedback.HOL_MESG
          ("Z3 BV concat schema: payloads=" ^
           Int.toString (List.length (!substitutions)) ^
           " nodes=" ^
           Int.toString (SmtResource.dag_nodes_up_to 10001 schematic));
         TextIO.flushOut TextIO.stdOut)
        else ()
      val law = Library.replay_BBLAST_PROVE schematic
        handle Feedback.HOL_ERR holerr =>
          (if OS.Process.getEnv "HOL4_Z3_REPLAY_TRACE" = SOME "1" then
             (Feedback.HOL_MESG
               ("Z3 BV concat schema: declined=" ^
                Feedback.message_of holerr);
              TextIO.flushOut TextIO.stdOut)
           else ();
           raise Feedback.HOL_ERR holerr)
             | HolSatLib.SAT_cex _ =>
          raise ERR "bv_concat_schema_prove"
            "schematic word lemma has a counterexample"
      val _ = if OS.Process.getEnv "HOL4_Z3_REPLAY_TRACE" = SOME "1" then
        (Feedback.HOL_MESG "Z3 BV concat schema: proved";
         TextIO.flushOut TextIO.stdOut)
        else ()
      val theorem = Thm.INST (!substitutions) law
      val _ = Term.aconv (Thm.concl theorem) target orelse
        raise ERR "bv_concat_schema_prove"
          "schema endpoint mismatch"
    in theorem end

  val prove = word_decider_attempt "bv-th-lemma" (fn target =>
    (require_bv_family "bv-th-lemma" target;
     SmtResource.or_else
       (fn () => SmtWordRewrite.prove target)
       (fn () =>
          SmtResource.or_else
            (fn () =>
              bv_resource_prove_after_admission
                "bv-th-lemma" bv_concat_schema_prove target)
            (fn () =>
              bv_resource_prove_after_admission "bv-th-lemma"
                (fn t =>
                  let val blast = SmtNonlinearAbstract.prove
                    (word_decider_attempt "bv-th-lemma" bv_th_lemma_prove_raw)
                  in SmtResource.or_else
                       (fn () => blast t) (fn () => normalized_blast blast t)
                  end)
                target))))

end
