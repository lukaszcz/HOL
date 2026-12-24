(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtWordProve :> SmtWordProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtWordProve"

  fun profile name f x =
    Profile.profile_with_exn_name name f x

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
              val observed = SmtResource.term_nodes_up_to maximum target
              val _ = if observed <= maximum then ()
                      else SmtResource.budget_breached ()
              val _ = SmtResource.check_limit case_id maximum observed
            in prove target end
        in
          case SmtResource.try_resource_step_time "BitVector" case_id
                 work target of
            SOME theorem => theorem
          | NONE =>
              (SmtResource.budget_breached ();
               SmtResource.raise_step_time_limit "BitVector" case_id
                 SmtResource.max_bv_replay_step_time)
        end

  fun bv_resource_prove case_id prove target =
    (require_bv_family case_id target;
     bv_resource_prove_after_admission case_id prove target)

  (* [f (if b then x else y)], unless [f] is a conditional missing an
     argument: lifting out of one conditional's condition or branch exchanges
     the two, so the rewriting would never end. *)
  fun lift_from_operand tm =
    if Term.same_const (Lib.fst (boolSyntax.strip_comb (Term.rator tm)))
         boolSyntax.conditional then
      Conv.NO_CONV tm
    else
      Conv.REWR_CONV boolTheory.COND_RAND tm

  val conditional_lift_conv =
    Conv.QCONV (Conv.TOP_DEPTH_CONV (Conv.ORELSEC
      (Conv.REWR_CONV boolTheory.COND_RATOR, lift_from_operand)))

  val bv_th_lemma_prove_raw =
  let
    val prove = blastLib.BBLAST_PROVE_WITH_CONVERSION
      (blastLib.BBLAST_CONV_WITH_PROFILES
        (profile "th_lemma[bv](3)(COND_BBLAST:WORD_SIMP_CONV)"
           WordCancelLiteral.WORD_SIMP_CONV)
        (profile "th_lemma[bv](3)(COND_BBLAST:BIT_TAUT_CONV)"))
    (* BBLAST reads a conditional only at some positions.  Lift the others
       out if it cannot decide [t] as it stands; a counterexample may be one
       to its abstraction of them. *)
    fun decide t =
      let
        fun lifted failure =
          let
            val lifting = conditional_lift_conv t
            val t' = boolSyntax.rhs (Thm.concl lifting)
          in
            if Term.aconv t t' then raise failure
            else Thm.EQ_MP (Thm.SYM lifting) (prove t')
          end
      in
        prove t
        handle failure as Feedback.HOL_ERR _ => lifted failure
             | failure as HolSatLib.SAT_cex _ => lifted failure
             | failure as HolSatLib.SAT_satisfiable _ => lifted failure
      end
  in
    profile "th_lemma[bv](3)(COND_BBLAST)" decide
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
       (fn () =>
         bv_resource_prove_after_admission
           "bv-th-lemma" bv_concat_schema_prove target)
       (fn () =>
         bv_resource_prove_after_admission
           "bv-th-lemma" bv_th_lemma_prove_raw target)))

end
