(* Copyright (c) 2009-2012 Tjark Weber. All rights reserved. *)

(* Functions to invoke the Z3 SMT solver *)

structure Z3 = struct

  (* returns SAT if Z3 reported "sat", UNSAT if Z3 reported "unsat"; the
     stream is left positioned after the status line *)
  fun is_sat_stream instream =
    case TextIO.inputLine instream of
      NONE => SolverSpec.UNKNOWN NONE
    | SOME line =>
        let
          val trimmed = Substring.dropl Char.isSpace (Substring.full line)
        in
          if Substring.isPrefix "(error" trimmed then
            SolverSpec.UNKNOWN (SOME line)
          else
            case String.tokens Char.isSpace line of
              ["sat"] => SolverSpec.SAT NONE
            | ["unsat"] => SolverSpec.UNSAT NONE
            | ["unknown"] => SolverSpec.UNKNOWN NONE
            | _ => is_sat_stream instream
        end

  fun is_sat_file path =
    SolverSpec.with_input_file path is_sat_stream

  val configured_executable = SolverSpec.configured_executable
    {override = "HOL4_Z3_EXECUTABLE", fallback = "Z3", command = "z3"}

  fun is_configured () = Option.isSome (configured_executable ());

  val error_msg =
    "Z3 not configured: install z3 on PATH or set the " ^
    "HOL4_Z3_EXECUTABLE environment variable to point to the Z3 executable.";

  fun executable_string () =
    Option.getOpt (configured_executable (), "<unconfigured>")

  fun timeout_option () =
    " -t:" ^ Int.toString (SolverSpec.configured_timeout_milliseconds ())

  fun with_timeout_option cmd_stem =
    timeout_option () ^ cmd_stem

  val max_capture_file_bytes = 64 * 1024 * 1024
  val max_capture_invocation_bytes = 96 * 1024 * 1024
  val max_capture_time = Time.fromSeconds 15

  fun capture_file_bytes source =
    Position.toInt (OS.FileSys.fileSize source)
    handle Overflow => max_capture_file_bytes + 1

  val copy_file_bounded_memory = SolverSpec.copy_file_bounded_memory

  (* HOL4_Z3_PROOF_CAPTURE_DIR enables exact solver artifact capture.
     Streaming the copy avoids allocating a proof-sized ML string.  A single
     invocation-local closure selects unique, non-overwriting targets and
     bounds file bytes, aggregate bytes, and copy time.  Refused or failed
     observation is diagnostic only and cannot replace a solver result. *)
  fun z3_capture_for_directory directory =
    let
      val targets = ref ([] : (string * string) list)
      val captured_bytes = ref 0
      fun path stem extension =
        OS.Path.concat (directory, stem ^ extension)
      fun occupied stem = List.exists
        (fn extension => OS.FileSys.access (path stem extension, []))
        [".smt2", ".out", ".meta"]
      fun unique_stem base =
        let
          fun choose 0 =
                if occupied base then choose 1 else base
            | choose suffix =
                let val candidate = base ^ "-" ^ Int.toString suffix
                in
                  if occupied candidate then choose (suffix + 1)
                  else candidate
                end
        in
          choose 0
        end
      fun target_for key =
        case List.find (fn (saved_key, _) => saved_key = key) (!targets) of
          SOME (_, stem) => stem
        | NONE =>
            let
              val stem = unique_stem ("z3-" ^ OS.Path.file key)
              val _ = targets := (key, stem) :: !targets
            in
              stem
            end
      fun capture cmd_stem key stage source =
        let
          val _ = OS.FileSys.mkDir directory
            handle SysErr _ =>
              if OS.FileSys.isDir directory then ()
              else raise Fail "capture directory is unavailable"
          val stem = target_for key
          val extension = if stage = "input" then ".smt2" else ".out"
          val target = path stem extension
          val metadata = path stem ".meta"
          val bytes = capture_file_bytes source
          val _ =
            if bytes > max_capture_file_bytes then
              raise Fail ("file exceeds " ^
                Int.toString max_capture_file_bytes ^ " bytes")
            else if !captured_bytes > max_capture_invocation_bytes - bytes then
              raise Fail ("invocation exceeds " ^
                Int.toString max_capture_invocation_bytes ^ " bytes")
            else if OS.FileSys.access (target, []) then
              raise Fail "capture target already exists"
            else ()
          fun remove_partial () = SolverSpec.remove_temp target
          val _ =
            (SmtResource.run_clock
               (fn copy => Timeout.apply max_capture_time copy ())
               (fn _ => raise Fail "diagnostic capture time limit reached")
               (fn () => copy_file_bounded_memory source target)
             handle exn =>
               SmtResource.resolve_diagnostic_exception exn remove_partial
                 (fn original => raise original))
          val _ = captured_bytes := !captured_bytes + bytes
          val _ =
            if stage <> "input" orelse OS.FileSys.access (metadata, []) then ()
            else
              Library.write_strings_to_file metadata
                ["command=", cmd_stem, "<input-file> > <output-file>\n",
                 "capture_key=", key, "\n",
                 "max_file_bytes=", Int.toString max_capture_file_bytes,
                 "\nmax_invocation_bytes=",
                 Int.toString max_capture_invocation_bytes,
                 "\nmax_copy_seconds=",
                 LargeInt.toString (Time.toSeconds max_capture_time), "\n"]
        in
          ()
        end handle exn =>
          if SmtResource.terminal_diagnostic_exception exn then raise exn
          else ()
    in
      capture
    end

  fun z3_capture_for_invocation () =
    Option.map z3_capture_for_directory
      (SolverSpec.get_nonempty_env "HOL4_Z3_PROOF_CAPTURE_DIR")

  fun mk_Z3_fun name pre cmd_stem post goal =
    case configured_executable () of
      SOME file =>
        SolverSpec.invoke
          {capture = z3_capture_for_invocation (), validate = NONE} pre
          (fn _ => file ^ with_timeout_option cmd_stem) post goal
    | NONE =>
        raise Feedback.mk_HOL_ERR "Z3" name error_msg

  (* e.g. "Z3 version 4.5.0 - 64 bit" *)
  fun parse_Z3_version fname =
    let
      val s = SolverSpec.with_input_file fname TextIO.inputAll
      val tokens = String.tokens Char.isSpace s
    in
      case tokens of
        "Z3" :: "version" :: version :: _ => version
      | _ => "0"
    end
    handle exn =>
      if SolverSpec.terminal_capture_exception exn then raise exn else "0"

  val Z3version =
    case configured_executable () of
      NONE => "0"
    | SOME file => SolverSpec.probe_version file "-version" parse_Z3_version

  fun configured_version () =
    if Z3version = "0" then NONE else SOME Z3version

  fun version_string () =
    case configured_version () of
      SOME version => version
    | NONE => "<undiscoverable>"

  fun major_version version =
    case String.tokens (fn c => c = #".") version of
      major :: _ => SOME major
    | [] => NONE

  val z3_414_affected_array_logics = [
    "ALIRA", "ANIA", "ANIRA",
    "AUFDTLIA", "AUFDTLIRA", "AUFDTNIRA", "AUFBVDT"
  ]

  fun decimal_component s =
    s <> "" andalso List.all Char.isDigit (String.explode s)

  fun is_z3_414_version version =
    case String.tokens (fn c => c = #".") version of
      [major, minor, patch] =>
        major = "4" andalso minor = "14" andalso decimal_component patch
    | _ => false

  (* The floating-point logics whose names Z3 knows. *)
  val z3_floating_point_logics =
    ["ALL", "FP", "QF_BVFP", "QF_FP", "QF_FPLRA"]

  fun rejects_unknown_fp_logic version =
    case List.map Int.fromString (String.tokens (fn c => c = #".") version) of
      SOME major :: SOME minor :: _ => major > 4 orelse
        major = 4 andalso minor >= 14
    | _ => false

  (* Z3 4.14.1 rejects Array under these seven non-QF logic names with
     "unknown sort 'Array'".  ALL is a sound superset and the unchanged
     queries passed direct probes on every supported Z3 anchor.  This policy
     belongs at the Z3 boundary: the inferred logics remain valid SMT-LIB and
     are accepted by the other supported solvers and Z3 minor versions. *)
  fun z3_logic_policy version
      ({features = SmtLib.LogicFeatures {arrays, floating_point, ...},
        inferred_logic, reason}
       : {features : SmtLib.logic_features,
          inferred_logic : string, reason : string}) =
    let
      fun version_is test =
        case version of SOME v => test v | NONE => false
      fun widen why =
        SOME {logic = "ALL", reason = reason ^ "; " ^ why}
      fun one_of logics =
        List.exists (fn logic => logic = inferred_logic) logics
    in
      if version_is is_z3_414_version andalso arrays andalso
         one_of z3_414_affected_array_logics
      then widen "Z3 4.14.x array-logic compatibility widening to ALL"
      (* No supported Z3 version recognizes the FP array logic names.
         Older versions ignore them, while newer versions reject the sorts. *)
      else if floating_point andalso
              (arrays orelse version_is rejects_unknown_fp_logic) andalso
              not (one_of z3_floating_point_logics)
      then widen "Z3 knows no logic of this name, widened to ALL"
      else NONE
    end

  fun z3_translation_with_policy policy get_proof version =
    SmtLib.goal_to_SmtLib_translation_for_solver
      {policy = policy, dialect = SmtLib.Z3LambdaArray,
       apply_operator = SmtLib.ApplyUnderscore, get_proof = get_proof,
       target = SOME {solver = "Z3", version = version}}

  fun z3_translation get_proof version =
    z3_translation_with_policy (z3_logic_policy version) get_proof version

  fun goal_to_SmtLib_translation_for_version version =
    z3_translation false version

  val plain_check_sat_command = "(check-sat)\n"
  val quantified_proof_check_sat_command = "(check-sat-using smt)\n"
  (* Z3 gives some proofs only after quantifier elimination. *)
  val eliminating_proof_check_sat_command =
    "(check-sat-using (then qe smt))\n"

  (* This policy is intentionally a function of translation metadata, not of
     rendered SMT-LIB text.  LogicFeatures combines a structural scan of the
     translated HOL terms with exact provenance from generated-forall emitters,
     without inspecting comments, symbols, or String literals.
     [quantified_command] checks a query that has quantifiers. *)
  fun proof_check_sat_command quantified_command quantifiers =
    if quantifiers then quantified_command else plain_check_sat_command

  (* The translation with the plain check command, and whether the query has
     quantifiers. *)
  fun proof_translation version goal =
    let
      val has_quantifiers = ref false
      fun policy (selection as
          {features = SmtLib.LogicFeatures {quantifiers, ...}, ...}) =
        (has_quantifiers := quantifiers; z3_logic_policy version selection)
      val (translation, strings) =
        z3_translation_with_policy policy true version goal
    in
      (translation, strings, !has_quantifiers)
    end

  fun with_check_sat_command selected =
    List.map (fn command =>
      if command = plain_check_sat_command then selected else command)

  fun goal_to_SmtLib_with_get_proof_translation_for_version version goal =
    let
      val (translation, strings, quantifiers) = proof_translation version goal
    in
      (translation,
       with_check_sat_command
         (proof_check_sat_command quantified_proof_check_sat_command
            quantifiers) strings)
    end

  (* Z3 (Linux/Unix), SMT-LIB file format, no proofs *)
  fun z3_smt_oracle_with simp_tac =
    mk_Z3_fun "Z3_SMT_Oracle"
      (fn goal =>
        let
          val (goal, _) = SolverSpec.simplify simp_tac goal
          val (_, strings) =
            goal_to_SmtLib_translation_for_version (configured_version ()) goal
        in
          ((), strings)
        end)
      " -smt2 -file:"
      (Lib.K is_sat_file)

  val z3_smt_oracle =
    SmtLib.with_interpreted_oracle_question (Lib.K false)
      SmtLib.UninterpretedSetAlgebra z3_smt_oracle_with SmtLib.Z3_SIMP_TAC

  (* Only Z3 4.x is supported: legacy 2.x/3.x proof support (PROOF_MODE) has
     been removed, and those binaries reject the 4.x command line outright.
     Callers use this to skip tests rather than fail them, so a version that
     cannot be discovered counts as unsupported. *)
  fun is_v4 () =
    case configured_version () of
      SOME version => major_version version = SOME "4"
    | NONE => false

  fun is_v4_configured () = is_configured () andalso is_v4 ()

  (* disable `pp.simplify_implies` so that Z3's AST pretty-printer doesn't
     mangle `asserted` proof rules, which would cause a mismatch against the
     goal's assumption list *)
  val proof_option = " proof=true pp.simplify_implies=false"

  val proof_cmd_stem = proof_option ^ " -smt2 -file:"

  fun current_proof_cmd_stem () = with_timeout_option proof_cmd_stem

  fun command_string cmd_stem =
    executable_string () ^ cmd_stem ^ "<input-file> > <output-file>"

  val hol_err_string = SolverSpec.hol_err_string

  fun call_context cmd_stem check_sat =
    "Z3 version: " ^ version_string () ^ "\n" ^
    "Z3 command: " ^ command_string cmd_stem ^ "\n" ^
    "Z3 check command: " ^ check_sat

  fun raise_with_context function phase cmd_stem check_sat holerr =
    raise Feedback.mk_HOL_ERR "Z3" function
      ("Z3 " ^ phase ^ " failed\n" ^
       call_context cmd_stem check_sat ^
       "underlying HOL_ERR: " ^ hol_err_string holerr)

  fun quiet f = SolverSpec.quiet f ()

  val unsupported_proof_symbol_diagnostic =
    "Z3_PROOF_SYMBOL_UNSUPPORTED"

  fun is_unknown_proof_symbol_error holerr =
    Feedback.top_structure_of holerr = "SmtLib_Parser" andalso
    Feedback.top_function_of holerr =
      SmtLib_Parser.unknown_symbol_origin
    handle Feedback.HOL_ERR _ => false

  (* Classify only the parser's exact no-dictionary-entry boundary.  Builder
     errors for registered proof symbols and every other parser failure
     retain their original classification and context. *)
  fun classify_proof_parse_error holerr =
    if is_unknown_proof_symbol_error holerr then
      raise Feedback.mk_HOL_ERR "Z3" "classify_proof_parse_error"
        (unsupported_proof_symbol_diagnostic ^ ": " ^
         Feedback.message_of holerr)
    else
      raise Feedback.HOL_ERR holerr

  (* Z3 (Linux/Unix), SMT-LIB file format, with proofs *)
  (* One checked call: [simp_tac] preprocesses the goal, and
     [check_command] gives the check command from whether the query has
     quantifiers. *)
  fun z3_smt_prover_with check_command simp_tac =
    mk_Z3_fun "Z3_SMT_Prover"
      (fn goal =>
        let
          val (goal, validation) = SolverSpec.simplify simp_tac goal
          val (translation, strings, quantifiers) =
            proof_translation (configured_version ()) goal
          val check_sat = check_command quantifiers
          val goal = SmtLib.sent_goal translation goal
        in
          (((goal, validation), translation, check_sat),
           with_check_sat_command check_sat strings)
        end)
      proof_cmd_stem
      (fn ((goal, validation), translation, check_sat) =>
        fn outfile =>
          let
            fun contextualize_parse exn =
              if SmtResource.terminal_diagnostic_exception exn then raise exn
              else
                case exn of
                  Feedback.HOL_ERR holerr =>
                    (classify_proof_parse_error holerr
                     handle Feedback.HOL_ERR classified =>
                       raise_with_context "Z3_SMT_Prover" "proof parse"
                         (current_proof_cmd_stem ()) check_sat classified)
                | _ =>
                    raise Feedback.mk_HOL_ERR "Z3" "Z3_SMT_Prover"
                      ("Z3 proof parse failed\n" ^
                       call_context (current_proof_cmd_stem ()) check_sat ^
                       "underlying exception: " ^ General.exnMessage exn)
            fun parse_proof instream =
              Z3_ProofParser.parse_stream_with_version
                (SmtLib.parser_dicts_for_solver_translation "Z3" translation)
                (version_string ()) instream
              handle exn => contextualize_parse exn
            fun work instream =
              let
                val result = is_sat_stream instream
              in
                case result of
                  SolverSpec.UNSAT NONE =>
                  let
                    val (As, g) = goal
                    val _ = if Library.trace () > 1 then
                        Feedback.HOL_MESG "HolSmtLib: parsing Z3 proof"
                      else ()
                    val proof = SolverSpec.quiet parse_proof instream
                    val _ = if Library.trace () > 1 then
                        Feedback.HOL_MESG "HolSmtLib: checking Z3 proof"
                      else ()
                    val thm = quiet (fn () =>
                      (Z3_ProofReplay.check_proof_with_definitions
                          (SmtLib.translation_definitions translation))
                        (As, g, proof))
                      handle Feedback.HOL_ERR holerr =>
                        raise_with_context "Z3_SMT_Prover" "proof replay"
                          (current_proof_cmd_stem ()) check_sat holerr
                  in
                    SolverSpec.finish_refutation "Z3_SMT_Prover"
                      validation g thm
                  end
                | _ => result
              end
          in
            SolverSpec.with_input_file outfile work
          end)

  (* After UNKNOWN, reduce executable regex replacements, if the goal has
     any that can be, and ask Z3 again about the resulting query: a checked
     prover's certificate, which SolverSpec.simplify transports to the
     original HOL goal, or an oracle's verdict.  Its SAT is about the reduced
     query, so it counts only if the original goal is satisfiable by
     evaluation. *)
  fun reduce_ground_regex_replace goal =
    let
      fun ground_replace tm =
        SmtStringProve.ground_regex_replace_conv tm
        handle Conv.UNCHANGED => SmtSeqProve.ground_regex_replace_conv tm
      val replace = Conv.DEPTH_CONV ground_replace
      val bounded = SmtStringProve.with_string_budget
        "z3-ground-regex-replace" replace
      val rewrite = Tactical.CHANGED_TAC (Tactical.THEN
        (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE bounded),
         Tactic.CONV_TAC bounded))
    in
      SOME (SolverSpec.simplify rewrite goal)
      handle Feedback.HOL_ERR _ => NONE
           | Conv.UNCHANGED => NONE
    end

  fun ask_reduced_query prover (query, validate) goal =
    let val no_answer = SolverSpec.UNKNOWN NONE
    in
      case (prover query handle Feedback.HOL_ERR _ => no_answer) of
        SolverSpec.UNSAT (SOME theorem) =>
          SolverSpec.UNSAT (SOME (validate [theorem]))
      | result as SolverSpec.UNSAT NONE => result
      | result as SolverSpec.SAT _ =>
          (case SmtSeqProve.ground_seq_regex_satisfiable goal of
             SOME _ => result
           | NONE => no_answer)
      | _ => no_answer
    end

  fun ground_regex_retry prover =
    SolverSpec.prepared_retry
      {after = [SolverSpec.Unknown], prepare = reduce_ground_regex_replace,
       ask = ask_reduced_query prover}

  val checked_simp_tac =
    let
      fun compute_selected term =
        if boolSyntax.is_eq term orelse boolSyntax.is_imp term then
          (Drule.EQT_INTRO (SmtFpProve.translation_value_prove term)
           handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED)
        else SmtSeqProve.ground_last_indexof_conv term
    in SmtLib.Z3_CHECKED_SIMP_TAC compute_selected end

  val usual_check_command =
    proof_check_sat_command quantified_proof_check_sat_command

  val z3_smt_prover = z3_smt_prover_with usual_check_command checked_simp_tac

  fun Z3_SMT_Oracle goal =
    SolverSpec.with_retries [ground_regex_retry z3_smt_oracle] z3_smt_oracle
      goal

  fun Z3_SMT_Prover goal =
    let
      (* what the first call learns about its query *)
      val quantified = ref false
      fun first_check_command quantifiers =
        (quantified := quantifiers; usual_check_command quantifiers)
      val quantifier_elimination_retry : SolverSpec.retry =
        {after = [SolverSpec.Unknown], applies = fn _ => !quantified,
         prover = z3_smt_prover_with
           (proof_check_sat_command eliminating_proof_check_sat_command)
           checked_simp_tac}
    in
      SolverSpec.with_retries
        [SmtLib.interpreted_retry SmtLib.UninterpretedSetAlgebra
           (z3_smt_prover_with usual_check_command) checked_simp_tac,
         ground_regex_retry z3_smt_prover,
         quantifier_elimination_retry]
        (z3_smt_prover_with first_check_command checked_simp_tac) goal
    end

end
