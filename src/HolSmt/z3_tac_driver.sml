(* Command-line Z3 driver for SMT-LIB conformance tests: checked Z3_TAC by
   default; with --oracle, the verdicts of Z3_ORACLE_TAC's solver call on
   HolSmt's translation of each check-sat query. *)

fun z3_tac_usage () =
  "Usage: " ^ CommandLine.name () ^ " <input.smt2> <logic> [--oracle]\n"

fun z3_tac_extra_args () =
  case !BuildHeap_CLINE.buildheap_extra_data of
    SOME payload => String.fields (fn c => c = #"\n") payload
  | NONE => []

fun z3_tac_args () =
  case CommandLine.arguments () of
    args as [_, _] => args
  | args as [_, _, "--oracle"] => args
  | _ => z3_tac_extra_args ()

val z3_tac_oracle =
  case z3_tac_args () of [_, _, "--oracle"] => true | _ => false

(* Outcomes are PASS, FAIL, UNSUPPORTED or TIMEOUT. *)
fun z3_tac_emit outcome fields =
  print (String.concatWith "\n"
    ((if z3_tac_oracle then "Z3_ORACLE_" else "Z3_TAC_") ^ outcome ::
     fields) ^ "\n")

exception Z3_Tac_Exit of OS.Process.status

(* Do not exit below the snapshot finalizer: OS.Process.exit does not unwind
   it, and would leave a snapshot behind for every diagnostic. *)
fun z3_tac_die outcome fields =
  (z3_tac_emit outcome fields;
   raise Z3_Tac_Exit OS.Process.failure)

(* A build heap has no active theory.  Native SMT datatypes create HOL
   types, so establish an ephemeral theory before a driver elaborates them. *)
val _ =
  case Thm.getCT () of
    NONE => Feedback.quiet_messages Theory.new_theory "HolSmtDriver"
  | SOME _ => ()

val _ = SmtLib_Datatypes.empty_name_map

fun z3_tac_query_name query =
  case query of
    SmtLib_Parser.QueryCheckSat {assumptions = [], ...} => "check-sat"
  | SmtLib_Parser.QueryCheckSat _ => "check-sat-assuming"
  | SmtLib_Parser.QueryGetProof => "get-proof"
  | SmtLib_Parser.QueryGetUnsatAssumptions => "get-unsat-assumptions"
  | SmtLib_Parser.QueryGetUnsatCore => "get-unsat-core"
  | SmtLib_Parser.QueryGetModel => "get-model"
  | SmtLib_Parser.QueryGetValue _ => "get-value"
  | SmtLib_Parser.QueryGetAssignment => "get-assignment"
  | SmtLib_Parser.QueryGetAssertions => "get-assertions"
  | SmtLib_Parser.QueryGetInfo _ => "get-info"
  | SmtLib_Parser.QueryGetOption _ => "get-option"

fun z3_tac_query_diagnostic queries =
  case queries of
    [SmtLib_Parser.QueryCheckSat _] => NONE
  | [SmtLib_Parser.QueryCheckSat _, SmtLib_Parser.QueryGetProof] => NONE
  | [SmtLib_Parser.QueryCheckSat _,
     SmtLib_Parser.QueryGetUnsatAssumptions] => NONE
  | [SmtLib_Parser.QueryCheckSat _, SmtLib_Parser.QueryGetUnsatCore] => NONE
  | [SmtLib_Parser.QueryCheckSat _, SmtLib_Parser.QueryGetUnsatCore,
     SmtLib_Parser.QueryGetUnsatAssumptions] => NONE
  | [SmtLib_Parser.QueryCheckSat _,
     SmtLib_Parser.QueryGetUnsatAssumptions,
     SmtLib_Parser.QueryGetUnsatCore] => NONE
  | [] =>
      SOME "no check-sat query in raw SMT-LIB script for checked Z3_TAC"
  | SmtLib_Parser.QueryCheckSat _ :: query :: _ =>
      SOME ("raw SMT-LIB query " ^ z3_tac_query_name query ^
            " is outside checked Z3_TAC command-line entry point")
  | query :: _ =>
      SOME ("raw SMT-LIB query " ^ z3_tac_query_name query ^
            " is outside checked Z3_TAC command-line entry point")

fun z3_tac_query_assertions queries =
  case queries of
    SmtLib_Parser.QueryCheckSat
      {assumptions, assertions, local_definitions, ...} :: _ =>
        local_definitions @ assertions @ assumptions
  | _ => []

fun z3_tac_query_assumptions queries =
  case queries of
    SmtLib_Parser.QueryCheckSat {assumptions, ...} :: _ => assumptions
  | _ => []

fun z3_tac_query_transfer_hypotheses queries =
  case queries of
    SmtLib_Parser.QueryCheckSat {transfer_hypotheses, ...} :: _ =>
      transfer_hypotheses
  | _ => []

(* 'define-fun' bodies reach the solver through 'local_definitions' (see
   'z3_tac_query_assertions'), so the fragment gate has to see them too, or
   a quantifier or nonlinear product buried in a macro escapes the check.
   Only the definiens and the parameters are benchmark constructs: the
   universal closure and the definiendum application are artefacts of the
   equational encoding, and handing those to the gate would report every
   parameterised macro as a quantified formula and as an uninterpreted
   application. *)
fun z3_tac_definition_terms definition =
  let
    val (vars, body) = boolSyntax.strip_forall definition
    val definiens =
      Lib.snd (boolSyntax.dest_eq body)
        handle Feedback.HOL_ERR _ => body
  in
    definiens :: vars
  end

fun z3_tac_query_fragment_terms queries =
  case queries of
    SmtLib_Parser.QueryCheckSat
      {assumptions, assertions, local_definitions, ...} :: _ =>
        List.concat (List.map z3_tac_definition_terms local_definitions) @
        assertions @ assumptions
  | _ => []

fun z3_tac_conjunction [] = boolSyntax.T
  | z3_tac_conjunction (tm :: tms) =
      List.foldl (fn (next, acc) => boolSyntax.mk_conj (acc, next)) tm tms

fun z3_tac_hypothesis_goal_required queries =
  case queries of
    SmtLib_Parser.QueryCheckSat {assumptions = _ :: _, ...} :: _ => true
  | SmtLib_Parser.QueryGetUnsatAssumptions :: _ => true
  | SmtLib_Parser.QueryGetUnsatCore :: _ => true
  | _ :: rest => z3_tac_hypothesis_goal_required rest
  | [] => false

fun z3_tac_goal queries assertions transfer_hypotheses =
  if z3_tac_hypothesis_goal_required queries then
    (transfer_hypotheses @ assertions, boolSyntax.F)
  else
    (transfer_hypotheses, boolSyntax.mk_neg (z3_tac_conjunction assertions))

fun z3_tac_parenthesized_list items =
  "(" ^ String.concatWith " " items ^ ")"

fun z3_tac_term_member tm terms =
  List.exists (fn candidate => Term.aconv candidate tm) terms

fun z3_tac_unsat_assumption_terms thm assumptions =
  let val hyps = Thm.hyp thm
  in List.filter (fn assumption => z3_tac_term_member assumption hyps) assumptions end

fun z3_tac_unsat_core_names thm named_assertions =
  let val hyps = Thm.hyp thm
  in
    List.map Lib.fst
      (List.filter
        (fn (_, assertion) => z3_tac_term_member assertion hyps)
        named_assertions)
  end

fun z3_tac_unsat_response_fields thm queries assumptions named_assertions =
let
  val assumption_list =
    z3_tac_parenthesized_list
      (List.map Library.term_to_string
        (z3_tac_unsat_assumption_terms thm assumptions))
  val core_list =
    z3_tac_parenthesized_list
      (z3_tac_unsat_core_names thm named_assertions)
  fun add_fields [] fields = List.rev fields
    | add_fields (SmtLib_Parser.QueryGetUnsatAssumptions :: rest) fields =
        add_fields rest ("unsat_assumptions=" ^ assumption_list :: fields)
    | add_fields (SmtLib_Parser.QueryGetUnsatCore :: rest) fields =
        add_fields rest ("unsat_core=" ^ core_list :: fields)
    | add_fields (_ :: rest) fields = add_fields rest fields
in
  add_fields queries []
end

(* Echo does not affect the checked query. Put its responses in separate
   fields so arbitrary echoed text cannot be read as a solver verdict. *)
fun z3_tac_echo_fields commands =
  let
    fun collect [] fields = List.rev fields
      | collect (command :: rest) fields =
          case SmtLib_Parser.node_of command of
            SmtLib_Parser.CmdEcho message =>
              collect rest
                (("echo=\"" ^ String.toString (SmtLib_Parser.node_of message) ^
                  "\"") :: fields)
          | SmtLib_Parser.CmdExit => List.rev fields
          | _ => collect rest fields
  in
    collect commands []
  end

fun z3_tac_command_query_name command =
  case SmtLib_Parser.node_of command of
    SmtLib_Parser.CmdCheckSat => SOME "check-sat"
  | SmtLib_Parser.CmdCheckSatAssuming _ => SOME "check-sat-assuming"
  | SmtLib_Parser.CmdGetProof => SOME "get-proof"
  | SmtLib_Parser.CmdGetUnsatAssumptions => SOME "get-unsat-assumptions"
  | SmtLib_Parser.CmdGetUnsatCore => SOME "get-unsat-core"
  | SmtLib_Parser.CmdGetModel => SOME "get-model"
  | SmtLib_Parser.CmdGetValue _ => SOME "get-value"
  | SmtLib_Parser.CmdGetAssignment => SOME "get-assignment"
  | SmtLib_Parser.CmdGetAssertions => SOME "get-assertions"
  | SmtLib_Parser.CmdGetInfo _ => SOME "get-info"
  | SmtLib_Parser.CmdGetOption _ => SOME "get-option"
  | _ => NONE

fun z3_tac_script_query_diagnostic query_names =
  case query_names of
    ["check-sat"] => NONE
  | ["check-sat", "get-proof"] => NONE
  | ["check-sat-assuming"] => NONE
  | ["check-sat-assuming", "get-proof"] => NONE
  | ["check-sat", "get-unsat-assumptions"] => NONE
  | ["check-sat-assuming", "get-unsat-assumptions"] => NONE
  | ["check-sat", "get-unsat-core"] => NONE
  | ["check-sat-assuming", "get-unsat-core"] => NONE
  | ["check-sat", "get-unsat-core", "get-unsat-assumptions"] => NONE
  | ["check-sat-assuming", "get-unsat-core", "get-unsat-assumptions"] => NONE
  | ["check-sat", "get-unsat-assumptions", "get-unsat-core"] => NONE
  | ["check-sat-assuming", "get-unsat-assumptions", "get-unsat-core"] => NONE
  | [] =>
      SOME "no check-sat query in raw SMT-LIB script for checked Z3_TAC"
  | "check-sat" :: query :: _ =>
      SOME ("raw SMT-LIB query " ^ query ^
            " is outside checked Z3_TAC command-line entry point")
  | query :: _ =>
      SOME ("raw SMT-LIB query " ^ query ^
            " is outside checked Z3_TAC command-line entry point")

fun z3_tac_term_uses_fold_left alias term =
  let
    fun sexp_uses_fold_left sexp =
      case SmtLib_Parser.node_of sexp of
        SmtLib_Parser.SexpAtom _ => false
      | SmtLib_Parser.SexpList sexps =>
          (case sexps of
             head :: tail =>
               (case SmtLib_Parser.node_of head of
                  SmtLib_Parser.SexpAtom name =>
                    name = alias orelse
                    List.exists sexp_uses_fold_left tail
                | _ => List.exists sexp_uses_fold_left sexps)
           | [] => false)
    fun any terms = List.exists scan terms
    and scan term =
      case SmtLib_Parser.node_of term of
        SmtLib_Parser.TermIdentifier name => name = alias
      | SmtLib_Parser.TermString _ => false
      | SmtLib_Parser.TermIndexed (_, args) => any args
      | SmtLib_Parser.TermApply (head, args) => scan head orelse any args
      | SmtLib_Parser.TermApplyOperator (_, head, args) =>
          scan head orelse any args
      | SmtLib_Parser.TermAscribed (body, _) => scan body
      | SmtLib_Parser.TermLet (bindings, body) =>
          List.exists (fn (_, value) => scan value) bindings orelse scan body
      | SmtLib_Parser.TermMatch (scrutinee, cases) =>
          scan scrutinee orelse List.exists (fn case_ast =>
            case SmtLib_Parser.node_of case_ast of
              SmtLib_Parser.MatchCase (_, body) => scan body) cases
      | SmtLib_Parser.TermForall (_, body) => scan body
      | SmtLib_Parser.TermExists (_, body) => scan body
      | SmtLib_Parser.TermLambda (_, body) => scan body
      | SmtLib_Parser.TermAnnotated (body, attributes) =>
          scan body orelse List.exists sexp_uses_fold_left attributes
  in
    scan term
  end

fun z3_tac_command_uses_fold_left alias command =
  let
    val uses_alias = z3_tac_term_uses_fold_left alias
    fun any terms = List.exists uses_alias terms
  in
    case SmtLib_Parser.node_of command of
      SmtLib_Parser.CmdDefineConst (_, _, body) => uses_alias body
    | SmtLib_Parser.CmdDefineFun (_, _, _, body) => uses_alias body
    | SmtLib_Parser.CmdDefineFunRec (_, _, _, body) => uses_alias body
    | SmtLib_Parser.CmdDefineFunsRec (_, bodies) => any bodies
    | SmtLib_Parser.CmdAssert body => uses_alias body
    | SmtLib_Parser.CmdCheckSatAssuming terms => any terms
    | SmtLib_Parser.CmdGetValue terms => any terms
    | _ => false
  end

fun z3_tac_script_diagnostic script =
  let
    val old_fold_left =
      case Z3.configured_version () of
        SOME version => Library.version_compare (version, "4.12.4") = LESS
      | NONE => false
    fun unavailable_alias command =
      if old_fold_left then
        List.find (fn alias => z3_tac_command_uses_fold_left alias command)
          ["seq.fold_left", "seq.fold_lefti"]
      else NONE
    fun scan [] query_names =
          if z3_tac_oracle then NONE
          else z3_tac_script_query_diagnostic (List.rev query_names)
      | scan (command :: rest) query_names =
          (case SmtLib_Parser.node_of command of
             SmtLib_Parser.CmdExit => NONE
           | SmtLib_Parser.CmdReset => scan rest []
           | _ =>
             case unavailable_alias command of
               SOME alias => SOME (alias ^ " requires Z3 4.12.4 or later")
             | NONE =>
                 scan rest
                   (case z3_tac_command_query_name command of
                      SOME name => name :: query_names
                    | NONE => query_names))
  in
    scan script []
  end

datatype z3_tac_checked_result =
    Z3_TAC_UNSAT of Thm.thm
  | Z3_TAC_SAT
  | Z3_TAC_UNKNOWN of string option

exception Z3_Tac_Raw_Timeout

datatype z3_tac_raw_observation =
    Z3_Tac_Raw_Result of SolverSpec.result
  | Z3_Tac_Raw_Unavailable

(* Some standard 2.7 spellings predate Z3's native SMT-LIB parser.  The raw
   result is only a translation cross-check: the checked path still parses and
   typechecks the script, and an UNSAT result still requires a reconstructed
   theorem with no oracle tags. *)

(* GNU timeout exits with 124 when it stops its command. *)
val z3_tac_timeout_code = 124

(* Raw status checking needs only the result of check-sat.  In particular,
   never ask the unbounded raw invocation to materialise a proof: that is
   done only by the size-gated checked invocation. *)
fun z3_tac_write_status_script (text, commands) stream =
  let
    fun response command =
      case SmtLib_Parser.node_of command of
        SmtLib_Parser.CmdGetProof => true
      | SmtLib_Parser.CmdGetUnsatAssumptions => true
      | SmtLib_Parser.CmdGetUnsatCore => true
      | SmtLib_Parser.CmdEcho _ => true
      | _ => false
    fun span command =
      case SmtLib_Parser.loc_of command of
        SmtLib_Parser.SourceSpan
          {start = {offset = start, ...}, stop = {offset = stop, ...}} =>
          (start, stop)
    fun final_session commands =
      let
        fun loop [] session = List.rev session
          | loop (command :: rest) session =
              case SmtLib_Parser.node_of command of
                SmtLib_Parser.CmdReset => loop rest []
              | SmtLib_Parser.CmdExit => List.rev session
              | _ => loop rest (command :: session)
      in
        loop commands []
      end
    fun copy command =
      if response command then ()
      else
        let val (start, stop) = span command in
          TextIO.outputSubstr
            (stream, Substring.substring (text, start, stop - start));
          TextIO.output1 (stream, #"\n")
        end
  in
    List.app copy (final_session commands)
  end

fun z3_tac_raw_result source =
  let
    val executable =
      case Z3.configured_executable () of
        SOME executable => executable
      | NONE => raise Feedback.mk_HOL_ERR "Z3_TAC_Driver" "z3_tac_raw_result"
          Z3.error_msg
    val output = OS.FileSys.tmpName ()
    val input = OS.FileSys.tmpName ()
    val code_file = OS.FileSys.tmpName ()
    fun quote path =
      "'" ^ String.translate
        (fn #"'" => "'\\''" | character => str character) path ^ "'"
    (* A nonzero exit still carries a verdict when Z3 reported it before
       failing.  Return that verdict together with whether an [(error ...)]
       line preceded it; [Z3.is_sat_stream] cannot say, because it stops at
       the first error and does not recognise a bare [unknown]. *)
    fun scan_raw_result path =
      let
        val stream = TextIO.openIn path
        fun verdict "sat" = SOME (SolverSpec.SAT NONE)
          | verdict "unsat" = SOME (SolverSpec.UNSAT NONE)
          | verdict "unknown" = SOME (SolverSpec.UNKNOWN NONE)
          | verdict _ = NONE
        fun scan saw_error =
          case TextIO.inputLine stream of
            NONE => NONE
          | SOME line =>
              (case String.tokens Char.isSpace line of
                 [] => scan saw_error
               | word :: rest =>
                   case (if List.null rest then verdict word else NONE) of
                     SOME result => SOME (saw_error, result)
                   | NONE =>
                       scan (saw_error orelse
                         String.isPrefix "(error" word))
      in
        Portable.finally (fn () => TextIO.closeIn stream) scan false
      end
    fun exit_code () =
      let val stream = TextIO.openIn code_file in
        Portable.finally (fn () => TextIO.closeIn stream)
          (fn () =>
             case Int.fromString (TextIO.inputAll stream) of
               SOME code => code
             | NONE => raise Feedback.mk_HOL_ERR
                 "Z3_TAC_Driver" "z3_tac_raw_result"
                 "raw Z3 invocation recorded no exit code") ()
      end
    fun work () =
      let
        val _ =
          let val stream = TextIO.openOut input in
            Portable.finally (fn () => TextIO.closeOut stream)
              (z3_tac_write_status_script source) stream
          end
        val script = quote executable ^
          Z3.with_timeout_option " -smt2 -in < " ^ quote input ^
          " > " ^ quote output
        val command = "sh -c " ^ quote script
        (* SatProcess.system reports only success or failure: keep the
           command's exit code in a file. *)
        val _ = SatProcess.system
          (SolverSpec.with_wall_timeout command ^ "; echo $? > " ^
           quote code_file)
        val code = exit_code ()
      in
        if code = 0 then Z3_Tac_Raw_Result (Z3.is_sat_file output)
        else if code = z3_tac_timeout_code then raise Z3_Tac_Raw_Timeout
        else
          case scan_raw_result output of
            SOME (true, _) => Z3_Tac_Raw_Unavailable
          | SOME (false, result) => Z3_Tac_Raw_Result result
          | NONE => raise Feedback.mk_HOL_ERR
              "Z3_TAC_Driver" "z3_tac_raw_result"
              "raw Z3 invocation failed before producing a result"
      end
    fun cleanup () =
      (OS.FileSys.remove output handle OS.SysErr _ => ();
       OS.FileSys.remove input handle OS.SysErr _ => ();
       OS.FileSys.remove code_file handle OS.SysErr _ => ())
  in
    Portable.finally cleanup work ()
  end

(* Reduce let-bound lambdas and eta-equivalent function values before
   lowering to Z3 arrays. Validation restores the source HOL goal. *)
fun z3_tac_ho_preprocess goal =
  let
    val conv = Conv.TOP_DEPTH_CONV (Conv.FIRST_CONV
      [Conv.REWR_CONV boolTheory.LET_THM, Thm.BETA_CONV, Drule.ETA_CONV])
    val tactic = Tactical.THEN
      (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv)
  in
    SolverSpec.simplify tactic goal
  end

fun z3_tac_checked_result higher_order goal =
  let
    val (solver_goal, validate) =
      if higher_order then z3_tac_ho_preprocess goal else (goal, List.hd)
  in
    case Z3.Z3_SMT_Prover solver_goal of
      SolverSpec.UNSAT (SOME solver_thm) =>
        let
          val thm = validate [solver_thm]
          val () = Library.check_oracle_tags "HolSmtLib"
            "Z3_TAC conformance driver" thm
        in Z3_TAC_UNSAT thm end
    | SolverSpec.UNSAT NONE =>
        raise Feedback.mk_HOL_ERR "Z3_TAC_Driver" "z3_tac_checked_prove"
          "Z3_TAC prover returned UNSAT without a checked theorem"
    | SolverSpec.SAT NONE => Z3_TAC_SAT
    | SolverSpec.SAT (SOME _) => Z3_TAC_SAT
    | SolverSpec.UNKNOWN message => Z3_TAC_UNKNOWN message
  end

fun z3_tac_common_fields logic (state : SmtLib_Parser.command_state_snapshot)
    script =
  ["logic=" ^ logic,
   "assertions=" ^ Int.toString (List.length (#assertions state)),
   "local_definitions=" ^
     Int.toString (List.length (#local_definitions state)),
   "queries=" ^ Int.toString (List.length (#queries state)),
   "z3_version=" ^ Z3.version_string ()] @
  z3_tac_echo_fields script

(* Queries that report on the result of an earlier check-sat. *)
fun z3_tac_reports_check_sat query =
  case query of
    SmtLib_Parser.QueryCheckSat _ => false
  | SmtLib_Parser.QueryGetInfo _ => false
  | SmtLib_Parser.QueryGetOption _ => false
  | SmtLib_Parser.QueryGetAssertions => false
  | _ => true

(* --oracle: one Z3_ORACLE_TAC verdict per check-sat query, in order.  The
   oracle exposes no models, proofs or cores, so the queries that report on
   a check-sat only need one to precede them. *)
fun z3_tac_oracle_run logic higher_order
    (state : SmtLib_Parser.command_state_snapshot) script =
  let
    val queries = #queries state
    fun fail diagnostic =
      z3_tac_die "FAIL" ["logic=" ^ logic, "diagnostic=" ^ diagnostic]
    val _ =
      case List.find (fn SmtLib_Parser.QueryCheckSat _ => true
                       | query => z3_tac_reports_check_sat query) queries of
        SOME (SmtLib_Parser.QueryCheckSat _) => ()
      | SOME query =>
          fail ("raw SMT-LIB query " ^ z3_tac_query_name query ^
                " has no preceding check-sat")
      | NONE => fail "no check-sat query in raw SMT-LIB script"
    fun verdict (query as SmtLib_Parser.QueryCheckSat _) =
          let
            val goal = z3_tac_goal [query] (z3_tac_query_assertions [query])
              (z3_tac_query_transfer_hypotheses [query])
            val goal =
              if higher_order then Lib.fst (z3_tac_ho_preprocess goal)
              else goal
          in
            SOME (Z3.Z3_SMT_Oracle goal)
          end
      | verdict _ = NONE
    val verdicts = List.mapPartial verdict queries
    fun result (SolverSpec.SAT _) = "result=sat"
      | result (SolverSpec.UNSAT _) = "result=unsat"
      | result (SolverSpec.UNKNOWN _) = "result=unknown"
    val fields =
      z3_tac_common_fields logic state script @ List.map result verdicts
  in
    case List.find (fn SolverSpec.UNKNOWN _ => true | _ => false) verdicts of
      SOME (SolverSpec.UNKNOWN message) =>
        z3_tac_die "UNSUPPORTED"
          (fields @
           ["diagnostic=Z3 oracle returned unknown" ^
            (case message of NONE => "" | SOME text => ": " ^ text)])
    | _ => z3_tac_emit "PASS" fields
  end

fun z3_tac_ok_snapshot text expected_logic =
let
  val _ = HOLFlags.set_flag (Library.trace_flag, 0)
  val script = SmtLib_Parser.parse_script_string text
  val script_diagnostic = z3_tac_script_diagnostic script
  val _ =
    case script_diagnostic of
      SOME diagnostic =>
        z3_tac_die "UNSUPPORTED"
          ["logic=" ^ expected_logic,
           "diagnostic=" ^ diagnostic]
    | NONE => ()
  (* HO_* uses the cvc5 reader dialect. Z3 receives the translated goal. *)
  val higher_order = String.isPrefix "HO_" expected_logic
  val source_dialect = if higher_order then "cvc5" else "Z3"
  val (state: SmtLib_Parser.command_state_snapshot, scoped_parse_error) =
    SmtLib_Parser.typecheck_script_for_checked_driver source_dialect script
  val observed_logic = #logic state
  val queries = #queries state
  val assertions = z3_tac_query_assertions queries
  val assumptions = z3_tac_query_assumptions queries
  val fragment_diagnostic =
    SmtLib_Logics.fragment_violation_diagnostic observed_logic
      (#surface_flags state) (z3_tac_query_fragment_terms queries)
in
  if observed_logic <> expected_logic then
    z3_tac_die "FAIL"
      ["logic=" ^ expected_logic,
       "diagnostic=set-logic " ^ observed_logic ^
       " does not match requested logic " ^ expected_logic]
  else if Option.isSome fragment_diagnostic then
    z3_tac_die "FAIL"
      ["logic=" ^ observed_logic,
       "diagnostic=logic fragment violations are rejected before " ^
         "the solver runs: " ^ valOf fragment_diagnostic]
  else if Option.isSome scoped_parse_error then
    raise Feedback.HOL_ERR (valOf scoped_parse_error)
  else if z3_tac_oracle then
    z3_tac_oracle_run observed_logic higher_order state script
  else
    case z3_tac_query_diagnostic queries of
      SOME diagnostic =>
        z3_tac_die "UNSUPPORTED"
          ["logic=" ^ observed_logic,
           "diagnostic=" ^ diagnostic,
           "queries=" ^ Int.toString (List.length queries)]
    | NONE =>
      let
        val transfer_hypotheses =
          z3_tac_query_transfer_hypotheses queries
        val goal = z3_tac_goal queries assertions transfer_hypotheses
        val (raw_observation, result) =
          let
            val raw_observation =
              if higher_order then Z3_Tac_Raw_Unavailable
              else z3_tac_raw_result (text, script)
          in
            (raw_observation, z3_tac_checked_result higher_order goal)
          end
          handle Z3_Tac_Raw_Timeout =>
            z3_tac_die "TIMEOUT"
              ["logic=" ^ observed_logic,
               "diagnostic=raw Z3 invocation exceeded wall timeout"]
        val common_fields =
          z3_tac_common_fields observed_logic state script @
          (case raw_observation of
             Z3_Tac_Raw_Result _ => []
           | Z3_Tac_Raw_Unavailable => ["raw_result=unavailable"])
        (* A pass reports the same payload whether or not the raw Z3
           observation was available; only 'common_fields' records that. *)
        fun pass_unsat thm =
          z3_tac_emit "PASS"
            (common_fields @
             ["result=unsat",
              "theorem=" ^ Library.thm_to_string thm] @
             z3_tac_unsat_response_fields thm queries assumptions
               (#named_assertions state))
        fun pass_sat () =
          z3_tac_emit "PASS" (common_fields @ ["result=sat"])
      in
        case (raw_observation, result) of
          (Z3_Tac_Raw_Result (SolverSpec.UNSAT _), Z3_TAC_UNSAT thm) =>
            pass_unsat thm
        | (Z3_Tac_Raw_Result (SolverSpec.SAT _), Z3_TAC_SAT) => pass_sat ()
        | (Z3_Tac_Raw_Unavailable, Z3_TAC_UNSAT thm) => pass_unsat thm
        | (Z3_Tac_Raw_Unavailable, Z3_TAC_SAT) => pass_sat ()
        | (Z3_Tac_Raw_Result (SolverSpec.UNKNOWN _), Z3_TAC_UNSAT thm) =>
            pass_unsat thm
        | (Z3_Tac_Raw_Result (SolverSpec.UNKNOWN message), _) =>
            if (case result of
                  Z3_TAC_SAT => Option.isSome
                    (SmtSeqProve.ground_seq_regex_satisfiable goal)
                | _ => false)
            then pass_sat ()
            else z3_tac_die "UNSUPPORTED"
              (common_fields @
               ["expected=unknown",
                "diagnostic=raw Z3 result is UNKNOWN" ^
                (case message of NONE => "" | SOME text => ": " ^ text)])
        | (Z3_Tac_Raw_Unavailable, Z3_TAC_UNKNOWN NONE) =>
            z3_tac_die "UNSUPPORTED"
              (common_fields @
               ["result=unknown",
                "diagnostic=checked lowering produced UNKNOWN"])
        | (Z3_Tac_Raw_Unavailable, Z3_TAC_UNKNOWN (SOME message)) =>
            z3_tac_die "UNSUPPORTED"
              (common_fields @
               ["result=unknown",
                "diagnostic=checked lowering produced UNKNOWN: " ^ message])
        | (Z3_Tac_Raw_Result (SolverSpec.UNSAT _), Z3_TAC_SAT) =>
            z3_tac_die "FAIL"
              (common_fields @
               ["expected=unsat", "result=sat",
                "diagnostic=translated query lost native Z3 unsatisfiability"])
        | (Z3_Tac_Raw_Result (SolverSpec.SAT _), Z3_TAC_UNSAT _) =>
            z3_tac_die "FAIL"
              (common_fields @
               ["expected=sat", "result=unsat",
                "diagnostic=translated query changed the native Z3 result"])
        | (Z3_Tac_Raw_Result (SolverSpec.UNSAT _),
             Z3_TAC_UNKNOWN NONE) =>
            z3_tac_die "UNSUPPORTED"
              (common_fields @
               ["expected=unsat", "result=unknown",
                "diagnostic=UNSAT result has no HOL theorem to reconstruct"])
        | (Z3_Tac_Raw_Result (SolverSpec.UNSAT _),
             Z3_TAC_UNKNOWN (SOME message)) =>
            z3_tac_die "UNSUPPORTED"
              (common_fields @
               ["expected=unsat", "result=unknown",
                "diagnostic=UNSAT result has no HOL theorem to reconstruct: " ^
                  message])
        | (Z3_Tac_Raw_Result (SolverSpec.SAT _), Z3_TAC_UNKNOWN NONE) =>
            z3_tac_die "UNSUPPORTED"
              (common_fields @
               ["expected=sat", "result=unknown",
                "diagnostic=SAT result was not reproduced"])
        | (Z3_Tac_Raw_Result (SolverSpec.SAT _),
             Z3_TAC_UNKNOWN (SOME message)) =>
            z3_tac_die "UNSUPPORTED"
              (common_fields @
               ["expected=sat", "result=unknown",
                "diagnostic=SAT result was not reproduced: " ^ message])
      end
end
handle Z3_Tac_Exit status => raise Z3_Tac_Exit status
     | Feedback.HOL_ERR holerr =>
  z3_tac_die "FAIL"
    ["logic=" ^ expected_logic,
     "diagnostic=" ^ Feedback.message_of holerr]
     | IO.Io {name, function, cause} =>
  z3_tac_die "FAIL"
    ["logic=" ^ expected_logic,
     "diagnostic=I/O error in " ^ function ^ " for " ^ name ^
     ": " ^ General.exnMessage cause]
     | exn =>
  z3_tac_die "FAIL"
    ["logic=" ^ expected_logic,
     "diagnostic=" ^ General.exnMessage exn]

fun z3_tac_ok path expected_logic =
  z3_tac_ok_snapshot (SolverSpec.with_input_file path TextIO.inputAll)
    expected_logic

val () =
  (case z3_tac_args () of
     [path, logic] => z3_tac_ok path logic
   | [path, logic, "--oracle"] => z3_tac_ok path logic
   | _ => z3_tac_die "FAIL" ["diagnostic=" ^ z3_tac_usage ()])
  handle Z3_Tac_Exit status => OS.Process.exit status
