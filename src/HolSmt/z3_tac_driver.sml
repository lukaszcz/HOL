(* Command-line Z3 driver for SMT-LIB conformance tests: checked Z3_TAC by
   default; with --oracle, the verdicts of Z3_ORACLE_TAC's solver call on
   HolSmt's translation of each check-sat query. *)

fun z3_tac_usage () =
  "Usage: " ^ CommandLine.name () ^ " <input.smt2> <logic> [--oracle]\n"

fun z3_tac_args () = SmtLib_Driver.arguments ["--oracle"]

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

fun z3_tac_report ("PASS", fields) = z3_tac_emit "PASS" fields
  | z3_tac_report (outcome, fields) = z3_tac_die outcome fields

val _ = SmtLib_Driver.ensure_theory ()

val _ = SmtLib_Datatypes.empty_name_map

exception Z3_Tac_Raw_Timeout

(* Some standard 2.7 spellings predate Z3's native SMT-LIB parser.  The raw
   result is only a translation cross-check: the checked path still parses and
   typechecks the script, and an UNSAT result still requires a reconstructed
   theorem with no oracle tags. *)

(* GNU timeout exits with 124 when it stops its command. *)
val z3_tac_timeout_code = 124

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
              (SmtLib_Driver.write_status_script source) stream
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
        if code = 0 then SmtLib_Driver.RawResult (Z3.is_sat_file output)
        else if code = z3_tac_timeout_code then raise Z3_Tac_Raw_Timeout
        else
          case SmtLib_Driver.scan_raw_result output of
            SOME (true, _) => SmtLib_Driver.RawUnavailable
          | SOME (false, result) => SmtLib_Driver.RawResult result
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

fun z3_tac_common_fields logic (state : SmtLib_Parser.command_state_snapshot)
    script =
  ["logic=" ^ logic,
   "assertions=" ^ Int.toString (List.length (#assertions state)),
   "local_definitions=" ^
     Int.toString (List.length (#local_definitions state)),
   "queries=" ^ Int.toString (List.length (#queries state)),
   "z3_version=" ^ Z3.version_string ()] @
  SmtLib_Driver.echo_fields script

fun z3_tac_ok_snapshot text expected_logic =
let
  val _ = HOLFlags.set_flag (Library.trace_flag, 0)
  val script = SmtLib_Parser.parse_script_string text
  val fold_left =
    case Z3.configured_version () of
      SOME version => Library.version_compare (version, "4.12.4") <> LESS
    | NONE => true
  val _ =
    case SmtLib_Driver.script_diagnostic
           {oracle = z3_tac_oracle, fold_left = fold_left} script of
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
  val fragment_diagnostic =
    SmtLib_Logics.fragment_violation_diagnostic observed_logic
      (#surface_flags state) (SmtLib_Driver.query_fragment_terms queries)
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
    z3_tac_report (SmtLib_Driver.oracle_outcome Z3.Z3_SMT_Oracle
      {logic = observed_logic, higher_order = higher_order,
       queries = queries,
       common_fields = z3_tac_common_fields observed_logic state script})
  else
    case SmtLib_Driver.query_diagnostic queries of
      SOME diagnostic =>
        z3_tac_die "UNSUPPORTED"
          ["logic=" ^ observed_logic,
           "diagnostic=" ^ diagnostic,
           "queries=" ^ Int.toString (List.length queries)]
    | NONE =>
      let
        val raw_observation =
          (if higher_order then SmtLib_Driver.RawUnavailable
           else z3_tac_raw_result (text, script))
          handle Z3_Tac_Raw_Timeout =>
            z3_tac_die "TIMEOUT"
              ["logic=" ^ observed_logic,
               "diagnostic=raw Z3 invocation exceeded wall timeout"]
      in
        z3_tac_report (SmtLib_Driver.checked_outcome Z3.Z3_SMT_Prover
          {higher_order = higher_order,
           goal = SmtLib_Driver.query_goal queries, queries = queries,
           named_assertions = #named_assertions state,
           common_fields = z3_tac_common_fields observed_logic state script}
          raw_observation)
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
