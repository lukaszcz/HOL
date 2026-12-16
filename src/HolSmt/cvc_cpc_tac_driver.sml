(* Command-line cvc5 driver for SMT-LIB replay matrices and conformance:
   checked CPC replay by default; with --oracle, the verdict of
   CVC_ORACLE_TAC's solver call on HolSmt's translation. *)

fun cvc_cpc_args () =
  case CommandLine.arguments () of
    args as [_, _] => args
  | args as [_, _, "--oracle"] => args
  | _ =>
      (case !BuildHeap_CLINE.buildheap_extra_data of
         SOME payload => String.fields (fn c => c = #"\n") payload
       | NONE => [])

val cvc_cpc_oracle =
  case cvc_cpc_args () of [_, _, "--oracle"] => true | _ => false

(* Outcomes are PASS, FAIL or UNSUPPORTED. *)
fun cvc_cpc_emit outcome fields =
  print (String.concatWith "\n"
    ((if cvc_cpc_oracle then "CVC_ORACLE_" else "CVC_CPC_TAC_") ^ outcome ::
     fields) ^ "\n")

fun cvc_cpc_die outcome fields =
  (cvc_cpc_emit outcome fields; OS.Process.exit OS.Process.failure)

val _ = SmtLib_Datatypes.empty_name_map

val _ =
  case Thm.getCT () of
    NONE => Feedback.quiet_messages Theory.new_theory "HolSmtDriver"
  | SOME _ => ()

fun cvc_cpc_conjunction [] = boolSyntax.T
  | cvc_cpc_conjunction (tm :: tms) =
      List.foldl (fn (next, acc) => boolSyntax.mk_conj (acc, next)) tm tms

fun cvc_cpc_goal queries =
  let
    val check_sat =
      case queries of
        SmtLib_Parser.QueryCheckSat query :: [] => query
      | SmtLib_Parser.QueryCheckSat query :: [SmtLib_Parser.QueryGetProof] =>
          query
      | _ => raise Feedback.mk_HOL_ERR "CVC_CPC_TAC_Driver" "cvc_cpc_goal"
        "only check-sat followed optionally by get-proof is supported"
  in
    case check_sat of
      {assumptions = [], assertions, local_definitions, transfer_hypotheses} =>
      (transfer_hypotheses, boolSyntax.mk_neg
        (cvc_cpc_conjunction (local_definitions @ assertions)))
    | {assertions, assumptions, local_definitions, transfer_hypotheses, ...} =>
      (transfer_hypotheses @ local_definitions @ assertions @ assumptions,
       boolSyntax.F)
  end
  (*** Removed obsolete direct query matching. ***)
  (***
    [SmtLib_Parser.QueryCheckSat
       {assumptions = [], assertions, local_definitions}] =>
      ([], boolSyntax.mk_neg
        (cvc_cpc_conjunction (local_definitions @ assertions)))
  | [SmtLib_Parser.QueryCheckSat {assertions, assumptions, local_definitions}] =>
      (local_definitions @ assertions @ assumptions, boolSyntax.F)
  | _ => raise Feedback.mk_HOL_ERR "CVC_CPC_TAC_Driver" "cvc_cpc_goal"
    "only a single check-sat command is supported by the CPC matrix driver"
  ***)

fun cvc_cpc_run path expected_logic =
  let
    val _ = HOLFlags.set_flag (Library.trace_flag, 0)
    val script = SmtLib_Parser.parse_script_file path
    val (state, scoped_parse_error) =
      SmtLib_Parser.typecheck_script_for_checked_driver "cvc5" script
    val observed_logic = #logic state
    val fragment_diagnostic =
      SmtLib_Logics.fragment_violation_diagnostic observed_logic
        (#surface_flags state)
        (SmtLib_Parser.query_fragment_terms (#queries state))
    val _ =
      if observed_logic <> expected_logic then
        raise Feedback.mk_HOL_ERR "CVC_CPC_TAC_Driver" "cvc_cpc_run"
          ("set-logic " ^ observed_logic ^ " does not match requested logic " ^
           expected_logic)
      else
        case fragment_diagnostic of
          SOME diagnostic =>
            raise Feedback.mk_HOL_ERR "CVC_CPC_TAC_Driver" "cvc_cpc_run"
              ("logic fragment violations are rejected before the " ^
               "solver runs: " ^ diagnostic)
        | NONE =>
            (case scoped_parse_error of
               SOME holerr => raise Feedback.HOL_ERR holerr
             | NONE => ())
    val goal = cvc_cpc_goal (#queries state)
    val fields = ["logic=" ^ observed_logic,
                  "cvc5_version=" ^ CVC.version_string ()]
    fun pass fields =
      (cvc_cpc_emit "PASS" fields; OS.Process.exit OS.Process.success)
    fun unknown message =
      cvc_cpc_die "UNSUPPORTED"
        (fields @ ["result=unknown", "diagnostic=" ^
           Option.getOpt (message, "cvc5 returned unknown")])
  in
    if cvc_cpc_oracle then
      case CVC.CVC_SMT_Oracle goal of
        SolverSpec.SAT _ => pass (fields @ ["result=sat"])
      | SolverSpec.UNSAT _ => pass (fields @ ["result=unsat"])
      | SolverSpec.UNKNOWN message => unknown message
    else
    case CVC.CVC_SMT_CPC_Prover goal of
      SolverSpec.UNSAT (SOME thm) =>
        let val () = Library.check_oracle_tags "HolSmtLib" "CPC conformance driver" thm
        in pass (fields @
             ["result=unsat", "theorem=" ^ Library.thm_to_string thm])
        end
    | SolverSpec.SAT _ =>
        cvc_cpc_die "FAIL"
          (fields @ ["result=sat", "diagnostic=expected unsat"])
    | SolverSpec.UNKNOWN message => unknown message
    | SolverSpec.UNSAT NONE =>
        cvc_cpc_die "FAIL"
          (fields @ ["diagnostic=UNSAT result omitted checked theorem"])
  end
  handle Feedback.HOL_ERR holerr =>
    cvc_cpc_die "FAIL"
      ["logic=" ^ expected_logic,
       "diagnostic=" ^ Feedback.message_of holerr]
    | exn => cvc_cpc_die "FAIL"
      ["logic=" ^ expected_logic, "diagnostic=" ^ General.exnMessage exn]

val () =
  case cvc_cpc_args () of
    [path, logic] => cvc_cpc_run path logic
  | [path, logic, "--oracle"] => cvc_cpc_run path logic
  | _ => cvc_cpc_die "FAIL"
      ["diagnostic=Usage: <input.smt2> <logic> [--oracle]"]
