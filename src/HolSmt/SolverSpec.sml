(* Copyright (c) 2009-2012 Tjark Weber. All rights reserved. *)

(* Definition of SMT solvers *)

structure SolverSpec = struct

  (* Solver translation runs a sizeable amount of ordinary HOL machinery.
     Its messages and warnings are implementation details of the SMT
     backend, not diagnostics for a tactic user.  Keep this helper local to
     the solver boundary so the public HOL feedback settings are restored on
     both success and failure. *)
  fun quiet f x =
    HOLFlags.with_flags [(metisTools.metis_trace, 0)]
      (fn () =>
        SmtSharedFlag.with_setting SmtSharedFlag.quiet_messages
          (SmtSharedFlag.with_setting SmtSharedFlag.quiet_warnings f) x) ()

  datatype result = SAT of string option  (* model, should perhaps be a thm *)
                  | UNSAT of Thm.thm option  (* assumptions |- conclusion *)
                  | UNKNOWN of string option  (* reason for failure *)

  val timeout_milliseconds = ref 30000

  fun configured_timeout_milliseconds () =
    let
      val ms = !timeout_milliseconds
    in
      if ms <= 0 then
        raise Feedback.mk_HOL_ERR "SolverSpec"
          "configured_timeout_milliseconds"
          "solver timeout must be a positive number of milliseconds"
      else
        ms
    end

  fun wall_timeout_seconds () =
    (configured_timeout_milliseconds () + 999) div 1000 + 1

  (* SatProcess owns the process group. Keep timeout inside that group so
     cancellation/normal cleanup also collects solver descendants.
     The wall timeout is only a backstop: each solver is additionally asked to
     limit itself via its own command-line option.  `timeout` is GNU coreutils
     and is absent on macOS/BSD, where a coreutils install provides `gtimeout`
     instead.  Probe once, and run the solver unwrapped when neither is
     available rather than failing every query with "command not found". *)
  val wall_timeout_command : string option option ref = ref NONE

  (* Ordinary capture observers remain best-effort, but terminal exceptions
     must also survive cold command discovery before any solver is run. *)
  val terminal_capture_exception = dimacsTools.is_terminal

  fun get_nonempty_env name =
    case OS.Process.getEnv name of
      SOME file => if file = "" then NONE else SOME file
    | NONE => NONE

  (* true if 'name' can be found on the current PATH *)
  fun command_available name =
    OS.Process.isSuccess
      (SatProcess.system ("command -v " ^ name ^ " >/dev/null 2>&1"))
    handle exn =>
      if terminal_capture_exception exn then raise exn else false

  fun executable_on_path name path =
    let
      fun executable directory =
        let val file =
          if directory = "" then name else OS.Path.concat (directory,name)
        in
          OS.FileSys.access (file,[OS.FileSys.A_EXEC]) andalso
          Posix.FileSys.ST.isReg (Posix.FileSys.stat file)
        end
        handle OS.SysErr _ => false
    in List.exists executable (String.fields (fn c => c = #":") path) end

  (* The solver names are fixed shell words. A positive Unix filesystem
     probe avoids starting a shell; let the shell resolve every miss. *)
  fun solver_command_available name =
    (Systeml.isUnix andalso
      (case OS.Process.getEnv "PATH" of
           SOME path => executable_on_path name path
         | NONE => false)) orelse command_available name

  fun find_wall_timeout_command () =
    case !wall_timeout_command of
      SOME cached => cached
    | NONE =>
      let
        val found = List.find command_available ["timeout", "gtimeout"]
        val () =
          if Option.isSome found orelse Library.trace () < 1 then
            ()
          else
            Feedback.HOL_WARNING "SolverSpec" "find_wall_timeout_command"
              ("neither 'timeout' nor 'gtimeout' found on PATH; SMT solvers " ^
               "will run without a wall-clock timeout")
      in
        wall_timeout_command := SOME found; found
      end

  (* Run all independent cleanup actions, retaining the first failure. *)
  fun cleanup_all actions =
    let
      fun loop [] outcome = Exn.release outcome
        | loop (action::rest) outcome =
            let val next = Exn.capture action ()
            in loop rest (case outcome of Exn.Exn _ => outcome
                           | Exn.Res () => next) end
    in loop actions (Exn.Res ()) end

  (* Cleanup may fail, but never replaces the protected action's exception. *)
  fun complete_owned complete work input =
    dimacsTools.with_cleanup complete work input

  fun with_input_file path action =
    let val stream = TextIO.openIn path
    in complete_owned (fn () => TextIO.closeIn stream) action stream end

  fun with_output_file path action =
    let val stream = TextIO.openOut path
    in complete_owned (fn () => TextIO.closeOut stream) action stream end

  val copy_buffer_size = 65536

  fun copy_stream input output =
    let
      fun copy () =
        case TextIO.inputN (input, copy_buffer_size) of
          "" => ()
        | chunk => (TextIO.output (output, chunk); copy ())
    in copy () end

  fun copy_file_bounded_memory source target =
    with_input_file source (fn input =>
      with_output_file target (copy_stream input))

  fun remove_temp path = OS.FileSys.remove path handle SysErr _ => ()

  fun with_wall_timeout cmd =
    case find_wall_timeout_command () of
      SOME command =>
        command ^ " --foreground --kill-after=1 " ^
          Int.toString (wall_timeout_seconds ()) ^ " " ^ cmd
    | NONE => cmd

  fun ordinary_validation _ (As, g) thm =
    let
      val allowed_hyps = HOLset.fromList Term.compare As
      val extra_hyps = HOLset.difference (Thm.hypset thm, allowed_hyps)
    in
      if not (HOLset.isEmpty extra_hyps) then
        raise Feedback.mk_HOL_ERR "SolverSpec" "make_solver"
          "solver proof theorem contains additional hyp(s)"
      else ();
      if not (Term.aconv (Thm.concl thm) g) then
        raise Feedback.mk_HOL_ERR "SolverSpec" "make_solver"
          "solver proof theorem conclusion does not match goal"
      else ()
    end

  (* calls 'pre' (which is supposed to translate a HOL goal into a list of
     strings that the SMT solver will understand); writes these strings into a
     file; appends the names of input and output files to 'cmd_stem' before
     executing it as a system command; calls 'post' (which is supposed to parse
     the output file generated by the SMT solver); deletes input and output
     file (unless 'trace()' = 4); emits messages according to 'trace()' *)
  (* `capture` is an optional observation hook.  It receives a stable query
     key, then `input` before solver invocation and `output` afterwards, while
     both temporary files still exist.  It must not alter solver semantics. *)
  (* Validation receives this invocation's exact preprocessing artifact and
     original goal. Graph callers must supply their retained source check;
     the invocation itself performs no mixed raw/canonical comparisons. *)
  type input_writer = (string -> unit) -> unit

  (* Emit fragments directly to the invocation's file. Close the stream on
     every outcome, preserving the writer's original exception. The writer
     runs after command selection and before the existing input observer. *)
  fun write_input path (write : input_writer) =
    let
      val stream = TextIO.openOut path
      val active = ref true
      fun output fragment =
        if !active then TextIO.output (stream,fragment) else
          raise Feedback.mk_HOL_ERR "SolverSpec" "write_input"
            "solver input writer expired"
      val outcome = Exn.capture write output
      val _ = active := false
      val cleanup = Exn.capture TextIO.closeOut stream
    in case outcome of Exn.Exn primary => raise primary
      | Exn.Res () => Exn.release cleanup
    end

  fun make_solver_with_capture_command_and_validation_writer_internal
      strict_capture
      (validate : 'a -> Abbrev.goal -> Thm.thm -> unit)
      (capture : (string -> string -> string -> string -> unit) option)
      (pre : Abbrev.goal -> 'a * input_writer)
      (command_stem : 'a -> string)
      (post : 'a -> string -> result) : Abbrev.goal -> result =
  fn goal => SmtResource.with_e0_invocation (fn goal =>
  let
    (* call 'pre goal' to generate SMT solver input *)
    val (x, inputs) = quiet pre goal
    val cmd_stem = command_stem x
    val infile = FileSys.tmpName ()
    val outfile = FileSys.tmpName () handle primary =>
      (ignore (Exn.capture remove_temp infile);raise primary)
    fun observe stage source =
      (Option.app
        (fn record => record cmd_stem infile stage source) capture
       handle exn =>
         if strict_capture andalso terminal_capture_exception exn then
           raise exn
         else SmtResource.emit_e0
           ("capture=refused reason=" ^
            SmtResource.bounded_text 240 (General.exnMessage exn)))
    fun work() = let
      val _ = write_input infile inputs
      val _ = observe "input" infile
      val cmd = with_wall_timeout (cmd_stem ^ infile ^ " > " ^ outfile)
      (* the actual system call to the SMT solver *)
      val _ = if Library.trace() > 1 then
                Feedback.HOL_MESG ("HolSmtLib: calling external command '" ^
                                   cmd ^ "'")
              else ()
      val _ = SmtResource.profile_phase "solver/certificate-generation"
        SatProcess.system cmd
      val _ = observe "output" outfile
      (* call 'post' to determine the result *)
      val result = post x outfile
      val _ =
          if Library.trace() > 1 then
            Feedback.HOL_MESG(
              "HolSmtLib: solver reports negated term to be '" ^
              (case result of
                   SAT NONE => "satisfiable' (no model given)"
                 | SAT (SOME _) => "satisfiable' (model given)"
                 | UNSAT NONE => "unsatisfiable' (no proof given)"
                 | UNSAT (SOME thm) =>
                   if Library.trace() > 2 then
                     "unsatisfiable' (theorem: " ^Hol_pp.thm_to_string thm ^ ")"
                   else
                     "unsatisfiable' (proof checked)"
                 | UNKNOWN NONE => "unknown' (no reason given)"
                 | UNKNOWN (SOME _) => "unknown' (reason given)"))
          else ()
      (* if the SMT solver returned a theorem 'thm', then this should be of the
         form "A' |- g" with A' \subseteq A, where (A, g) is the input goal *)
      val _ =
        case result of
          UNSAT (SOME thm) =>
            validate x goal thm
        | _ => ()
    in
      result
    end
    fun finish () =
        (* delete all temporary files *)
        if Library.trace () < 4 then
          cleanup_all (List.map (fn path => fn () => remove_temp path)
                               [infile, outfile])
        else ()
  in
    complete_owned finish work ()
  end) goal

  (* Retain the list API and its exact fragment order. Both forms use the
     same external invocation, capture, timeout and validation boundary. *)
  fun make_solver_with_capture_command_and_validation_internal
      strict_capture validate capture pre command_stem post =
    let
      fun writer_pre goal =
        let val (artifact,fragments) = pre goal
        in (artifact,fn output => List.app output fragments) end
    in make_solver_with_capture_command_and_validation_writer_internal
      strict_capture validate capture writer_pre command_stem post end

  fun make_solver_with_capture_command_and_validation
      validate capture pre command_stem post =
    make_solver_with_capture_command_and_validation_internal false
      validate capture pre command_stem post

  fun make_solver_with_capture_and_command capture pre command_stem post =
    make_solver_with_capture_command_and_validation ordinary_validation
      capture pre command_stem post

  (* Preserve the original capture hook: it observes only the stable key,
     stage, and temporary path.  The command-aware API above is opt-in. *)
  fun make_solver_with_capture capture pre cmd_stem post =
    make_solver_with_capture_and_command
      (Option.map (fn record => fn _ => record) capture)
      pre (Lib.K cmd_stem) post

  fun make_solver pre cmd_stem post =
    make_solver_with_capture NONE pre cmd_stem post

  (* simplifies the goal to eliminate (some) terms that are not supported by
     the respective SMT solver; simp_tac must produce at most one subgoal *)
  fun simplify simp_tac goal =
  let
    val context = SmtSharedFlag.with_setting SmtSharedFlag.quiet_warnings
      Context.snapshot ()
    val (new_goal, validation) = case simp_tac goal context of
        ([], validation) =>
        (* apply the SMT solver anyway, but to the trivial goal ``T`` *)
        (([], boolSyntax.T), fn _ => validation [])
      | ([new_goal], validation) =>
        (new_goal, validation)
      | _ =>
        raise Feedback.mk_HOL_ERR "SolverSpec" "simplify"
          "simplification produced more than one subgoal"
  in
    if Library.trace() > 2 then
      let
        fun goal_to_string (asl, g) =
          "[" ^ String.concatWith ", " (List.map Hol_pp.term_to_string asl) ^
            "] |- " ^ Hol_pp.term_to_string g
      in
        Feedback.HOL_MESG
          ("HolSmtLib: simplified goal is " ^ goal_to_string new_goal)
      end
    else ();
    (new_goal, validation)
  end


  (* New owned-artifact path. Existing invocation, command, capture, timeout,
     status and temporary-file behavior is delegated to the original API.
     Retire a retained artifact on every outcome, including SAT/UNKNOWN and
     errors between preprocessing and post. Cleanup cannot replace primary. *)
  fun make_solver_with_capture_command_and_completion
      validate complete capture pre command_stem post goal =
    let
      val pending = ref NONE
      fun retain goal =
        let val result as (artifact,_) = pre goal
            val _ = pending := SOME artifact
        in result end
    in complete_owned (fn () => Option.app complete (!pending))
      (make_solver_with_capture_command_and_validation validate capture
        retain command_stem post) goal end

  (* Opt-in strict observer: an input-capture cancellation stops before
     Systeml.system_ps; output-capture cancellation stops before post. *)
  fun make_solver_with_capture_command_and_completion_strict
      validate complete capture pre command_stem post goal =
    let
      val pending = ref NONE
      fun retain goal =
        let val result as (artifact,_) = pre goal
            val _ = pending := SOME artifact
        in result end
    in complete_owned (fn () => Option.app complete (!pending))
      (make_solver_with_capture_command_and_validation_internal true
        validate capture retain command_stem post) goal end

  (* The graph serializer supplies a sharing-preserving document writer.
     Keep its artifact owned through writing, capture, solver execution,
     replay and validation, including failures before the solver starts. *)
  fun make_solver_with_capture_command_and_completion_writer_internal
      strict_capture validate complete capture pre command_stem post goal =
    let
      val pending = ref NONE
      fun retain goal =
        let val result as (artifact,_) = pre goal
            val _ = pending := SOME artifact
        in result end
    in complete_owned (fn () => Option.app complete (!pending))
      (make_solver_with_capture_command_and_validation_writer_internal
        strict_capture validate capture retain command_stem post) goal end

  fun make_solver_with_capture_command_and_completion_writer_strict
      validate complete capture pre command_stem post =
    make_solver_with_capture_command_and_completion_writer_internal true
      validate complete capture pre command_stem post

end
