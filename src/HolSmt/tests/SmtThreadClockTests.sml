(* Copyright (c) 2026 The HOL4 contributors.
   No top-level jobs: register run with the HolSmt selftest postludes. *)
(* SmtThreadClock.apply_within_budget stops a call once the calling thread
   has used the budget, to a tick, or backstop_factor times the budget of
   wall time has passed.  The checks assert that contract, which holds
   whatever the load: a thread kept from its CPU only moves a call from one
   side of it to the other. *)
structure SmtThreadClockTests =
struct
  structure Clock = SmtThreadClock

  fun require text yes = if yes then () else raise Fail text
  fun test label action =
    (testutils.tprint label; action (); testutils.OK ())

  val within = Clock.apply_within_budget
  fun seconds s = Time.fromReal s
  fun idle s () = (OS.Process.sleep (seconds s); true)
  fun spin n = spin (n + 1) : bool
  (* computes until the calling thread has used [s] seconds of CPU time,
     with interrupts deferred, so that every limit that fires meanwhile
     finds its interrupt pending at the end *)
  fun burn s () =
    let
      val clock = Clock.start ()
      fun loop () = Clock.seconds clock >= s orelse loop ()
    in
      Thread_Attributes.with_attributes Thread_Attributes.no_interrupts
        (fn _ => loop ())
    end
  fun times_out f =
    (ignore (f ()); false) handle Timeout.TIMEOUT _ => true
  (* waits on a condition nothing signals: only an interrupt ends it *)
  fun block () : bool =
    let
      val lock = Mutex.mutex ()
      val never = ConditionVar.conditionVar ()
      fun wait () = (ConditionVar.wait (never, lock); wait ())
    in
      Mutex.lock lock; wait ()
    end
  datatype 'a outcome =
      Returned of 'a
    | Stopped of {used : real, elapsed : real}
  (* [within] for [budget] seconds, with the CPU time the calling thread
     used and the wall time TIMEOUT reports *)
  fun run_within budget work x =
    let val clock = Clock.start () in
      Returned (within (seconds budget) work x)
      handle Timeout.TIMEOUT t =>
        Stopped {used = Clock.seconds clock, elapsed = Time.toReal t}
    end
  fun past_backstop budget elapsed =
    elapsed >= Clock.backstop_factor * budget
  fun in_contract budget {used, elapsed} =
    used >= budget - Clock.tick orelse past_backstop budget elapsed
  (* A call the budget stopped has used not much more than its budget: the
     watcher reads the clock at least every slice of the budget left.  The
     bound is well under the backstop, so that a call only the backstop
     stopped, having computed all along, fails it. *)
  val overrun = 5.0
  fun near_budget budget (stop as {used, ...}) =
    in_contract budget stop andalso used <= overrun * budget

  fun check_stat_readings () =
    let
      val prefix = "42 (worker )\n(pool) x) S\t1 2 3 4 5 6 7 8 9 10 "
      val path = OS.FileSys.tmpName ()
      fun put text = SolverSpec.with_output_file path
        (fn stream => TextIO.output (stream,text))
    in
      SolverSpec.complete_owned (fn () => OS.FileSys.remove path)
        (fn () =>
          let
            val _ = put (prefix ^ "+100suffix 200 ignored\n")
            val clock = Clock.start_reading (SOME path)
            val _ = put (prefix ^ "98\t201 ignored\n")
            (* A negative change in the fixture distinguishes the stat
               reading from the nonnegative fallback clock. *)
            val _ = require "unexpected stat reading"
              (Real.== (Clock.seconds clock, ~0.01))
            val _ = put (prefix ^ "98")
            val _ = require "truncated stat did not use the process clock"
              (Clock.seconds clock >= 0.0)
            val _ = put (prefix ^ "98 invalid")
            val fallback = Clock.start_reading (SOME path)
            val _ = require "invalid stat did not use the process clock"
              (Clock.seconds clock >= 0.0)
            val _ = put (prefix ^ "99 199")
            val _ = require "stat clock did not recover its original baseline"
              (Real.== (Clock.seconds clock, ~0.02))
          in
            require "invalid initial stat selected the stat clock"
              (Clock.seconds fallback >= 0.0)
          end) ()
    end

  fun run () =
    let
      val _ = test "stat readings preserve field parsing and fallback"
        check_stat_readings
      (* unless the backstop stops it first *)
      val _ = test "a call that waits runs past its CPU budget" (fn () =>
        require "stopped a waiting call before the backstop"
          (case run_within 0.05 (idle 0.3) () of
               Returned b => b
             | Stopped s => in_contract 0.05 s))
      (* where /proc has the thread's own CPU time, another thread's
         computation spends none of the caller's budget; the process's clock
         would stop the waiting call near its budget *)
      val _ =
        if not (OS.FileSys.access ("/proc/thread-self/stat",
                                   [OS.FileSys.A_READ])
                handle OS.SysErr _ => false)
        then ()
        else test "another thread's CPU time spends no budget" (fn () =>
          let
            val stop = ref false
            fun busy n = if !stop then n else busy (n + 1)
            val _ = Thread.fork (fn () => ignore (busy 0), [])
            val outcome = Exn.capture (run_within 0.05 (idle 0.3)) ()
            val _ = stop := true
          in
            require "another thread's CPU time stopped a waiting call"
              (case Exn.release outcome of
                   Returned b => b
                 | Stopped {elapsed, ...} => past_backstop 0.05 elapsed)
          end)
      val _ = test "a call that computes stops at its CPU budget" (fn () =>
        require "stopped a computing call away from its budget"
          (case run_within 0.2 spin 0 of
               Returned _ => false
             | Stopped s => near_budget 0.2 s))
      (* work that never ends by itself, under a budget of several ticks,
         which the CPU time used before the work blocks can't reach; where
         the clock is the process's (no /proc), other threads' CPU time may
         stop it before the backstop *)
      val _ = test "a call that waits stops at the wall backstop" (fn () =>
        require "a blocked call was stopped outside its contract"
          (case run_within 0.05 block () of
               Returned _ => false
             | Stopped s => in_contract 0.05 s))
      val _ = test "a spent budget raises before the work starts" (fn () =>
        let val started = ref false in
          require "a spent budget ran the work"
            (times_out (fn () =>
               within Time.zeroTime (fn () => (started := true; true)) ())
             andalso not (!started))
        end)
      val _ = test "a checkpoint detects a swallowed interrupt" (fn () =>
        let
          val caught = ref false and continued = ref false
          fun work check () =
            ((ignore (spin 0) handle Interrupt => caught := true);
             check ();
             continued := true)
          val expired = times_out (fn () =>
            Clock.apply_within_budget_checking (seconds 0.1) work ())
        in
          require "work continued after its expired checkpoint"
            (expired andalso !caught andalso not (!continued));
          require "the next guard did not return"
            (Clock.apply_within_budget_checking (seconds 5.0)
              (fn check => fn () => (check (); true)) ())
        end)
      (* both watchers fire while the work defers interrupts, and the
         inner call takes the one pending interrupt *)
      val _ = test "a nested call that fired stops the outer call" (fn () =>
        require "the outer call returned past its budget"
          (times_out (fn () =>
             within (seconds 0.05) (fn () =>
               within (seconds 0.05) (burn 0.5) ()
               handle Timeout.TIMEOUT _ => true) ())))
      (* a METIS rung past its CPU time fails with a HOL_ERR, which the
         replay ladders take as the rung failing *)
      val _ = test "a METIS rung stops at its limit with HOL_ERR" (fn () =>
        let
          val clock = Clock.start ()
          val limit = Time.toReal SmtResource.max_metis_time
        in
          require "with_metis_limit did not stop at its limit with HOL_ERR"
            ((ignore (SmtResource.with_metis_limit spin 0); false)
             handle Feedback.HOL_ERR _ =>
               Clock.seconds clock <= overrun * limit)
        end)
      (* METIS itself, on a goal of combinatory logic it can't prove and
         whose search for a proof grows without end *)
      val _ = test "a METIS search stops at its limit with HOL_ERR" (fn () =>
        let
          val goal = Parse.Term [QUOTE
            ("(!x y. ap (ap k x) y = x) /\\ \
             \(!x y z. ap (ap (ap s x) y) z = ap (ap x z) (ap y z)) ==> \
             \(k:'a = s)")]
          val quiet = HOLFlags.with_flags [(metisTools.metis_trace, 0)]
          val clock = Clock.start ()
          val limit = Time.toReal SmtResource.max_metis_time
        in
          require "a METIS search was not stopped at its CPU limit"
            ((ignore (SmtResource.with_metis_limit
                        (quiet (metisLib.METIS_PROVE [])) goal); false)
             handle e as Feedback.HOL_ERR _ =>
               String.isSubstring "METIS exceeded" (Feedback.exn_to_string e)
               andalso Clock.seconds clock <= overrun * limit)
        end)
    in () end
end
