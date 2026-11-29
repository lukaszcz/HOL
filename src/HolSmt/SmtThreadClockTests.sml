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

  fun run () =
    let
      (* unless the backstop stops it first *)
      val _ = test "a call that waits runs past its CPU budget" (fn () =>
        require "stopped a waiting call before the backstop"
          (case run_within 0.05 (idle 0.3) () of
               Returned b => b
             | Stopped s => in_contract 0.05 s))
      (* not before its budget, unless the backstop came first *)
      val _ = test "a call that computes stops at its CPU budget" (fn () =>
        require "stopped a computing call outside its budget"
          (case run_within 0.2 spin 0 of
               Returned _ => false
             | Stopped s => in_contract 0.2 s))
      (* work that never ends by itself, under a budget of several ticks,
         which the CPU time used before the work blocks can't reach *)
      val _ = test "a call that waits stops at the wall backstop" (fn () =>
        require "a blocked call was not stopped at the backstop"
          (case run_within 0.05 block () of
               Returned _ => false
             | Stopped {elapsed, ...} => past_backstop 0.05 elapsed))
      val _ = test "a spent budget raises before the work starts" (fn () =>
        let val started = ref false in
          require "a spent budget ran the work"
            (times_out (fn () =>
               within Time.zeroTime (fn () => (started := true; true)) ())
             andalso not (!started))
        end)
      (* a METIS rung past its CPU time fails with a HOL_ERR, which the
         replay ladders take as the rung failing *)
      val _ = test "a METIS rung past its limit raises HOL_ERR" (fn () =>
        require "with_metis_limit did not turn its timeout into HOL_ERR"
          ((ignore (SmtResource.with_metis_limit spin 0); false)
           handle Feedback.HOL_ERR _ => true))
    in () end
end
