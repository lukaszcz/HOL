structure autoTestTimeout :> autoTestTimeout =
struct

exception TIMEOUT of Time.time

(* Moscow ML has no safe preemption mechanism. Enforce the elapsed-time
   budget of terminating tests, including calls that refuse with an error. *)
fun apply budget f x =
  let
    val timer = Timer.startRealTimer ()
    fun check () =
      let val elapsed = Timer.checkRealTimer timer
      in if Time.>= (elapsed, budget) then raise TIMEOUT elapsed else () end
    val result = f x
      handle Portable.Interrupt => raise Portable.Interrupt
           | e => (check (); raise e)
  in
    check ();
    result
  end

(* A child process sends the SIGINT that Moscow ML raises as Interrupt.
   A call that returns first waits for the signal, so that it cannot
   arrive in a later test. *)
fun preempt budget f x =
  let
    val timer = Timer.startRealTimer ()
    val _ = Portable.catch_SIGINT ()
    val _ = Process.system
      ("(sleep " ^ Time.toString budget ^ "; kill -INT $PPID) &")
    fun await () = (while true do ()) handle Portable.Interrupt => ()
    val result = f x
      handle Portable.Interrupt => raise TIMEOUT (Timer.checkRealTimer timer)
           | e => (await (); raise e)
  in
    await ();
    result
  end

end
