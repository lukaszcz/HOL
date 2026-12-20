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

end
