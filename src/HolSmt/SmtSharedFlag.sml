(* HOL's feedback, Metis and printing flags are global refs.  HolSmt sets
   some of them for the extent of a call.  With calls on several threads,
   a save and restore around each call (Lib.with_flag) loses a restore when
   two calls interleave: the first to finish restores the value the other
   set, and the other then restores that, so the flag stays changed after
   both end.  A shared setting counts the calls inside it instead. *)
structure SmtSharedFlag :> SmtSharedFlag =
struct

  type setting = {enter : unit -> unit, leave : unit -> unit}

  fun new name (flag, value) : setting =
    let
      (* the number of threads inside, and the flag's value before the
         first of them entered *)
      val state = Synchronized.var ("SmtSharedFlag " ^ name) (0, NONE)
      fun enter () =
        Synchronized.change state
          (fn (0, _) => (1, SOME (!flag before flag := value))
            | (n, saved) => (n + 1, saved))
      fun leave () =
        Synchronized.change state
          (fn (1, SOME old) => (flag := old; (0, NONE))
            | (n, saved) => (n - 1, saved))
    in
      {enter = enter, leave = leave}
    end

  fun with_setting ({enter, leave} : setting) f x =
    Thread_Attributes.uninterruptible (fn restore_attributes => fn () =>
      let
        val () = enter ()
        val result = Exn.capture (restore_attributes f) x
        val () = leave ()
      in
        Exn.release result
      end) ()

  val quiet_messages = new "emit_MESG" (Feedback.emit_MESG, false)
  val quiet_warnings = new "emit_WARNING" (Feedback.emit_WARNING, false)

end
