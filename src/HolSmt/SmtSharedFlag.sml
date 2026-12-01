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
      (* the threads inside, once per entry, and the flag's value before
         the first of them entered *)
      val state = Synchronized.var ("SmtSharedFlag " ^ name) ([], NONE)
      (* A thread killed inside (Thread.kill runs no handlers) never
         leaves: the next thread to enter or leave drops it. *)
      val live = List.filter Thread.isActive
      fun remove_one _ [] = []
        | remove_one t (u :: us) =
            if Thread.equal (t, u) then us else u :: remove_one t us
      fun enter () =
        let val self = Thread.self ()
        in
          Synchronized.change state
            (fn (inside, saved) =>
                case (live inside, saved) of
                    ([], NONE) => ([self], SOME (!flag before flag := value))
                  | ([], SOME old) => (flag := value; ([self], SOME old))
                  | (others, saved) => (self :: others, saved))
        end
      fun leave () =
        let val self = Thread.self ()
        in
          Synchronized.change state
            (fn (inside, saved) =>
                case (live (remove_one self inside), saved) of
                    ([], SOME old) => (flag := old; ([], NONE))
                  | (rest, saved) => (rest, saved))
        end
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
