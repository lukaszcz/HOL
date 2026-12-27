(* HOL's feedback, Metis and printing flags are global refs.  HolSmt sets
   some of them for the extent of a call.  With calls on several threads,
   a save and restore around each call (Lib.with_flag) loses a restore when
   two calls interleave: the first to finish restores the value the other
   set, and the other then restores that, so the flag stays changed after
   both end.  A shared setting counts the calls inside it instead. *)
structure SmtSharedFlag :> SmtSharedFlag =
struct

  type setting = {enter : unit -> unit, leave : unit -> unit}

  fun new_with_saved_value name (flag, value) =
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
      fun saved_value () = #2 (Synchronized.value state)
    in ({enter = enter, leave = leave}, saved_value) end

  fun new name setting = #1 (new_with_saved_value name setting)

  fun with_setting ({enter, leave} : setting) f x =
    Thread_Attributes.uninterruptible (fn restore_attributes => fn () =>
      let
        val () = enter ()
        val result = Exn.capture (restore_attributes f) x
        val () = leave ()
      in
        Exn.release result
      end) ()

  (* A lock around state HOL keeps for the whole process (a fixed file
     name, say).  The holder, if any; a holder killed inside
     (Thread.kill runs no handlers) never lets go or signals, so waiters
     look again every 50 ms and take it from a holder no longer
     active. *)
  type lock = Thread.thread option Synchronized.var

  fun new_lock name : lock = Synchronized.var ("SmtSharedFlag " ^ name) NONE

  val lock_poll = Time.fromMilliseconds 50

  fun with_lock (lock : lock) f x =
    let
      val self = Thread.self ()
      fun mine (SOME holder) = Thread.equal (holder, self)
        | mine NONE = false
      fun take (SOME holder) =
            if Thread.isActive holder then NONE else SOME ((), SOME self)
        | take NONE = SOME ((), SOME self)
      fun acquire () =
        case Synchronized.timed_access lock
               (fn _ => SOME (Time.+ (Time.now (), lock_poll))) take of
            SOME () => ()
          | NONE => acquire ()
      fun release () =
        Synchronized.change lock
          (fn holder => if mine holder then NONE else holder)
    in
      if mine (Synchronized.value lock) then f x
      else
        Thread_Attributes.uninterruptible (fn restore_attributes => fn () =>
          let
            val () = Thread_Attributes.with_attributes
              Thread_Attributes.test_interrupts (fn _ => acquire ())
            val result = Exn.capture (restore_attributes f) x
            val () = release ()
          in
            Exn.release result
          end) ()
    end

  val (quiet_messages, saved_message_flag) =
    new_with_saved_value "emit_MESG" (Feedback.emit_MESG, false)

  (* Replay traces use HOL's message formatter and stream while the solver
     suppresses other messages. Honour the caller's original setting. *)
  fun replay_message message =
    case saved_message_flag () of
      NONE => Feedback.HOL_MESG message
    | SOME true => !Feedback.MESG_outstream (!Feedback.MESG_to_string message)
    | SOME false => ()

  val quiet_warnings = new "emit_WARNING" (Feedback.emit_WARNING, false)

end
