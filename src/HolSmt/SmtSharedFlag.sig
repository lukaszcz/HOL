signature SmtSharedFlag =
sig

  (* A value HolSmt gives one of HOL's global flags for the extent of a
     call, shared by all threads. *)
  type setting

  (* [new name (flag, value)]: the setting of [flag] to [value].  Make one
     setting per flag: two settings of one flag would each restore it. *)
  val new : string -> 'a ref * 'a -> setting

  (* [with_setting s f x] is [f x] with the setting [s] in force.  The
     first of the threads inside [with_setting s] at once saves the flag
     and sets it, the last to leave restores the saved value, even when
     [f x] raises or is interrupted.  A thread killed inside counts as
     gone from the next time another thread enters or leaves. *)
  val with_setting : setting -> ('a -> 'b) -> 'a -> 'b

  (* A lock held by one thread at a time. *)
  type lock
  val new_lock : string -> lock

  (* [with_lock l f x] is [f x] holding [l]; a thread already holding [l]
     just runs [f x].  Waiting for [l] can be interrupted, and a thread
     killed while holding it loses it to the next waiter within 50 ms. *)
  val with_lock : lock -> ('a -> 'b) -> 'a -> 'b

  (* Feedback.emit_MESG and Feedback.emit_WARNING off *)
  val quiet_messages : setting
  val replay_message : string -> unit
  val quiet_warnings : setting

end
