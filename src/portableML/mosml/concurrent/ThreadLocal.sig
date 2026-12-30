signature ThreadLocal =
sig

  type 'a t
  val new : unit -> 'a t
  val get : 'a t -> 'a option
  val set : 'a t * 'a -> unit

  (* The calling thread, to key what is kept for each thread, and
     whether a thread is still running. *)
  type thread
  val self : unit -> thread
  val equal : thread * thread -> bool
  val isActive : thread -> bool

end
