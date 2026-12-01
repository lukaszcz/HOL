signature ThreadCell =
sig

  (* [new init] is a cell that gives each thread its own ref, made by
     [init ()] on the thread's first use of the cell. *)
  val new : (unit -> 'a) -> unit -> 'a ref

  (* [carry ()], called on a thread, gives a runner: [run f] calls [f ()]
     on any thread with the calling thread's cells, then gives that thread
     its own back.  For handing a call's work to another thread while the
     calling thread waits; two threads must not run on the same cells at
     once. *)
  val carry : unit -> (unit -> 'a) -> 'a

end
