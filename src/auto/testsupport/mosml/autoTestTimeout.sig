signature autoTestTimeout =
sig
  exception TIMEOUT of Time.time
  (* Poly/ML preempts; Moscow ML checks elapsed time when the call returns. *)
  val apply : Time.time -> ('a -> 'b) -> 'a -> 'b
  (* Preempts under both compilers; for a call that may never return.
     Moscow ML spends the whole budget even if the call returns early. *)
  val preempt : Time.time -> ('a -> 'b) -> 'a -> 'b
end
