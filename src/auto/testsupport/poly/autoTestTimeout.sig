signature autoTestTimeout =
sig
  exception TIMEOUT of Time.time
  (* Poly/ML preempts; Moscow ML checks elapsed time when the call returns. *)
  val apply : Time.time -> ('a -> 'b) -> 'a -> 'b
end
