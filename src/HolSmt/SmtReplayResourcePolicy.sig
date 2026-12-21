(* Replay resource limits. *)
signature SmtReplayResourcePolicy =
sig
  datatype limit = Uncapped | AtMost of IntInf.int

  val from_int : int -> limit
  (* The finite int form of a limit; NONE when Uncapped or beyond int. *)
  val to_int_limit : limit -> int option

  (* Zero is valid remaining capacity, but not an entry allowance. *)
  val positive : limit -> bool
  val allows : limit -> IntInf.int -> bool
end
