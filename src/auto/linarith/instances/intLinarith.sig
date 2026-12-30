signature intLinarith =
sig
  (* Reinstall the instance with its projections after replacement. *)
  val register : unit -> unit
  val instance : linarithData.linarith_instance
end
