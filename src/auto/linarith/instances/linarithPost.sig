signature linarithPost =
sig
  (* As linarithData.register_instance_with, with the same obligations
     on the instance and its fragments. Includes the set conversions
     of the post-boss simpset. *)
  val register : simpLib.ssfrag list -> Thm.thm list ->
                 linarithData.linarith_instance -> unit
  (* As register, with the extra promise of
     linarithData.register_order_neutral_instance. *)
  val register_order_neutral : simpLib.ssfrag list -> Thm.thm list ->
                               linarithData.linarith_instance -> unit
end
