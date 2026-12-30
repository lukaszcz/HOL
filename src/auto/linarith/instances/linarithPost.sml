structure linarithPost :> linarithPost =
struct

(* All these instances run with the post-boss simplifier. Identify its
   two set conversions here, where they are already loaded. Depending on
   them in the earlier libraries would install them in the caller's
   simpset just by loading automation. *)
fun install register reductions comparisons =
  register
    {reductions = pred_setSimps.SET_SPEC_ss ::
                  pred_setSimps.GSPEC_SIMP_ss :: reductions,
     comparisons = comparisons}

val register = install linarithData.register_instance_with
val register_order_neutral =
  install linarithData.register_order_neutral_instance

end
