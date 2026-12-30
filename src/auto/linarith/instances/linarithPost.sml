structure linarithPost :> linarithPost =
struct

(* All these instances run with the post-boss simplifier. Identify its
   two set conversions here, where they are already loaded. Depending on
   them in the earlier libraries would install them in the caller's
   simpset just by loading automation. *)
fun register reductions comparisons =
  linarithData.register_instance_with
    {reductions = pred_setSimps.SET_SPEC_ss ::
                  pred_setSimps.GSPEC_SIMP_ss :: reductions,
     comparisons = comparisons}

end
