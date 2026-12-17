structure benchTactics :> benchTactics =
struct

open HolKernel

(* [linarith] is [LINARITH_TAC], the layer's port of Fast_Lin_Arith.
   [presburger] is the composite [benchLib] builds after cooper.ML --
   the facts as antecedents, a [bool_ss] pass, then intLib's Omega and
   Cooper -- and [arith] is [LINARITH_TAC] falling back to it, which is
   Isabelle's own order. *)
val table : (string * benchLib.tactic_id) list =
  [("simp", benchLib.Simp),
   ("simp_all", benchLib.Simp),
   ("auto", benchLib.Auto),
   ("blast", benchLib.Blast),
   ("force", benchLib.Force),
   ("fastforce", benchLib.Fastforce),
   ("safe", benchLib.Safe),
   ("clarify", benchLib.Clarify),
   ("clarsimp", benchLib.Clarsimp),
   ("metis", benchLib.Metis),
   ("meson", benchLib.Metis),
   ("arith", benchLib.Arith),
   ("linarith", benchLib.Linarith),
   ("presburger", benchLib.Presburger)]

fun tactic name =
  case List.find (fn (covered, _) => covered = name) table of
      SOME (_, identifier) => identifier
    | NONE =>
        raise mk_HOL_ERR "benchTactics" "tactic"
          ("no HOL4 tactic for the Isabelle method " ^ name)

val methods = map #1 table

end
