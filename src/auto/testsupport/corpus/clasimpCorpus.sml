structure clasimpCorpus :> clasimpCorpus =
struct

open HolKernel Parse
local open listTheory optionTheory pred_setTheory in end

val force_logic_goals : Abbrev.goal list =
  [([], ``((P ==> Q) /\ P) ==> Q``),
   ([], ``(!x:'a. P x ==> Q x) ==> P a ==> Q a``),
   ([], ``(P \/ Q) ==> (P ==> R) ==> (Q ==> R) ==> R``)]

val force_native_goals : Abbrev.goal list =
  [([], ``MEM (x:'a) (x :: xs)``),
   ([], ``THE (SOME (x:'a)) = x``),
   ([],
    ``((x:'a) IN (s UNION t)) =
      (x IN s \/ x IN t)``)]

val force_goals = force_logic_goals @ force_native_goals

val auto_logic_goals : Abbrev.goal list =
  [([], ``((P ==> Q) /\ P) ==> Q``),
   ([], ``(!x:'a. P x ==> Q x) ==> P a ==> Q a``),
   ([], ``(P \/ Q) ==> (P ==> R) ==> (Q ==> R) ==> R``),
   ([], ``(~P ==> P) ==> P``)]

val auto_native_goals : Abbrev.goal list =
  [([], ``MEM (x:'a) (x :: xs)``),
   ([], ``THE (SOME (x:'a)) = x``),
   ([],
    ``((x:'a) IN (s UNION t)) =
      (x IN s \/ x IN t)``)]

val auto_goals = auto_logic_goals @ auto_native_goals

val auto_idempotence_goals : Abbrev.goal list =
  [([], ``T /\ clasimp_auto_stable_a``),
   ([], ``clasimp_auto_stable_b ==> clasimp_auto_stable_c``),
   ([``P (if clasimp_auto_stable_b then x:'a else y) : bool``],
    ``clasimp_auto_stable_d:bool``)]

end
