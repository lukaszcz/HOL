structure aesopCorpus :> aesopCorpus =
struct

open HolKernel Parse
local open listTheory in end

val list_strength_smoke =
  [("append",
   ``((x:'a) :: xs) ++ ys = x :: (xs ++ ys)``),
   ("length",
    ``LENGTH [(x:'a); y] = SUC (SUC 0)``),
   ("reverse",
    ``REVERSE [(x:'a); y] = [y; x]``),
   ("membership",
    ``MEM (x:'a) ([y] ++ xs) <=> (x = y) \/ MEM x xs``)]

val pelletier_propositional_smoke =
  [(1, ``(P ==> Q) <=> (~Q ==> ~P)``),
   (2, ``~~P <=> P``),
   (4, ``(~P ==> Q) <=> (~Q ==> P)``),
   (5, ``((P \/ Q) ==> (P \/ R)) ==> (P \/ (Q ==> R))``),
   (8, ``((P ==> Q) ==> P) ==> P``)]

val aesop_coupled_goals =
  [(30,
    ([],
     ``(!x:'a. P x \/ Q x ==> ~R x) /\
       (!x. (Q x ==> ~ss x) ==> P x /\ R x) ==> !x. ss x``)
    : Abbrev.goal),
   (31,
    ([],
     ``~(?x:'a. P x /\ (Q x \/ R x)) /\ (?x. L x /\ P x) /\
       (!x. ~R x ==> M x) ==> ?x. L x /\ M x``))]

end
