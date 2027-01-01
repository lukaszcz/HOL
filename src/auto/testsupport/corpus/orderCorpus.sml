structure orderCorpus :> orderCorpus =
struct

open HolKernel Parse
local open relationTheory in end

val order_proved =
  [("a chain of weak steps closes on transitivity alone",
    ``!R a b c d.
      relation$transitive R ==> R a b ==> R b c ==> R c d ==> R a d``),
   ("a named order is taken apart for its axioms",
    ``!le a b c.
      relation$WeakLinearOrder le ==> le a b ==> le b c ==> le a c``),
   ("two chains meeting head to tail are identified by antisymmetry",
    ``!le a b c.
      relation$WeakOrder le ==>
      le a b ==> le b c ==> le c a ==> (a = c)``),
   ("a refused weak step is read as a strict one under totality",
    ``!le a b c.
      relation$WeakLinearOrder le ==>
      ~le a b ==> le a c ==> le c b ==> F``),
   ("an equation joins the chain it stands in",
    ``!le a b c.
      relation$WeakOrder le ==> le a b ==> (b = c) ==> le a c``),
   ("a strict primitive chains as the strict part of its closure",
    ``!lt a b c.
      relation$StrongLinearOrder lt ==>
      lt a b ==> lt b c ==> ~(c = a)``),
   ("a strict primitive chains in the spelling the goal uses",
    ``!lt a b c.
      relation$StrongOrder lt ==> lt a b ==> lt b c ==> lt a c``)]

val order_refused =
  [("a step the chain does not reach is refused",
    ``!R a b c.
      relation$transitive R ==> R a b ==> R b c ==> R c a``),
   ("a relation with no order axiom is refused",
    ``!R a b c. R a b ==> R b c ==> R a c``)]

end
