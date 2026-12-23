Theory seedRichListAlone
Ancestors
  rich_listAutoSeed
Libs
  clasimpLib classicalLib tableauLib

(* A theory whose only seed is rich_listAutoSeed has the classical rules
   of every law it rewrites with: [list_all2_rev] (src/HOL/List.thy:3042
   @ f7e02b7e) is [iff], and the reversal of LIST_REL closes in either
   direction by its views alone. *)
fun fail message = raise Fail ("rich_list seed alone: " ^ message)

val goals =
  [``LIST_REL (R : 'a -> 'b -> bool) (REVERSE a) (REVERSE b) ==>
     LIST_REL R a b``,
   ``LIST_REL (R : 'a -> 'b -> bool) a b ==>
     LIST_REL R (REVERSE a) (REVERSE b)``]

val tactics =
  [("SAFE_TAC", classicalLib.SAFE_TAC []),
   ("CLARIFY_TAC", classicalLib.CLARIFY_TAC []),
   ("FAST_TAC", classicalLib.FAST_TAC []),
   ("BLAST_TAC", tableauLib.BLAST_TAC [])]

fun closes tactic goal =
  case Lib.total (fn goal => Tactical.VALID tactic goal (Context.snapshot ()))
         ([], goal) of
      SOME ([], _) => true
    | _ => false

val _ =
  List.app
    (fn (name, tactic) =>
      List.app
        (fn goal =>
          if closes tactic goal then ()
          else fail (name ^ " leaves " ^ Parse.term_to_string goal))
        goals)
    tactics
