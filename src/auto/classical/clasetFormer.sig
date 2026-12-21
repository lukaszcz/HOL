(* Readings of set formers, for the classical engines' intake. *)
signature clasetFormer =
sig
  include Abbrev

  (* [set_former] declares an equation [former = reading] whose left side
     has a constant head.  The classical engines and the tableau have no
     simpset, so a membership in a set former is an atom to them unless a
     rule names the former; a theory gives them the former's reading
     instead, once for every engine.  Every former in the goal, its
     assumptions, the facts supplied and the statements of the context's
     rules is read, wherever it stands, so that a former a rule's
     instantiation would carry into a membership arrives read, and a rule
     stated about a former meets the goal's reading of it.  Left sides are
     matched higher-order, and an equation whose left side another one
     also rewrites is tried first.  remove_set_former retracts a
     declaration persistently; a name with more than one "." and no "$"
     is an error. *)
  val remove_set_former : string -> unit

  (* with_context_claset consumer body facts runs body on the claset of
     the context the tactic is applied in, with the facts installed for
     consumer and no simpset half.  The goal, its assumptions, the facts
     and the claset are read through the context's [set_former]
     equations first. *)
  val with_context_claset :
    clasetLib.fact_consumer -> (clasetLib.claset -> tactic) ->
    thm list -> tactic
end
