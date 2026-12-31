(* Readings of set formers, for the classical engines' intake. *)
signature clasetFormer =
sig
  include Abbrev

  (* [set_former] declares an equation [former = reading] whose left side
     has a constant head; any other theorem is dropped with a warning
     when declared.  The classical engines and the tableau have no
     simpset, so a membership in a set former is an atom to them unless a
     rule names the former; a theory gives them the former's reading
     instead, once for every engine.  Where a former is read depends on
     the tactic ([scope] below); read everywhere, a former a rule's
     instantiation would carry into a membership arrives read, and a rule
     stated about a former meets the goal's reading of it.  Left sides are
     matched higher-order, and an equation whose left side another one
     also rewrites is tried first.  remove_set_former retracts a
     declaration persistently; a name with more than one "." and no "$"
     is an error. *)
  val remove_set_former : string -> unit

  (* Where a reading is taken.  Everywhere: every former in the goal, its
     assumptions, the facts and the statements of the context's rules,
     for a tactic that closes the goal or fails.  AtMemberships: only the
     set of a membership [x IN former] or the former applied as
     [former x], in the goal, its assumptions and the facts, the rules
     left as stated, for a tactic that returns goals: a former elsewhere
     comes back as the user wrote it, and a membership in one as the
     condition the reading gives, the step Isabelle's [mem_Collect_eq]
     [iff] takes in clarify. *)
  datatype scope = Everywhere | AtMemberships

  (* with_context_claset scope consumer body facts runs body on the
     claset of the context the tactic is applied in, with the facts
     installed for consumer and no simpset half.  The goal, its
     assumptions, the facts and, Everywhere, the claset are read through
     the context's [set_former] equations first. *)
  val with_context_claset :
    scope -> clasetLib.fact_consumer -> (clasetLib.claset -> tactic) ->
    thm list -> tactic
  (* The same on the given claset in place of the context's. *)
  val with_given_claset :
    scope -> clasetLib.fact_consumer -> (clasetLib.claset -> tactic) ->
    clasetLib.claset -> thm list -> tactic
  (* [with_prepared_claset prepare] is [with_given_claset] that runs on
     the claset [prepare ctxt facts cs] gives in place of the claset [cs]
     as read, where [facts] are the facts as read, and hands the body
     what [prepare] gives with it. *)
  val with_prepared_claset :
    (Context.t -> thm list -> clasetLib.claset -> clasetLib.claset * 'a) ->
    scope -> clasetLib.fact_consumer ->
    ('a -> clasetLib.claset -> tactic) ->
    clasetLib.claset -> thm list -> tactic

  (* One size and expansion check shared by the terms of a trial.
     Raises HOL_ERR when the trial should be declined. *)
  val small_input : unit -> term -> unit

  (* A guarded rule in the read claset can name a set satisfying the
     first conjunct. Ask the engine to prove the second, with that same
     set substituted. Return only a complete proof supported by the goal. *)
  val comprehension : clasetLib.claset -> goal -> (term -> thm) -> thm option
end
