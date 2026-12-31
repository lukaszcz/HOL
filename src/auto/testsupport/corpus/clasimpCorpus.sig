(* The goals of the clasimp suite's batteries. *)
signature clasimpCorpus =
sig
  val force_logic_goals : Abbrev.goal list
  val force_native_goals : Abbrev.goal list
  val force_goals : Abbrev.goal list

  val auto_logic_goals : Abbrev.goal list
  val auto_native_goals : Abbrev.goal list
  val auto_goals : Abbrev.goal list
  (* Goals AUTO_TAC changes without closing. *)
  val auto_idempotence_goals : Abbrev.goal list
end
