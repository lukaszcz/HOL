(* Static native specialization of the SAME checked Boolean programme. *)
structure SmtReplayNamedBooleanNative =
struct
  type proof = Thm.thm
  val concl = Thm.concl
  val hyp = Thm.hyp
  val tag = Thm.tag
  val truth = boolTheory.TRUTH
  val definition_cnf = SmtCircuitSat.definition_cnf
  val balanced_equivalences = SmtCircuitSat.balanced_equivalences
  val refl = SmtReplayRuleObservation.REFL
  val prove_cnf = SmtCircuitSat.prove_cnf
end

structure SmtReplayNamedBoolean :> SmtReplayNamedBoolean =
  SmtReplayNamedBooleanFn(SmtReplayNamedBooleanNative)
