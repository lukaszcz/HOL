structure SmtReplaySimultaneousRealization :>
    SmtReplaySimultaneousRealization =
struct
  structure O = SmtReplayRuleObservation
  fun close {contexts,proof} =
    List.foldr (fn (context,tail) => O.DISCH context tail) proof contexts
  fun instantiate {contexts,proof,substitution} =
    O.INST substitution (close {contexts=contexts,proof=proof})
  fun apply {law,witnesses} = List.foldl (fn (proof,current) =>
    O.MP current proof) law witnesses
end
