structure SmtReplaySimultaneousRealization :>
    SmtReplaySimultaneousRealization =
struct
  structure O = SmtReplayRuleObservation
  fun close {contexts,proof} =
    List.foldr (fn (context,tail) => O.DISCH context tail) proof contexts
  fun instantiate {contexts,proof,substitution} =
    O.INST substitution (close {contexts=contexts,proof=proof})
  (* Keep every component CLOSED until after the single INST. Projecting
     the resulting forest before applying witnesses preserves each result's
     own Hyp (including a CLOSED/Original collision). No expanded theorem
     is substituted, retyped, matched or simplified. The forest contains
     only the already admitted compact component laws and Boolean shells. *)
  fun instantiate_batch {proofs,substitution} =
    case proofs of [] => []
      | [(contexts,proof)] =>
          [instantiate {contexts=contexts,proof=proof,
            substitution=substitution}]
      | _ =>
        let
          val laws=Vector.fromList (List.map (fn (contexts,proof) =>
            close {contexts=contexts,proof=proof}) proofs)
          val tree=SmtReplayNamedContext.make_tree 0 (Vector.length laws)
          val forest=SmtReplayNamedContext.tree_proof laws tree
        in SmtReplayNamedContext.project tree
             (O.INST substitution forest) end
  fun apply {law,witnesses} = List.foldl (fn (proof,current) =>
    O.MP current proof) law witnesses
end
