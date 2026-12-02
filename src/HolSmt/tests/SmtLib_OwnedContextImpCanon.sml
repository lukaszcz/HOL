structure SmtLib_OwnedContextImpCanon :> SmtLib_OwnedContextImpCanon =
struct
  structure W=SmtReplayInvocationWork
  structure P=SmtReplayProof
  structure C=SmtLib_OwnedNamedContextSeeds
  structure F=SmtLib_OwnedContextFreshChoice
  structure Scope=SmtReplayOwnedScopeReceipt
  val _=SmtReplayProof.prepare_source_canonical_start
  val _=SmtLib_OwnedContextFreshChoice.prepare_canonical_universals
  datatype owner=Owner of
    {context:C.context_metadata,check_type:Type.hol_type -> unit}
  datatype selection=Selection of
    {owner:owner,candidate:C.context_candidate,ordinal:int}
  datatype receipt=Receipt of
    {selection:selection,projected:C.projected_rule,
     context:C.context_metadata,entries:P.source_condition_evidence list}
  fun protect expected operation=operation()handle primary=>
    (W.close expected;raise primary)
  fun begin expected {catalogue,check_type}=
    protect expected(fn()=>
      Owner {context=C.prepare_context_metadata expected catalogue,
        check_type=check_type})
  fun selections_for expected(owner as Owner {context,...})=
    protect expected(fn()=>
      W.with_step expected(fn()=>
        let val d=C.context_metadata_for expected context
            fun rows [] _=[]
              | rows(candidate::rest)ordinal=
                  (W.spend expected 2;
                   Selection {owner=owner,candidate=candidate,
                     ordinal=ordinal}::rows rest(ordinal+1))
        in rows(#candidates d)0 end))
  fun execute expected(selection as Selection
      {owner=Owner {context,check_type},candidate,...})=
    protect expected(fn()=>
       let
         val refined=C.refine_context_candidate expected context candidate
         val context= #metadata refined val projected= #rule refined
         val data=C.projected_rule_for expected projected
         val frame= #frame data
         val scope= #scope(Scope.description_for frame)
         val recipe=P.execute_source_rule expected
           (P.prepare_source_rule expected
             {source= #proof data,frame=frame,caller=scope,steps=[],
              terminal=P.SourceTruth,check_type=check_type})
         val asserted=P.condition_evidence_for_rule expected recipe
         fun run plan=P.execute_source_canonical_plan expected
           {ready=P.admit_source_canonical_plan expected plan,arguments=[]}
         val first=run(P.prepare_source_canonical_start expected
           {evidence=asserted,check_type=check_type})
         fun step state operation=run(P.prepare_source_canonical_step expected
           {state=state,step=operation,check_type=check_type})
         fun future state prepare=F.execute_canonical expected
           (prepare expected
             {state=state,context=context,check_type=check_type})
         (* Same DFS queue and reverse accumulator as IMP_CANON. No set,
            sorting or duplicate Source/case elimination enters this seam. *)
         fun queue [] finished=List.rev finished
           | queue(state::rest)finished=
             (case P.source_canonical_frontier_for expected state of
               P.CanonicalConjunction=>
                 let val left=step state(P.CanonicalConjunct true)
                     val right=step state(P.CanonicalConjunct false)
                 in queue(left::right::rest)finished end
             | P.CanonicalAntecedentConjunction=>
                 queue(step state P.CanonicalAntecedentConj::rest)finished
             | P.CanonicalAntecedentDisjunction=>
                 let val left=step state(P.CanonicalAntecedentDisj true)
                     val right=step state(P.CanonicalAntecedentDisj false)
                 in queue(left::right::rest)finished end
             | P.CanonicalAntecedentExistential=>
                 queue(future state F.prepare_canonical_exists::rest)finished
             | P.CanonicalCondition=>
                 queue(step state P.CanonicalUndisch::rest)finished
             | P.CanonicalImpFalse=>
                 queue(step state P.CanonicalNotIntro::rest)finished
             | P.CanonicalForall=>
                 queue(future state F.prepare_canonical_universals::rest)
                   finished
             | P.CanonicalRestrictedForall=>
                 let val plan=P.prepare_source_canonical_restricted_forall
                       expected{state=state,check_type=check_type}
                     val ready=P.admit_source_canonical_restricted_forall
                       expected plan
                     val converted=P.execute_source_canonical_restricted_forall
                       expected ready
                 in queue(converted::rest)finished end
             | P.CanonicalTerminal=>
                 let val closed=step state P.CanonicalFinish
                     val result=P.source_canonical_finished_for expected
                       closed
                 in queue rest(result::finished)end)
       in Receipt {selection=selection,projected=projected,
         context=context,entries=queue[first][]}end)
  fun entries_for expected(Receipt
      {selection=Selection {ordinal,...},projected,entries,...})=
    protect expected(fn()=>
      let val data=C.projected_rule_for expected projected
      in {ordinal=ordinal,assumption_slot= #assumption_slot data,
        source_occurrence= #source_occurrence data,entries=entries}end)
  fun receipt_context_for (Receipt {context,...})=context

end
