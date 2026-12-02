structure SmtLib_OwnedConditionalPredicate
  :> SmtLib_OwnedConditionalPredicate =
struct
  structure W=SmtReplayInvocationWork
  structure G=SmtReplayGraph
  structure P=SmtReplayProof
  structure O=SmtLib_OwnedContextImpCanon
  structure Scope=SmtReplayOwnedScopeReceipt
  val _=SmtReplayProof.prepare_source_predicate_conditional
  val _=SmtReplayConj.conj_discharge_template_data
  val ERR=Feedback.mk_HOL_ERR "SmtLib_OwnedConditionalPredicate"
  datatype plan=Plan of
    {incoming:O.receipt,index:int,proof:Thm.thm,
     lower:P.source_predicate_conditional_plan,used:bool ref}
  fun protect expected action=action()handle primary=>
    (W.close expected;raise primary)
  fun prepare expected{incoming,index,check_type}=
    protect expected(fn()=>
      let val evidence=List.nth(#entries(O.entries_for expected incoming),
            index)
          val d=SmtReplayConj.conj_discharge_template_data
            (SmtReplayConj.conj_discharge_template())
          val lower=P.prepare_source_predicate_conditional expected
            {evidence=evidence,statement=Thm.concl(#proof d),
             first= #first d,second= #second d,third= #third d,
             check_type=check_type}
      in Plan{incoming=incoming,index=index,proof= #proof d,
          lower=lower,used=ref false} end)
  datatype completed=Completed of
    {incoming:O.receipt,index:int,
     lower:P.source_predicate_conditional_completed,
     evidence:P.source_condition_evidence}
  fun execute_retained expected(Plan{incoming,index,lower,proof,used})=
    protect expected(fn()=>
      (if !used then raise ERR "execute" "consumed"else ();
       used:=true;
       let val ready=P.admit_source_predicate_conditional expected lower
           val d=P.source_predicate_conditional_import_for expected ready
           val law=case #import d of NONE=>NONE | SOME import=>
             W.with_step expected(fn()=>
               let val frame=Scope.description_for(#frame d)
                   val graph= #graph frame val scope= #scope frame
                   val cap= #template_limit(W.semantic_limits expected)
                   val source=G.execute_import import
                   val opened=G.record_opened_view
                     graph scope cap(#node source)
               in SOME(P.record_closed_from_import
                     graph scope{node= #node opened,theorem=proof,
                       template_limit=cap,check_type=fn _=>()})end)
           val(lower_completed,result)=
             P.execute_source_predicate_conditional_completed expected
               {ready=ready,law=law}
       in Completed{incoming=incoming,index=index,lower=lower_completed,
         evidence=result}end))
  fun execute expected value=
    let val Completed{evidence,...}=execute_retained expected value
    in evidence end
  fun completed_for expected(Completed{incoming,index,lower,evidence})=
    protect expected(fn()=>
      let val d=P.source_predicate_conditional_completed_for expected lower
      in {evidence=evidence,lower=lower,incoming=incoming,index=index,
        frame= #frame d}end)
end
