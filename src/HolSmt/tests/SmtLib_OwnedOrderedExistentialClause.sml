(* An ordered selected-clause antecedent operation, not full context SIMPLE. *)
structure SmtLib_OwnedOrderedExistentialClause :>
    SmtLib_OwnedOrderedExistentialClause =
struct
  structure W=SmtReplayInvocationWork
  structure P=SmtReplayProof
  structure C=SmtLib_OwnedNamedContextSeeds
  structure F=SmtLib_OwnedContextFreshChoice
  structure Scope=SmtReplayOwnedScopeReceipt
  val _=SmtLib_OwnedContextFreshChoice.prepare_antecedent
  val ERR=Feedback.mk_HOL_ERR "SmtLib_OwnedOrderedExistentialClause"
  datatype owner=Owner of
    {context:C.context_metadata,check_type:Type.hol_type -> unit}
  datatype selection=Selection of
    {owner:owner,candidate:C.context_candidate,ordinal:int}
  datatype plan=Plan of
    {ordinal:int,projected:C.projected_rule,
     antecedent:F.antecedent_plan,available:bool ref}
  datatype receipt=Receipt of
    {ordinal:int,projected:C.projected_rule,
     evidence:P.source_condition_evidence}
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
  (* This inspection only selects a supported actual grammar. It grants
     no freshness, Source, variable, theorem, or primitive allowance. *)
  fun linear_frontier expected evidence=
    let val origins=P.prepare_source_condition_binder_origins expected
          evidence
    in W.with_step expected(fn()=>
      let
        fun tick n=W.spend expected n
        fun guarded operation=
          (tick 1;let val value=operation()in tick 1;value end)
        fun is_false term=Term.is_const term andalso
          Term.same_const term boolSyntax.F
        fun positive_atom term=
          not(boolSyntax.is_imp_only term orelse boolSyntax.is_conj term
            orelse boolSyntax.is_disj term orelse boolSyntax.is_forall term
            orelse boolSyntax.is_exists term orelse boolSyntax.is_neg term
            orelse boolSyntax.is_res_forall term
            orelse boolSyntax.is_eq term orelse is_false term orelse
            (Term.is_const term andalso Term.same_const term boolSyntax.T))
        fun frontier term=
          (tick 1;
           if not(boolSyntax.is_imp_only term)then raise ERR "frontier"
             "actual implication spine has no existential antecedent"
           else let val(ant,body)=guarded(fn()=>
                      boolSyntax.dest_imp_only term)
             in if boolSyntax.is_conj ant orelse boolSyntax.is_disj ant then
                  raise ERR "frontier"
                    "stock ordered branching continuation is required"
                else if boolSyntax.is_exists ant then
                  if positive_atom body then ()else raise ERR "frontier"
                    "stock consequent continuation is required"
                else if is_false body then raise ERR "frontier"
                  "stock NOT_INTRO continuation is required"
                else frontier body end)
        val data=P.source_condition_binder_origins_for expected origins
        val(lhs,rhs)=guarded(fn()=>boolSyntax.dest_eq(#statement data))
        val _=if Term.is_const rhs andalso
            Term.same_const rhs boolSyntax.T then ()else
          raise ERR "frontier" "actual assertion equality is required"
      in frontier lhs end)end
  fun prepare expected
      (Selection {owner=Owner {context,check_type},candidate,ordinal})=
    protect expected(fn()=>
       let
         val refined=C.refine_context_candidate expected context candidate
         val projected= #rule refined val context= #metadata refined
         val data=C.projected_rule_for expected projected
         val frame= #frame data
         val scope= #scope(Scope.description_for frame)
         val recipe=P.execute_source_rule expected
           (P.prepare_source_rule expected
             {source= #proof data,frame=frame,caller=scope,steps=[],
              terminal=P.SourceTruth,check_type=check_type})
         val evidence=P.condition_evidence_for_rule expected recipe
         val _=linear_frontier expected evidence
         val choice=F.prepare_existential expected
           {evidence=evidence,context=context}
         val antecedent=F.prepare_antecedent expected choice
           {check_type=check_type}
       in Plan {ordinal=ordinal,projected=projected,antecedent=antecedent,
           available=ref true} end)
  fun execute expected(Plan {ordinal,projected,antecedent,available})=
    protect expected(fn()=>
      (if !available then ()else raise ERR "execute" "consumed plan";
       available:=false;
       Receipt {ordinal=ordinal,projected=projected,
         evidence=F.execute_antecedent expected antecedent}))
  fun evidence_for expected(Receipt {ordinal,projected,evidence})=
    protect expected(fn()=>
      let val data=C.projected_rule_for expected projected
      in {frame= #frame data,ordinal=ordinal,
         assumption_slot= #assumption_slot data,
         source_occurrence= #source_occurrence data,evidence=evidence}end)
end
