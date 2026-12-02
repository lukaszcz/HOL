structure SmtLib_OwnedBooleanImpEq :> SmtLib_OwnedBooleanImpEq =
struct
  structure G=SmtReplayGraph
  structure W=SmtReplayInvocationWork
  structure P=SmtReplayProof
  structure O=SmtLib_OwnedContextImpCanon
  structure H=SmtLib_OwnedIncomingHypFV
  val _=SmtLib_OwnedIncomingHypFV.prepare
  val _=SmtReplayProof.prepare_source_eqt_flip
  structure Scope=SmtReplayOwnedScopeReceipt
  val _=SmtReplayProof.source_condition_statement_for
  val _=SmtLib_OwnedContextImpCanon.entries_for
  val _=SmtReplayConj.false_template
  val _=SmtReplayProof.prepare_source_false_law
  val ERR=Feedback.mk_HOL_ERR "SmtLib_OwnedBooleanImpEq"
  datatype action=DiscardTruth | Positive | Negative | KeepEquality
    | LoopEquality | FixedFalse of SmtReplayConj.false_template
    | FlipEquality | NeedEqualityHyp
  datatype false_plan=FalsePlan of
    {frame:Scope.receipt,template_proof:Thm.thm,closing:Term.term option,
     types:Type.hol_type list,check_type:Type.hol_type -> unit,
     lower:P.source_false_law_plan}
  datatype prepared=Clause of P.source_condition_rule_plan
    | FalseLaw of false_plan
    | LoopPair of P.source_condition_loop_plan
    | PairedEqT of P.source_eqt_flip_plan
  datatype plan=Plan of
    {raw:O.receipt,batches:prepared list list,used:bool ref}
  datatype receipt=Receipt of
    {raw:O.receipt,entries:P.source_condition_evidence list}
  fun protect expected operation=operation()handle primary=>
    (W.close expected;raise primary)
  fun prepare_false expected evidence template check_type=
    protect expected(fn()=>
    let val parent=P.source_condition_statement_for expected evidence
        val frame= #frame parent
        val limits=W.semantic_limits expected
        val(template_proof,statement,closing,types)=
          W.with_step expected(fn()=>
          let val proof= #proof(SmtReplayConj.false_template_data template)
              val template_limit= #template_limit limits
              val policies=ref([]:Type.hol_type list)
              val budget=ref(0:IntInf.int)
              fun tick n=W.spend expected n
              fun bounded term=
                (case SmtReplayImport.bounded_raw_size template_limit term of
                   SOME n=>tick n | NONE=>raise ERR "false_quote"
                     "original raw template allowance";
                 case SmtReplayImport.bounded_binder_size template_limit
                     term of SOME n=>tick n | NONE=>raise ERR "false_quote"
                       "original binder template allowance")
              fun typ ty=
                (tick 1;policies:=ty:: !policies;
                 if Type.is_vartype ty then
                   (tick(String.size(Type.dest_vartype ty));1)
                 else let val {Thy,Tyop,Args}=Type.dest_thy_type ty
                          val _=tick(String.size Thy+String.size Tyop)
                      in 1+List.foldl(fn(t,n)=>n+typ t)0 Args end)
              fun metrics term=
                let val _=tick 1 val a=typ(Term.type_of term)
                in if Term.is_abs term then
                    let val(v,b)=Term.dest_abs term
                        val domain=typ(Term.type_of v)
                        val(r,i,c)=metrics b
                    in(1+r,2+i,a+domain+c)end
                  else if Term.is_comb term then
                    let val(f,x)=Term.dest_comb term
                        val(r,i,b)=metrics f val(s,j,c)=metrics x
                    in(1+r+s,1+i+j,a+b+c)end else(1,1,a)end
              fun record hypotheses term=
                let fun cost value=
                      let val _=bounded value val(r,i,a)=metrics value
                      in IntInf.fromInt(r+i+a)end
                    val amount=List.foldl(fn(t,n)=>n+cost t)0
                      (term::hypotheses)
                    val _=budget:= !budget+amount
                in if !budget<=IntInf.fromInt(W.work_limit expected-
                      #charged(W.audit expected))then ()else raise ERR
                    "false_quote" "original cumulative Work"end
              val hypotheses=Thm.hyp proof
              val conclusion=Thm.concl proof
              val(closing,statement)=case hypotheses of []=>
                    (NONE,conclusion)
                | [hypothesis]=>
                    (SOME hypothesis,boolSyntax.mk_imp(hypothesis,conclusion))
                | _=>raise ERR "false_quote" "fixed template has extra Hyp"
              (* TF/FT have one native Hyp: forecast the actual DISCH input
                 and result before closing it. x_eq_false is already closed. *)
              val _=case closing of NONE=>record []conclusion
                | SOME _=>(record hypotheses conclusion;record []statement)
              val _=if !budget<=IntInf.fromInt(W.work_limit expected-
                    #charged(W.audit expected))then
                  W.spend expected(IntInf.toInt(!budget))else raise ERR
                    "false_quote" "original cumulative Work"
          in(proof,statement,closing,List.rev(!policies))end)
        val lower=P.prepare_source_false_law expected
          {evidence=evidence,law_statement=statement,check_type=check_type}
    in FalsePlan{template_proof=template_proof,frame=frame,closing=closing,
         types=types,check_type=check_type,lower=lower} end)
  fun execute_false expected(FalsePlan
      {frame,template_proof,closing,types,check_type,lower})=
    protect expected(fn()=>
       (* Both portfolios were reserved during prepare. All schema/Source
          policies precede this template's first native DISCH/import. *)
       let val ready=P.admit_source_false_law expected lower
           val _=W.with_step expected(fn()=>List.app check_type types)
           val fact=W.with_step expected(fn()=>
             let val sd=Scope.description_for frame
                 val graph= #graph sd val scope= #scope sd
                 val cap= #template_limit(W.semantic_limits expected)
                 val closed=case closing of NONE=>template_proof
                   | SOME condition=>
                       SmtReplayRuleObservation.DISCH condition template_proof
                 val imported=G.import graph scope cap(Thm.concl closed)
                 val opened=G.record_opened_view graph scope cap
                   (#node imported)
             in P.record_closed_from_import
                   graph scope{node= #node opened,theorem=closed,
                     template_limit=cap,check_type=fn _=>()} end)
       in P.execute_source_false_law expected {ready=ready,law=fact} end)
  fun prepare expected{raw,check_type}=
    protect expected(fn()=>
    let val entries= #entries(O.entries_for expected raw)
        (* These producers own their actions. Prepare actual incoming Hyp
           BEFORE entering any classifier action or future UNDISCH. *)
        val rows=Portable.mapi(fn index=>fn evidence=>
          (evidence,P.prepare_source_condition_hyp_fv_origins
             expected evidence,index))entries
        val equality_hyp=ref(NONE:H.receipt option)
        val limits=W.semantic_limits expected
        val output= #output_limit limits
        fun choose(evidence,origins,index)=
          let val d=P.source_condition_statement_for expected evidence
              val actual_hyp=P.source_condition_hyp_fv_origins_for
                expected origins
              val equality_row=case !equality_hyp of NONE=>NONE
                | SOME held=>
                    let val row=List.nth(#entries(H.entries_for expected held),
                          index)
                    in SOME {frame= #frame row,statement= #statement row,
                      variables= #variables row,unknown= #unknown row}end
              val selected=W.with_step expected(fn()=>
                let fun tick n=W.spend expected n
                    val statement= #statement d
                    (* FIRST inspect bounded public syntax, before any
                       metric can open an unsupported binder body. *)
                    fun binder_free term=
                      let fun pending [] visits=true
                            | pending(current::rest)visits=
                              if visits>=output then raise ERR "prepare"
                                "actual local syntax exceeds original output"
                              else(tick 1;
                                if Term.is_abs current then false
                                else if Term.is_comb current then
                                  let val(f,x)=Term.dest_comb current
                                  in pending(f::x::rest)(visits+1)end
                                else pending rest(visits+1))
                      in pending[term]0 end
                    val _=if binder_free statement then ()else raise ERR
                      "prepare"
                      "authentic stock prerequisite: binder/function rule"
                    fun bound metric=case metric output statement of
                        SOME count=>tick count | NONE=>raise ERR "prepare"
                          "actual local syntax exceeds original output"
                    val _=bound SmtReplayImport.bounded_raw_size
                    val _=bound SmtReplayImport.bounded_binder_size
                    fun same(a,b)=(tick 1;Term.aconv a b)
                    fun constant term value=Term.is_const term andalso
                      Term.same_const term value
                    fun has_binder term=
                      (tick 1;if Term.is_abs term then true
                       else if Term.is_comb term then
                         let val(a,b)=Term.dest_comb term
                         in has_binder a orelse has_binder b end else false)
                    fun member term values=List.exists
                      (fn old=>(tick 1;Term.term_eq term old))values
                    fun add term values=if member term values then values
                      else(tick 1;term::values)
                    fun free term values=
                      (tick 1;if Term.is_var term then add term values
                       else if Term.is_comb term then
                         let val(a,b)=Term.dest_comb term
                         in free b(free a values)end else values)
                    fun occurs pattern term=
                      (tick 1;if same(pattern,term)then true
                       else if Term.is_comb term then
                         let val(a,b)=Term.dest_comb term
                         in occurs pattern a orelse occurs pattern b end
                       else false)
                    fun prerequisite reason=raise ERR "prepare"
                      ("authentic stock prerequisite: "^reason)
                    fun hyp_present variable=
                      if member variable(#variables actual_hyp)then true
                      else if null(#unknown actual_hyp)then false
                      else prerequisite "actual Hyp-only FV unresolved"
                    fun equality left right=
                      let val hd=case equality_row of NONE=>actual_hyp
                            | SOME row=>row
                          fun present variable=
                            if member variable(#variables hd)then SOME true
                            else if null(#unknown hd)then SOME false
                            else NONE
                          val lhs=free left[]
                          fun coverage []=SOME true
                            | coverage(variable::rest)=
                                if member variable lhs then coverage rest
                                else case present variable of
                                  SOME true=>coverage rest
                                | SOME false=>SOME false | NONE=>NONE
                      in case coverage(free right[])of
                        NONE=>NeedEqualityHyp
                      | SOME false=>FlipEquality
                      | SOME true=>
                          if not(Term.is_var left)then KeepEquality
                          else case present left of
                            SOME true=>KeepEquality
                          | SOME false=>FlipEquality
                          | NONE=>NeedEqualityHyp end
                    val _=if has_binder statement then
                        prerequisite "binder/function rule"else ()
                    val action=if constant statement boolSyntax.T then
                        DiscardTruth
                      else if constant statement boolSyntax.F then
                        FixedFalse(SmtReplayConj.false_template
                          SmtReplayConj.FalseConclusion)
                      else if boolSyntax.is_imp_only statement then
                        prerequisite "CONJ_DISCH conditional rule"
                      else if boolSyntax.is_eq statement then
                        let val(left,right)=boolSyntax.dest_eq statement
                            val _=if Type.compare(Term.type_of left,
                                Type.bool)=EQUAL then ()else
                              prerequisite "non-Boolean equality"
                            val loop=if Term.is_var left then
                                member left(free right[])
                              else occurs left right
                        in if loop then LoopEquality
                          else if constant left boolSyntax.T andalso
                              constant right boolSyntax.F then
                            FixedFalse(SmtReplayConj.false_template
                              SmtReplayConj.TruthEqualsFalse)
                          else if constant left boolSyntax.F andalso
                              constant right boolSyntax.T then
                            FixedFalse(SmtReplayConj.false_template
                              SmtReplayConj.FalseEqualsTruth)
                          else if constant left boolSyntax.T orelse
                              constant left boolSyntax.F then
                            prerequisite "constant-left orientation/template"
                          else if Term.is_var left then equality left right
                          else if boolSyntax.is_eq left then
                            prerequisite "nested equation flip"
                          else
                            equality left right
                        end
                      else if boolSyntax.is_neg statement then
                        let val operand=boolSyntax.dest_neg statement
                        in if boolSyntax.is_eq operand then
                            prerequisite "negative equality symmetry schema"
                          else if Term.is_var operand then
                            if hyp_present operand then Negative
                            else DiscardTruth
                          else Negative end
                      else if Term.is_var statement then
                        if hyp_present statement then Positive
                        else DiscardTruth
                      else
                        let val(head,_)=HolKernel.strip_comb statement
                        in if Term.is_const head andalso
                            #Thy(Term.dest_thy_const head)="marker"andalso
                            #Name(Term.dest_thy_const head)="Abbrev"then
                            prerequisite "Abbrev/function conversion"
                          else Positive end
                in action end)
              val frame= #frame d
              val caller= #scope(Scope.description_for frame)
              fun rule steps terminal=Clause(P.prepare_source_condition_rule
                expected{evidence=evidence,frame=frame,caller=caller,
                  steps=steps,terminal=terminal,check_type=check_type})
          in case selected of DiscardTruth=>[]
            | Positive=>[rule[]P.SourceTruth]
            | Negative=>[rule[]P.SourceFalse]
            | KeepEquality=>[rule[]P.SourceEquality]
            | LoopEquality=>
                let fun loop_rule steps=P.prepare_source_condition_rule
                      expected{evidence=evidence,frame=frame,caller=caller,
                        steps=steps,terminal=P.SourceTruth,
                        check_type=check_type}
                    val first=loop_rule[]
                    val second=loop_rule[P.EvidenceSymmetry]
                in [LoopPair(P.prepare_source_condition_loop expected
                  {first=first,second=second})]end
            | FixedFalse template=>[FalseLaw(prepare_false expected
                evidence template check_type)]
            | FlipEquality=>
                [PairedEqT(P.prepare_source_eqt_flip expected
                  {evidence=evidence,check_type=check_type})]
            | NeedEqualityHyp=>
                (case !equality_hyp of SOME _=>raise ERR "prepare"
                   ("authentic stock prerequisite: "^
                    "actual Hyp-only FV unresolved")
                 | NONE=>
                     let (* H owns actions; this is outside the classifier. *)
                         val held=H.prepare expected raw
                         val _=W.with_step expected(fn()=>
                           (W.spend expected 2;equality_hyp:=SOME held))
                     in choose(evidence,origins,index)end)end
    in Plan{raw=raw,batches=List.map choose rows,used=ref false} end)
  fun execute expected(Plan{raw,batches,used})=
    protect expected(fn()=>
      (if !used then raise ERR "execute" "primitive plan consumed"else ();
       used:=true;
       let fun run prepared=case prepared of Clause clause=>
                 [P.execute_source_condition_rule expected clause]
             | FalseLaw value=>[execute_false expected value]
             | LoopPair value=>P.execute_source_condition_loop expected
                 (P.admit_source_condition_loop expected value)
             | PairedEqT value=>P.execute_source_eqt_flip expected
                 (P.admit_source_eqt_flip expected value)
       in Receipt{raw=raw,
            entries=List.concat(List.map(List.concat o List.map run)
              batches)} end))
  fun entries_for expected(Receipt{raw,entries})=
    let val data=O.entries_for expected raw
    in {ordinal= #ordinal data,assumption_slot= #assumption_slot data,
      source_occurrence= #source_occurrence data,entries=entries}end
end
