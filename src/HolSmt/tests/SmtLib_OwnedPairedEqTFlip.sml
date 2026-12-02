structure SmtLib_OwnedPairedEqTFlip :> SmtLib_OwnedPairedEqTFlip =
struct
  structure W=SmtReplayInvocationWork
  structure P=SmtReplayProof
  structure O=SmtLib_OwnedContextImpCanon
  val _=SmtReplayProof.prepare_source_eqt_flip
  val ERR=Feedback.mk_HOL_ERR "SmtLib_OwnedPairedEqTFlip"
  datatype plan=Plan of {lower:P.source_eqt_flip_plan,used:bool ref}
  fun protect expected operation=operation()handle primary=>
    (W.close expected;raise primary)
  fun prepare expected{incoming,index,check_type}=
    protect expected(fn()=>
      let val evidence=List.nth(#entries(O.entries_for expected incoming),
            index)
      in Plan{lower=P.prepare_source_eqt_flip expected
          {evidence=evidence,check_type=check_type},used=ref false} end)
  fun execute expected(Plan{lower,used})=
    protect expected(fn()=>
      (if !used then raise ERR "execute" "consumed"else ();
       used:=true;
       P.execute_source_eqt_flip expected
         (P.admit_source_eqt_flip expected lower)))
end
