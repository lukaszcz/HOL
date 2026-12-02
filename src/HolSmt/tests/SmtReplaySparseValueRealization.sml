(* Static sparse specialization of the SAME entire realization programme.
   The anonymous backend cannot be supplied or replaced by a caller. *)
structure SmtReplaySparseValueRealization :>
    SmtReplaySparseValueRealization =
  SmtReplayValueRealizationFn
    (struct
       structure P=SmtReplayProof
       structure GP=SmtLib_GraphPreprocess
       structure W=SmtReplayInvocationWork
       type block=P.policy_sparse_block
       type edge=P.policy_sparse_edge
       type freeze_plan=P.policy_sparse_freeze_plan
       type batch=P.policy_sparse_realization_batch
       type receipt=P.policy_sparse_result
       datatype requirement=datatype SmtReplayValueRealization.requirement
       (* All calls below run in the same owning phase/action as the
          ordinary static backend. There is no raw theorem intake. *)
       (* The common worker still performs its ordinal query; this
          individual-Hyp programme needs no wide Context role. P's sparse
          freeze takes no opaque profiles. *)
       fun prepare_freeze expected
           {tables,contract,profiles=_,ordinal=_,check_type}=
         let
           (* Three forwarded fields and the actual request record. *)
           val _=W.spend_policy expected 4
         in P.prepare_policy_sparse_freeze expected
           {tables=tables,contract=contract,check_type=check_type}end
       val execute_freeze=P.execute_policy_sparse_freeze
       val source=P.policy_sparse_source_for
       val assembler=GP.assembler_sparse_with_policy
       fun prepare_batch expected block requests=
         let
           val _=W.spend_policy expected 1
           fun convert []=(W.spend_policy expected 1;[])
             | convert((target,edge)::rest)=
                 (W.spend_policy expected 5;
                  {target=target,edge=edge}::convert rest)
         in P.prepare_policy_sparse_realization_batch expected
           block(convert requests)end
       val execute_batch=P.execute_policy_sparse_realization_batch
       fun receipt_theorem expected receipt=
         let val data=P.policy_sparse_result_for expected receipt
             val _=W.spend_policy expected 1
         in #theorem data end
     end)
