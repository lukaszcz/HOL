(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtReplaySourceConsumerSession :> SmtReplaySourceConsumerSession =
struct
  structure W = SmtReplayWrapperSession
  structure Work = SmtReplayInvocationWork

  val discover = W.discover

  fun complete session action =
    SolverSpec.complete_owned (fn () => W.close session) action ()

  fun run session replay =
    complete session (fn () => replay (W.graph session) (W.scope session)
      (W.sources session) (W.preprocessing session))

  fun prove_cpc_using session
      {proof,ordinary_limit,template_limit,worker,force_worker} =
    run session (fn graph => fn scope => fn sources => fn preprocessing =>
      CPC_GraphProofReplay.prove_preprocessed_using
        {graph = graph,scope = scope,sources = sources,
         preprocessing = preprocessing,proof = proof,
         ordinary_limit = ordinary_limit,template_limit = template_limit,
         worker = worker,force_worker = force_worker})

  fun prove_z3_using session {proof,template_limit,local_law,nnf} =
    run session (fn graph => fn scope => fn sources => fn preprocessing =>
      Z3_GraphProofReplay.check_proof_with_preprocessed_sources_using
        graph scope
        {sources = sources,preprocessing = preprocessing,proof = proof,
         template_limit = template_limit,local_law = local_law,nnf = nnf})
  val discover_with_work = W.discover_with_work

  fun run_with_work expected session replay =
    run session replay handle primary => (Work.close expected;raise primary)

  fun prove_cpc_with_work_using expected session
      {proof,ordinary_limit,template_limit,worker,force_worker} =
    run_with_work expected session
      (fn graph => fn scope => fn sources => fn preprocessing =>
        CPC_GraphProofReplay.prove_preprocessed_with_work_using expected
          {graph=graph,scope=scope,sources=sources,preprocessing=preprocessing,
           proof=proof,ordinary_limit=ordinary_limit,
           template_limit=template_limit,
           worker=worker,force_worker=force_worker})

  fun prove_cpc_admitted_with_clauses_and_work_using expected session
      {proof,ordinary_limit,template_limit,worker,clause_worker,force_worker} =
    run_with_work expected session
      (fn graph => fn scope => fn sources => fn preprocessing =>
        CPC_GraphProofReplay.prove_admitted_using
          {graph=graph,scope=scope,sources=sources,
           preprocessing=SOME preprocessing,work=SOME expected,
           proof=proof,ordinary_limit=ordinary_limit,
           template_limit=template_limit,
           worker=worker,clause_worker=SOME clause_worker,
           force_worker=force_worker})

  fun prove_z3_with_work_using expected session
      {proof,template_limit,local_law,nnf} =
    run_with_work expected session
      (fn graph => fn scope => fn sources => fn preprocessing =>
        Z3_GraphProofReplay.check_proof_with_preprocessed_sources_with_work_using
          expected graph scope
          {sources=sources,preprocessing=preprocessing,proof=proof,
           template_limit=template_limit,local_law=local_law,nnf=nnf})

  (* Genuine SAME-Work discovery only. Policy replay engines are a separate
     migration boundary; the old finite prove functions are not reused. *)
  val discover_with_policy=W.discover_with_policy

  (* A private sum chooses only these two real checked engines. No public
     callback can supply a theorem or replace the selected programme. *)
  datatype policy_packet=
      PolicyCpc of CPC_ProofParser.graph_proof SmtLib_GraphProof.packet
    | PolicyZ3 of Z3_GraphProofParser.proof SmtLib_GraphProof.packet

  fun prove_policy_packet expected native session
      {packet,profiles,check_type,ordinal}=
    complete session (fn () =>
      let val preprocessing = W.preprocessing session
      in case packet of
          PolicyCpc actual =>
            CPC_PolicyGraphProofReplay.prove_with_policy expected native
              {packet=actual,preprocessing=preprocessing,
               profiles=profiles,check_type=check_type,ordinal=ordinal}
        | PolicyZ3 actual =>
            Z3_PolicyGraphProofReplay.prove_with_policy expected native
              {packet=actual,preprocessing=preprocessing,
               profiles=profiles,check_type=check_type,ordinal=ordinal}
      end)
    handle primary => (Work.close expected;raise primary)

  fun prove_cpc_with_policy expected native session
      {packet,profiles,check_type,ordinal}=
    prove_policy_packet expected native session
      {packet=PolicyCpc packet,profiles=profiles,
       check_type=check_type,ordinal=ordinal}
  fun prove_z3_with_policy expected native session
      {packet,profiles,check_type,ordinal}=
    prove_policy_packet expected native session
      {packet=PolicyZ3 packet,profiles=profiles,
       check_type=check_type,ordinal=ordinal}
end
