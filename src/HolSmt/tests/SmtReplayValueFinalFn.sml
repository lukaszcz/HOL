(* Typed genuine named receiver hooks; no Source or theorem cast. *)
signature SmtReplayValueFinalInput =
sig
  type proof
  type id
  type invocation
  type requirement
  type mode
  datatype preparation=Prepared of invocation | Needs of requirement list
  val error : string -> string -> exn
  val root : SmtReplayInvocationWork.portfolio -> proof -> id
  val prepare : mode -> SmtReplayInvocationWork.portfolio ->
    SmtLib_GraphPreprocess.graph_query ->
    proof SmtLib_GraphValueProof.packet ->
    {assertions:SmtLib_GraphParserValue.value list,
     native_contract:SmtReplayNativeContract.contract,
     profiles:SmtReplayGraph.policy_opaque_profile list,
     check_type:Type.hol_type -> unit} -> preparation
  val realization_profiles : mode ->
    SmtReplayGraph.policy_opaque_profile list ->
    SmtReplayGraph.policy_opaque_profile list option
  val replay_next_with_policy : SmtReplayInvocationWork.portfolio ->
    invocation -> {id:id,node:SmtLib_GraphParserValue.value} option
  val step_with_policy_for : SmtReplayInvocationWork.portfolio ->
    invocation -> id -> {block:SmtReplayOwnedValueProof.block,
      node:SmtLib_GraphParserValue.value,edge:SmtReplayOwnedValueProof.edge}
end

(* One genuine named edge -> original Sources -> exact public Goal. *)
signature SmtReplayValueFinal =
sig
  type proof
  type requirement
  type mode
  type invocation
  datatype preparation=Prepared of invocation
    | ReplayNeeds of requirement list
  datatype completion=Proved of
      {theorem:Thm.thm,
       dependencies:SmtReplayOwnedValueProof.source_lineage list}
    | RealizationNeeds of SmtReplayValueRealization.requirement list
  (* Outside an action. The packet is adopted once its contents are read.
     ReplayNeeds retains caller packet ownership. No Source is fabricated. *)
  val prepare : mode -> SmtReplayInvocationWork.portfolio ->
    SmtLib_GraphPreprocess.graph_query ->
    proof SmtLib_GraphValueProof.packet ->
    {assertions:SmtLib_GraphParserValue.value list,
     native_contract:SmtReplayNativeContract.contract,
     profiles:SmtReplayGraph.policy_opaque_profile list,
     check_type:Type.hol_type -> unit} -> preparation
  (* Outside an action. Genuine RealizationNeeds retains the
     live invocation until close. Success returns exact original Goal and
     allowed canonical Source hypotheses, then closes the packet. *)
  val finish_with_policy : SmtReplayInvocationWork.portfolio ->
    invocation -> completion
  val close : invocation -> unit
end

(* SAME owned Value edge, Source realization and exact Goal programme. *)
functor SmtReplayValueFinalUsingFn
  (structure Input:SmtReplayValueFinalInput
   structure Realization:SmtReplayValueRealization
     where type requirement=SmtReplayValueRealization.requirement) :>
    SmtReplayValueFinal
      where type proof=Input.proof
      and type requirement=Input.requirement
      and type mode=Input.mode =
struct
  structure W=SmtReplayInvocationWork
  structure G=SmtReplayGraph
  structure S=SmtReplaySource
  structure NC=SmtReplayNativeContract
  structure VP=SmtLib_GraphValueProof
  structure PV=SmtLib_GraphParserValue
  structure Value=SmtReplayOwnedValueProof
  structure Real=Realization
  structure Goal=SmtReplayGoalClose
  structure N=SmtReplayNamedContext
  type proof=Input.proof
  type requirement=Input.requirement
  type mode=Input.mode
  val ERR=Input.error
  datatype invocation=Invocation of
    {packet:Input.proof VP.packet,
     receiver:Input.invocation,contract:NC.contract,
     graph:G.graph,scope:G.scope,sources:S.sources,
     root:Input.id,profiles:G.policy_opaque_profile list,
     realization_profiles:G.policy_opaque_profile list option,
     check_type:Type.hol_type -> unit}
  datatype preparation=Prepared of invocation
    | ReplayNeeds of Input.requirement list
  datatype completion=Proved of
      {theorem:Thm.thm,dependencies:Value.source_lineage list}
    | RealizationNeeds of Real.requirement list
  (* Passive opt-in snapshots only. Never toggle counters, activate a
     held owner or replace the proof operation's primary exception. *)
  fun native_phase expected label=
    ((if OS.Process.getEnv "HOL4_HOLSMT_REPLAY_DIAGNOSTICS"<>SOME "1"
      then ()else
      let val counts=Count.thm_count()
          val audit=W.audit_policy expected
      in TextIO.output(TextIO.stdErr,
        "VALUE_FINAL_NATIVE phase=" ^ label ^
        " charged=" ^ IntInf.toString(#charged audit) ^
        " ABS=" ^ Int.toString(#ABS counts) ^
        " AP_TERM=" ^ Int.toString(#AP_TERM counts) ^
        " AP_THM=" ^ Int.toString(#AP_THM counts) ^
        " MK_COMB=" ^ Int.toString(#MK_COMB counts) ^
        " ASSUME=" ^ Int.toString(#ASSUME counts) ^
        " INST=" ^ Int.toString(#INST counts) ^ "\n");
        TextIO.flushOut TextIO.stdErr
      end)handle _=>())
  fun close(Invocation{packet,...})=VP.close packet
  fun protect expected owner action=action()handle primary=>
    (ignore(Exn.capture close owner);W.close expected;raise primary)
  fun prepare mode expected query packet
      {assertions,native_contract,profiles,check_type}=
    let
      (* Cleanup closes the packet only once its contents were read. *)
      val adopted=ref false
      fun run()=
        let
          val sources=W.original_sources expected
          val graph=S.owning_graph sources
          val scope=S.owning_scope sources
          val root=W.with_step expected(fn()=>
            let val data=VP.contents packet
                val _=W.spend_policy expected 1
                val _=adopted:=true
            in Input.root expected(#proof data)end)
          val prepared=Input.prepare mode expected query packet
            {assertions=assertions,native_contract=native_contract,
             profiles=profiles,check_type=check_type}
        in case prepared of Input.Needs needs=>
                ReplayNeeds needs
          | Input.Prepared receiver=>
              Prepared(Invocation
                {packet=packet,
                 receiver=receiver,contract=native_contract,
                 graph=graph,scope=scope,sources=sources,
                 root=root,profiles=profiles,check_type=check_type,
                 realization_profiles=Input.realization_profiles
                   mode profiles})
        end
    in run()handle primary=>
      (if !adopted then ignore(Exn.capture VP.close packet)else ();
       W.close expected;raise primary)
    end
  fun finish_with_policy expected owner=
    protect expected owner(fn()=>
      let
        val Invocation{packet,receiver,contract,graph,scope,sources,
          root,profiles,realization_profiles,check_type,...}=owner
        fun replay()=
          case Input.replay_next_with_policy expected receiver of
              NONE=>()|SOME _=>replay()
        val _=native_phase expected "finish.before-replay"
        val _=replay()
        val _=native_phase expected "finish.after-replay"
        val final=Input.step_with_policy_for expected receiver root
        val input=W.with_step expected(fn()=>
          let val data=VP.contents packet
              val context= #context data
              val _=W.spend_policy expected 1
              val _=case PV.proof_view context
                  (PV.proof_term context (#node final))of
                  PV.ProofConstant atom=>
                    if Term.same_const atom boolSyntax.F then ()else
                      raise ERR "finish" "actual final node is not false"
                | _=>raise ERR "finish" "actual final node is not false"
          in Value.realization_input_for expected
            (#block final)(#edge final)end)
        val preparation=case realization_profiles of
            NONE=>Real.prepare expected input {check_type=check_type}
          | SOME profiles=>Real.prepare_with_profiles expected input
              {profiles=profiles,check_type=check_type}
        val _=native_phase expected "finish.after-realization-prepare"
      in case preparation of
          Real.Needs needs=>RealizationNeeds needs
        | Real.Prepared planned=>
          let
            val realized=Real.execute expected planned
            val _=native_phase expected "finish.after-realization-execute"
            (* Only this genuine sealed result enters the shared closing
               programme. There is no raw theorem or caller receipt port. *)
            val result=W.with_step expected(fn()=>
              let
                val proof=Real.contradiction_for expected realized
                val native=NC.for_work contract
                val plan=Goal.prepare
                  {work=expected,native=native,
                   sources=sources,graph=graph,scope=scope,
                   proof=proof,profiles=profiles,
                   check_type=check_type,error=ERR "source_close",
                   type_weight=fn ceiling=>N.type_weight_using
                     (W.spend_policy expected)(ERR "native")ceiling,
                   counter=Goal.type_counter
                     (fn()=>ERR "native" "unfinished Type child")}
                val _=native_phase expected "finish.after-goal-prepare"
                val theorem=Goal.execute expected plan
                val _=native_phase expected "finish.after-goal-execute"
                val dependencies=Real.source_dependencies_for
                  expected realized
                val _=W.spend_policy expected 1
              in Proved{theorem=theorem,dependencies=dependencies}end)
            val _=close owner
          in result end
      end)
end

(* Static ordinary specialization; no mode branch or per-call adapter. *)
functor SmtReplayValueFinalFn (Input:SmtReplayValueFinalInput) =
  SmtReplayValueFinalUsingFn
    (structure Input=Input
     structure Realization=SmtReplayValueRealization)
