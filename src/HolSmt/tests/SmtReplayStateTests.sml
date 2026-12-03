(* Completed receipts retain immutable proof inputs, not optional syntax
   caches. Weak keys observe reclamation only; they never supply proof data.
   As in CPC_ProofParser's weak command-spine adapter, Poly/ML's ref-only
   Weak interface requires a representation cast. Never dereference it. *)
structure SmtReplayStateTests =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure P = SmtReplayProof
  structure Scope = SmtReplayOwnedScopeReceipt

  fun require text yes = if yes then () else raise Fail text
  fun weak term = Weak.weak (SOME (RunCall.unsafeCast term : unit ref))
  fun alive keys = List.length (List.filter (fn key =>
    Option.isSome (!key)) keys)

  structure RP = SmtReplayResourcePolicy
  structure NC = SmtReplayNativeContract
  val policy:RP.semantic_policy =
    {input_limit=RP.Uncapped,output_limit=RP.Uncapped,
     template_limit=RP.Uncapped}

  (* Keep old blocks and receipts live through each check. Only weak keys
     to fresh physical syntax escape populate; the canonical source map
     and immutable projection backing must survive every transfer. *)
  fun policy_retained mode =
    let
      val g=G.new () val r=G.root_scope g
      val p=Term.mk_var ("state_policy_source",Type.bool)
      val s=S.new_with_policy g r RP.Uncapped
        {goal=boolSyntax.T,assumptions=[p,p]}
      val w=W.begin_with_policy s
        {limits=policy,work_limit=RP.AtMost 1000000000}
      fun run () =
        let
          val frame=Scope.root_with_policy w
          val contract=NC.capture w
            {semantic_limits={input_limit=8192,output_limit=8192,
               template_limit=8192},import_limit=1000000,
             type_work_limit=4000000}
          val node=hd (S.assumption_nodes s)
          val prefix=S.assumption_nodes s @ [S.denied_goal_node s]
          fun step f=W.with_step w f
          fun block extras ordinal =
            let val front=
                  P.prepare_scoped_original_realization_frontier_with_policy w
                    {frame=frame,roots=[node],additional_sources=extras,
                     closed_facts=[],conversions=[]}
            in step (fn () =>
              let val tables=P.prepare_owned_realization_tables_with_policy
                    w front
                  val plan=P.prepare_native_realization_freeze_with_policy w
                    {tables=tables,contract=contract,profiles=[],
                     ordinal=ordinal,check_type=fn _ => ()}
              in P.freeze_owned_realization_tables_with_policy w plan end)
            end
          fun populate b =
            let val name=step (fn () => P.name b node)
                fun loop 0 keys=keys
                  | loop n keys=
                    let val key=step (fn () =>
                          let val term=boolSyntax.mk_eq (name,name)
                              val _=P.compact_profile_with_policy w b term
                          in weak term end)
                    in loop (n-1) (key::keys) end
            in loop 256 [] end
          fun source b index=step (fn () => P.source b index)
          fun exact target receipt =
            let val proof=P.policy_source_realization_theorem_for w receipt
                val allowed=List.map (G.representative g) prefix
            in require "policy receipt changed endpoint/Hyp/tags"
              (Portable.pointer_eq (Thm.concl proof,G.representative g target)
               andalso List.all (fn original => List.exists (fn hyp =>
                 Portable.pointer_eq (hyp,original)) (Thm.hyp proof)) allowed
               andalso List.all (fn hyp => List.exists (fn original =>
                 Portable.pointer_eq (hyp,original)) allowed) (Thm.hyp proof)
               andalso null (Tag.axioms_of (Thm.tag proof)) andalso
               List.all (fn tag => tag="DISK_THM")
                 (#1 (Tag.dest_tag (Thm.tag proof)))) end
          fun realize b target edge =
            let val receipt=step (fn () =>
                  P.execute_realization_with_policy w
                    (P.prepare_realization_with_policy w b target edge))
                val _=exact target receipt
            in receipt end
          val old=block [] 0
          val keys=populate old
          val kept_blocks=[old]
          val all_keys=keys
          val _=PolyML.fullGC ()
          val _=require "policy fixture lost active cached syntax"
            (alive all_keys=length all_keys)
          val receipt=case mode of
              "single" => SOME (node,realize old node (source old 0))
            | _ =>
                (step (fn () => P.retire_policy_block_for w old);NONE)
          val _=PolyML.fullGC ()
          val remaining=alive all_keys
          val _=print ("TASK51_POLICY mode=" ^ mode ^ " held=" ^
            Int.toString (length all_keys) ^ " remaining=" ^
            Int.toString remaining ^ "\n")
          val _=require "retired policy block retained optional profile syntax"
            (remaining=0)
          val _=case receipt of NONE => () | SOME (target,saved) =>
            exact target saved
          (* Keep the old blocks strongly live until after the GC check. *)
          val _=List.app (fn b => ignore (step (fn () => P.name b node)))
            kept_blocks
        in () end
      val outcome=Exn.capture run ()
      val _=W.close w val _=G.close_scope g r
    in Exn.release outcome end

  fun run () =
    List.app (fn mode =>
      (testutils.tprint ("Policy profile release: " ^ mode);
       policy_retained mode;testutils.OK ()))
      ["single","revoke"]
end
