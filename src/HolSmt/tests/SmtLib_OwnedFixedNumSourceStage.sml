(* One original Source/Work; fixed numeric PURE context, never Source simp. *)
structure SmtLib_OwnedFixedNumSourceStage :>
    SmtLib_OwnedFixedNumSourceStage =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure Scope = SmtReplayOwnedScopeReceipt
  structure T = SmtLib_CompactCarrierScheduler
  structure C = SmtReplayCanonGraph
  structure Core = SmtReplayOwnedLargeProofCore
  structure Raw = SmtLib_GraphNumericRewriteCatalogue
  structure Canonical = SmtLib_GraphNumericCanonical
  structure Numeric = SmtLib_FixedNumericSimple
  structure F = SmtLib_GraphSourcePortfolio
  structure GP = SmtLib_GraphPreprocess
  structure Needed = SmtLib_GraphNeededTheorems
  structure Aux = SmtLib_GraphSelectedAuxiliary
  val _ = SmtLib_FixedNumericSimple.execute_changed
  val _ = SmtLib_CompactCarrierScheduler.run_assumption_target_owned
  val _ = SmtLib_CompactCarrierScheduler.source_target_for
  val _ = SmtLib_GraphNeededTheorems.normalize_result
  val ERR = Feedback.mk_HOL_ERR "SmtLib_OwnedFixedNumSourceStage"
  fun diagnostic work label describe =
    if not ((OS.Process.getEnv "HOL4_HOLSMT_REPLAY_DIAGNOSTICS" = SOME "1")
        handle _ => false) then () else
      ((let val audit = W.audit work
        in TextIO.output (TextIO.stdErr,
          "FIXED_NUM_WORK phase=" ^ label ^ " charged=" ^
          Int.toString (#charged audit) ^ " retired=" ^
          Bool.toString (#retired audit) ^ describe () ^ "\n");
          TextIO.flushOut TextIO.stdErr end) handle _ => ())
  type row = {index:int,original:G.source}
  type saved = {node:G.node,view:G.source option,
    recipe:C.graph_conversion option}
  datatype owner = Owner of
    {work:W.portfolio,graph:G.graph,root:G.scope,sources:S.sources,
     import_limit:int,traversal:T.owner,numeric:Numeric.owner,
     rows:row list,positive:G.source,denial:G.source,denial_index:int,
     check_type:Type.hol_type -> unit,used:bool ref,memo:saved list ref,
     recording:Type.hol_type list ref option ref}
  fun close (Owner {work,traversal,...}) = (T.close traversal;W.close work)
  fun protected owner action = action () handle primary =>
    (close owner;raise primary)
  fun meta (owner as Owner {work,...}) action = protected owner (fn () =>
    W.with_step work (fn () => (W.spend work 1;action ())))
  (* [check_type], noting [ty] in the active law transcript (if any). *)
  fun noted spend recording check_type ty =
    ((case !recording of NONE => ()
      | SOME transcript => (spend ();transcript := ty:: !transcript));
     check_type ty)
  fun policy (Owner {work,check_type,recording,...}) =
    noted (fn () => W.spend work 1) recording check_type
  fun begin work {import_limit,check_type,scope_opened} =
    let val sources=W.original_sources work
        val graph=S.owning_graph sources val root=S.owning_scope sources
        val recording = ref NONE
        val checked_type = noted (fn () => W.spend work 1) recording check_type
        val _ = if import_limit>0 then () else
          raise ERR "begin" "nonpositive original discovery limit"
        val (rows,positive,denial,total) = W.with_step work (fn () =>
          let val (denial,assumptions) = case
                  S.reconciliation_sources sources of denied::rest =>
                    (denied,rest)
                | [] => raise ERR "begin" "original denial absent"
              fun rows [] index = ([],index)
                | rows (source::rest) index =
                  let val _=W.spend work 2
                      val (more,total)=rows rest (index+1)
                  in ({index=index,original=source}::more,total) end
              val (rows,total)=rows assumptions 0
          in (rows,S.goal_source sources,denial,total) end)
        val _ = diagnostic work "traversal.before" (fn () => "")
        val traversal=T.begin work
          {check_type=checked_type,scope_opened=scope_opened}
        val _ = diagnostic work "traversal.after" (fn () => "")
        val raw_owner=Raw.begin work {check_type=checked_type}
        val _ = diagnostic work "raw.begin.after" (fn () => "")
        val raw_plan=Raw.prepare raw_owner
        val _ = diagnostic work "raw.prepare.after" (fn () => "")
        val raw=Raw.execute raw_plan
        val _ = diagnostic work "raw.execute.after" (fn () => "")
        val canonical_owner=Canonical.begin work raw {check_type=checked_type}
        val _ = diagnostic work "canonical.begin.after" (fn () => "")
        val canonical_plan=Canonical.prepare canonical_owner
        val _ = diagnostic work "canonical.prepare.after" (fn () => "")
        val catalogue=Canonical.execute canonical_plan
        val _ = diagnostic work "canonical.execute.after" (fn () => "")
        val numeric=Numeric.begin work
          {catalogue=catalogue,traversal=traversal,check_type=checked_type}
        val _ = diagnostic work "numeric.begin.after" (fn () => "")
        val owner=Owner {work=work,graph=graph,root=root,sources=sources,
          import_limit=import_limit,traversal=traversal,numeric=numeric,
          rows=rows,positive=positive,denial=denial,denial_index=total,
          check_type=check_type,used=ref false,memo=ref [],
          recording=recording}
    in diagnostic work "begin.after" (fn () => "");owner
    end handle primary => (W.close work;raise primary)
  fun carrier_view (owner as Owner {graph,root,work,import_limit,...})
      (source:G.source) =
    meta owner (fn () =>
      G.partial_view graph root (G.discover_compact_shared_partial graph root
        {original= #node source,maximum=import_limit,
         scan_limit=W.work_limit work,step=fn () => W.spend work 1}))
  fun process (owner as Owner {work,graph,root,traversal,numeric,memo,...})
      goal occurrence (source:G.source) =
    let
        fun phase label = diagnostic work label (fn () =>
          " source=" ^ Int.toString (G.node_id (#node source)) ^
          " occurrence=" ^ Int.toString occurrence ^
          " positive=" ^ Bool.toString goal)
        val _ = phase "process.before"
        fun cached [] = NONE
          | cached ((held:saved)::rest) =
            (W.spend work 1;
             if #node held= #node source then SOME (#recipe held)
             else cached rest)
        val cached_result=meta owner (fn () => cached (!memo))
    in case cached_result of SOME answer =>
        (phase "process.cache.hit";answer)
      | NONE =>
        let val view=carrier_view owner source
            val _ = phase "process.discovery.after"
            val held=if goal then
              T.run_goal_target_owned traversal {view=view}
            else T.run_assumption_target_owned traversal
              {occurrence=occurrence,view=view}
            val _ = phase "process.carrier.after"
            val current=T.source_target_for held
            val plan=Numeric.prepare numeric
              {frame= #frame current,admission= #admission current}
            val _ = phase "process.numeric.prepare.after"
            val changed=Numeric.execute_changed plan
            val _ = phase "process.numeric.execute.after"
            fun observe () = W.spend work 1
            val recipe=case changed of NONE => #raw current
              | SOME result =>
                let val local_recipe=meta owner (fn () =>
                      C.graph_realized_leaf work
                        {realization=Core.realization_for
                           (Numeric.core_for result),
                         observe=observe})
                in case #raw current of NONE => SOME local_recipe
                  | SOME prefix => SOME (meta owner (fn () =>
                      (* The raw carrier prefix is an ordinary recipe;
                         only the numeric suffix has a realized receipt. *)
                      C.graph_sequence graph root
                        {first=prefix,second=local_recipe,observe=observe}))
                end
            val _=memo := {node= #node source,view=view,recipe=recipe}:: !memo
            val _ = phase "process.after"
        in recipe end
    end
  fun build_internal include_needed (owner as Owner
      {work,graph,root,sources,traversal,numeric,rows,
       positive,denial,denial_index,used,recording,...}) =
    protected owner (fn () =>
    let val _=if !used then raise ERR "build" "stage consumed or reentrant"
          else used := true
        fun original index = meta owner (fn () =>
          F.original sources index)
        fun transport fact recipe = meta owner (fn () =>
          F.transport_with_work work recipe fact)
        fun assertion ({index,original=saved}:row) =
          let val fact=original index
          in case process owner false (index+1) saved of NONE => fact
            | SOME recipe => transport fact recipe end
        val assertions=List.map assertion rows
        val _ = diagnostic work "build.assertions.after" (fn () => "")
        val goal_recipe=process owner true (~1) positive
        val _ = diagnostic work "build.positive.after" (fn () => "")
        (* Denial is a fixed constructor over the original POSITIVE node.
           No denial-first scan or doubled positive Source occurrence. *)
        val denied=original denial_index
        val (goal,negative)=case goal_recipe of NONE => (#node positive,denied)
          | SOME recipe =>
            let val wrapped=meta owner (fn () =>
                  let val head=case G.view graph (#node denial) of
                        G.Application (head,_) => head
                      | _ => raise ERR "build" "original denial shape changed"
                      fun observe () = W.spend work 1
                      val left=C.graph_identity graph root
                        {observe=observe} head
                  in C.graph_application graph root
                    {source= #node denial,left=left,right=recipe,
                     observe=observe} end)
            in (C.graph_result recipe,transport denied wrapped) end
        val portfolio=meta owner (fn () => F.validate_portfolio_with_work work
          {assumptions=assertions,goal=goal,denied=negative})
        val _ = diagnostic work "build.portfolio.after" (fn () => "")
        fun needed () =
          let val owner_needed=Needed.begin work
                {portfolio=portfolio,check_type=policy owner}
              val _ = diagnostic work "needed.begin.after" (fn () => "")
              (* This cache belongs to exactly this Stage/Needed/Numeric
                 portfolio. It holds completed proofs, never a supplied
                 theorem/normalizer or a past Work/policy credit. *)
              type saved_law = {head:Term.term,ordinal:int,original:Thm.thm,
                completed:Needed.normalized,policies:Type.hol_type list}
              val completed_laws=ref ([] : saved_law list)
              fun lookup head ordinal original = meta owner (fn () =>
                let
                  fun loop [] = NONE
                    | loop ((held:saved_law)::rest) =
                        (W.spend work 1;
                         if ordinal= #ordinal held andalso
                             Portable.pointer_eq (original,#original held)
                             andalso Term.compare (head,#head held)=EQUAL
                         then SOME held else loop rest)
                in loop (!completed_laws) end)
              fun replay (held:saved_law) =
                let
                  (* Inspect the entire retained type portfolio and debit its
                     future callback incidences before the FIRST callback.
                     No graph/proof operations of an absent replay are priced
                     as though they happened; the first proof stays genuine. *)
                  val _=meta owner (fn () =>
                    let
                      fun tywalk ty =
                        (W.spend work 1;
                         if Type.is_vartype ty then
                           W.spend work (String.size (Type.dest_vartype ty))
                         else let val {Thy,Tyop,Args}=Type.dest_thy_type ty
                                  val _=W.spend work
                                    (String.size Thy+String.size Tyop)
                                  val _=List.app (fn _ => W.spend work 1) Args
                              in List.app tywalk Args end)
                      val _=List.app tywalk (#policies held)
                      val _=List.app (fn _ => W.spend work 1)
                        (#policies held)
                    in () end)
                  val Owner {check_type,...}=owner
                  (* Every callback still runs in original order. *)
                in W.with_step work (fn () =>
                    List.app check_type (#policies held))
                end
              fun batch pending =
                let val selections=meta owner (fn () =>
                      Needed.pending_selections pending)
                    fun normalize (selected:
                        {selection:SmtLib_GraphNumericStock.selection,
                         ordinal:int}) =
                      let
                        val selection= #selection selected
                        val law_ordinal= #ordinal selected
                        fun phase label = diagnostic work label (fn () =>
                          " ordinal=" ^ Int.toString law_ordinal)
                        val _ = phase "needed.law.before"
                        val (head,original)=meta owner (fn () =>
                          let
                            val data=
                              SmtLib_GraphNumericStock.selection_data selection
                            fun chosen [] _ = raise ERR "needed"
                                  "selected law ordinal absent"
                              | chosen (th::rest) n =
                                  (W.spend work 1;if n=0 then th
                                   else chosen rest (n-1))
                            val _=if law_ordinal>=0 then () else
                              raise ERR "needed" "negative law ordinal"
                          in (#head data,chosen (#laws data) law_ordinal) end)
                      in case lookup head law_ordinal original of
                          SOME held =>
                            let
                              val _ = phase "needed.law.cache.hit"
                              val _=replay held
                              val _ = phase "needed.law.after"
                            in #completed held end
                        | NONE =>
                          let
                            val transcript=meta owner (fn () =>
                              let val _=W.spend work 1 val saved=ref []
                                  val _=if Option.isSome (!recording) then
                                    raise ERR "needed" "nested law recording"
                                    else recording := SOME saved
                              in saved end)
                            val law=Aux.execute (Aux.prepare (Aux.begin work
                              {selection=selection,ordinal=law_ordinal,
                               check_type=policy owner}))
                            val _ = phase "needed.law.auxiliary.after"
                            val target=T.run_aux_target_owned traversal
                              {law=law}
                            val _ = phase "needed.law.carrier.after"
                            val conversion=Numeric.normalize_aux numeric target
                            val _ = phase "needed.law.numeric.after"
                            val ordinal=T.normalization_ordinal traversal
                            val completed=Needed.normalize_result pending
                              {law=law,conversion=conversion,ordinal=ordinal}
                            val _ = phase "needed.law.result.after"
                            val policies=meta owner (fn () =>
                              (List.app (fn _ => W.spend work 1) (!transcript);
                               List.rev (!transcript)))
                            val _=recording := NONE
                            val _=meta owner (fn () =>
                              (W.spend work 1;
                               completed_laws := {head=head,
                                 ordinal=law_ordinal,original=original,
                                 completed=completed,policies=policies}
                                 :: !completed_laws))
                            val _ = phase "needed.law.after"
                          in completed end
                      end
                    val completed=List.map normalize selections
                in Needed.resume pending completed end
              fun finish (Needed.Complete result) = result
                | finish (Needed.NeedsNormalization pending) =
                    finish (batch pending)
          in finish (Needed.collect owner_needed) end
        val validation=if include_needed then needed () else
          meta owner (fn () => GP.from_portfolio portfolio)
        val _ = diagnostic work "build.validation.after" (fn () => "")
        val _ = diagnostic work "build.after" (fn () => "")
    in validation end)
  fun build owner = build_internal false owner
  fun build_needed owner = build_internal true owner
  (* A genuine Needed completion component. Source reconstruction belongs to
     the caller's owned Stage; no callback may supply a proof or normalizer. *)
  val _=SmtLib_FixedNumericSimple.normalize_aux_with_policy
  val _=SmtLib_GraphNeededTheorems.normalize_result_with_policy
  val _=SmtReplayNativeContract.for_work
  structure PolicyNeededStage=
  struct
    structure NC=SmtReplayNativeContract
    datatype owner=Owner of
      {work:W.portfolio,native:NC.contract,
       profiles:G.policy_opaque_profile list,
       traversal:T.policy_carrier_owner,numeric:Numeric.policy_owner,
       used:bool ref,check_type:Type.hol_type->unit,
       recording:Type.hol_type list ref option ref}
    type saved_law={head:Term.term,ordinal:int,original:Thm.thm,
      completed:Needed.policy_normalized,policies:Type.hol_type list}
    fun close(Owner{work,...})=W.close work
    fun protect owner action=action()handle primary=>
      (close owner;raise primary)
    fun meta(owner as Owner{work,...}) action=protect owner(fn()=>
      W.with_step work(fn()=>(W.spend_policy work 1;action())))
    fun checked(Owner{work,check_type,recording,...})=
      noted(fn()=>W.spend_policy work 1)recording check_type
    fun begin_policy work
        {native_contract,profiles,check_type,scope_opened}=
      ((let
          val recording=ref NONE
          val policy=noted(fn()=>W.spend_policy work 1)recording check_type
          (* The actual traversal/catalogue/Simple producers all capture the
             SAME callback. Their normalization callbacks are consequently
             present in the saved transcript, including carrier and beta. *)
          val traversal=T.begin_carrier_with_policy work
            {native_contract=native_contract,profiles=profiles,
             check_type=policy,scope_opened=scope_opened}
          val raw=Raw.execute_with_policy(Raw.prepare_with_policy
            (Raw.begin_with_policy work
              {native_contract=native_contract,check_type=policy}))
          val catalogue=Canonical.execute_with_policy
            (Canonical.prepare_with_policy
              (Canonical.begin_with_policy work raw{check_type=policy}))
          val numeric=Numeric.begin_with_policy work
            {catalogue=catalogue,traversal=traversal,
             native_contract=native_contract,profiles=profiles,
             check_type=policy}
        in Owner{work=work,native=native_contract,profiles=profiles,
            traversal=traversal,numeric=numeric,used=ref false,
            check_type=check_type,recording=recording}
        end)
       handle primary=>(W.close work;raise primary))
    fun traversal_for(Owner{traversal,...})=traversal
    fun numeric_for(Owner{numeric,...})=numeric
    fun finish(owner as Owner
        {work,native,profiles,traversal,numeric,used,recording,...})
        actual_portfolio=
      protect owner(fn()=>
       let
         val _=if !used then raise ERR "policy_needed_stage"
             "stage consumed or reentrant" else used:=true
         val needed=Needed.begin_with_policy work
           {portfolio=actual_portfolio,native_contract=native,
            profiles=profiles,
            check_type=checked owner}
         val completed_laws=ref([]:saved_law list)
         fun lookup head ordinal original=meta owner(fn()=>
           let fun loop []=NONE
                 | loop((held:saved_law)::rest)=
                     (W.spend_policy work 1;
                      if ordinal= #ordinal held andalso
                          Portable.pointer_eq(original,#original held)
                          andalso Term.compare(head,#head held)=EQUAL
                        then SOME held else loop rest)
           in loop(!completed_laws)end)
         fun replay(held:saved_law)=
           let
             (* Inspect and debit every retained callback incidence before
                replay's first external callback. No proof is repeated. *)
             val _=meta owner(fn()=>
               let fun tywalk ty=
                     (W.spend_policy work 1;
                      if Type.is_vartype ty then W.spend_policy work
                        (IntInf.fromInt(String.size(Type.dest_vartype ty)))
                      else let val{Thy,Tyop,Args}=Type.dest_thy_type ty
                               val _=W.spend_policy work
                                 (IntInf.fromInt(String.size Thy)+
                                  IntInf.fromInt(String.size Tyop))
                               val _=List.app
                                 (fn _=>W.spend_policy work 1)Args
                           in List.app tywalk Args end)
                   val _=List.app tywalk(#policies held)
               in List.app(fn _=>W.spend_policy work 1)(#policies held)end)
             val Owner{check_type,...}=owner
           in W.with_step work(fn()=>List.app check_type(#policies held))
           end
         fun batch pending=
           let val selections=meta owner(fn()=>
                 Needed.pending_selections_with_policy pending)
               fun normalize(selected:
                   {selection:SmtLib_GraphNumericStock.selection,
                    ordinal:int})=
                 let
                   val selection= #selection selected
                   val law_ordinal= #ordinal selected
                   val(head,original)=meta owner(fn()=>
                     let val data=
                           SmtLib_GraphNumericStock.selection_data selection
                         fun chosen [] _=raise ERR "policy_needed_stage"
                               "selected law ordinal absent"
                           | chosen(th::rest)n=
                               (W.spend_policy work 1;
                                if n=0 then th else chosen rest(n-1))
                         val _=if law_ordinal>=0 then ()else
                           raise ERR "policy_needed_stage"
                             "negative selected law ordinal"
                     in (#head data,chosen(#laws data)law_ordinal)end)
                 in case lookup head law_ordinal original of
                     SOME held=>(replay held;#completed held)
                   | NONE=>
                       let
                         val transcript=meta owner(fn()=>
                           let val _=W.spend_policy work 1 val saved=ref[]
                               val _=if Option.isSome(!recording)then
                                 raise ERR "policy_needed_stage"
                                   "nested law recording"
                                 else recording:=SOME saved
                           in saved end)
                         val law=Aux.execute_with_policy
                           (Aux.prepare_with_policy
                             (Aux.begin_with_policy work
                               {selection=selection,ordinal=law_ordinal,
                                native_contract=native,
                                check_type=checked owner}))
                         val target=T.run_carrier_aux_target_with_policy
                           traversal{law=law}
                         val conversion=Numeric.normalize_aux_with_policy
                           numeric target
                         val ordinal=
                           T.carrier_normalization_ordinal_with_policy_for
                             traversal
                         val completed=Needed.normalize_result_with_policy
                           pending{law=law,conversion=conversion,
                             ordinal=ordinal}
                         val policies=meta owner(fn()=>
                           (List.app(fn _=>W.spend_policy work 1)(!transcript);
                            List.rev(!transcript)))
                         val _=recording:=NONE
                         val _=meta owner(fn()=>
                           (W.spend_policy work 1;
                            completed_laws:={head=head,ordinal=law_ordinal,
                              original=original,completed=completed,
                              policies=policies}:: !completed_laws))
                       in completed end
                 end
               val completed=List.map normalize selections
           in Needed.resume_with_policy pending completed end
         fun loop(Needed.PolicyComplete result)=result
           | loop(Needed.PolicyNeedsNormalization pending)=
               loop(batch pending)
       in loop(Needed.collect_with_policy needed)end)
  end
  type policy_needed_owner=PolicyNeededStage.owner
  val begin_needed_with_policy=PolicyNeededStage.begin_policy
  val traversal_needed_with_policy_for=PolicyNeededStage.traversal_for
  val numeric_needed_with_policy_for=PolicyNeededStage.numeric_for
  val finish_needed_with_policy=PolicyNeededStage.finish

end
