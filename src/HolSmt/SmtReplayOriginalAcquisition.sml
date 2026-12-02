(* Concrete shared protocol slice, intentionally NONSELECTABLE.
   Metadata setup/guard tariffs and the closed acquisition producer remain
   OPEN. charge is a real SAME-counter debit, not proof/admission authority. *)
structure SmtReplayOriginalAcquisition :> SmtReplayOriginalAcquisition =
struct
  structure G = SmtReplayGraph
  structure RP = SmtReplayResourcePolicy
  structure R = ReplayRedblackPrivateWork
  val ERR = Feedback.mk_HOL_ERR "SmtReplayOriginalAcquisition"
  type native_limits = {semantic_limits:RP.semantic_policy,
    import_limit:RP.limit,type_work_limit:RP.limit}
  type request = {construction_limits:RP.graph_policy,
    semantic_limits:RP.semantic_policy,work_limit:RP.limit,
    native_limits:native_limits}
  datatype publication = Pending | Acquiring | Ready | Dead
  (* NONE is unknown unfolded geometry of an unopened opaque original,
     never a size-one classification or a finite native admission receipt. *)
  type shape = {raw:IntInf.int option,inc:IntInf.int option,
    ann:IntInf.int option,root_type:IntInf.int}
  type acquisition_portfolio =
    {originals:shape list,denied:shape,equalities:shape list,
     native_program:string list,qualified_initial_inspection:bool,
     full_tariff:bool}
  (* Only private ordered preparation constructs this owner. The G context
     is the SAME captured object, never a wrapper, caller profile, new
     meter, callback or counter. *)
  datatype ordered_ready_owner = OrderedReadyOwner of
    G.original_import_context
    | OwnedApplicationReadyOwner of
    {graph_context:G.original_import_context,
     completion:G.owned_application_completion}
  datatype ready_payload = ReadyPayload of
    {goal:G.source,assumptions:G.source list,denied:G.source,
     portfolio:acquisition_portfolio,
     allowed:Term.term list Array.array,
     ordinary:Term.term list Array.array,
     assumption_nodes:G.node list,reconciliation:G.source list,
     canonical_goal:Term.term,ordered_owner:ordered_ready_owner option}
  datatype seed = Seed of
    {graph:G.graph,root:G.scope,original:Abbrev.goal,
     request:request,charged:IntInf.int ref,publication:publication ref,
     payload:ready_payload option ref,meter:R.scope_meter,
     fixed_storage:G.fixed_storage}
  datatype work = Work of seed
  datatype source_binding = SourceBinding of {seed:seed,work:work}

  fun retire_seed (Seed {publication,...}) = publication := Dead
  fun retire_work (Work seed) = retire_seed seed
  fun fail seed operation message =
    (retire_seed seed;raise ERR operation message)
  fun positive ({construction_limits,semantic_limits,work_limit,
      native_limits}:request) =
    let val recipes = #recipe_limits construction_limits
        val native = #semantic_limits native_limits
    in List.all RP.positive
      [#import_limit construction_limits,#literal_limit construction_limits,
       #binder_limit construction_limits,#template_limit recipes,
       #index_limit recipes,#operand_limit recipes,#token_limit recipes,
       #input_limit semantic_limits,#output_limit semantic_limits,
       #template_limit semantic_limits,work_limit,#input_limit native,
       #output_limit native,#template_limit native,
       #import_limit native_limits,#type_work_limit native_limits] end

  fun new_metadata request original =
    let val _ = if positive request then () else
          raise ERR "new_metadata" "nonpositive original policy request"
        (* This preserved positive16/List.all prefix is pre-payer
           authentication, not retrospectively paid by the debit below.
           Admission control/IntInf CPU remain qualified. *)
        val initial : IntInf.int = case #work_limit request of
            RP.Uncapped => 41
          | RP.AtMost _ => 44
        val _ = if RP.allows (#work_limit request) initial then () else
          raise ERR "new_metadata" "original bootstrap Work exhausted"
        (* All named post-auth A constructor events are admitted before
           this ONE counter/meter/graph/Seed programme. No ref0 reset. *)
        val charged = ref initial
        val meter = R.new_scope_meter_with_policy
          {limit= #work_limit request,charged=charged}
        (* Additional defined capture/storage administration. Original
           41/44 remains; no fee discount or whole tariff is asserted. *)
        val _ = R.scope_meter_charge meter 4
        val _ = R.scope_meter_charge meter 4
        val {graph,root,storage} =
          G.new_original_with_fixed_storage_bootstrap_meter meter
        val _ = R.scope_meter_charge meter 4
    in Seed {graph=graph,root=root,original=original,
      request=request,charged=charged,publication=ref Pending,
      payload=ref NONE,meter=meter,fixed_storage=storage} end
  fun header_metadata (Seed {graph,root,...}) = {graph=graph,root=root}
  fun original_metadata (Seed {original,...}) = original
  fun request_metadata (Seed {request,...}) = request

  fun active (seed as Seed {publication,...}) =
    case !publication of
        Dead => fail seed "active" "original protocol retired"
      | _ => ()
  fun claim_work seed =
    (active seed;Work seed)
  fun with_action (Work seed) action =
    let val Seed {meter,...} = seed
    in
      ((active seed;
        (* Entry32 + successful tail24 are reserved ONCE before the
           callback. No new tail-admin debit follows its effects. *)
        R.scope_meter_charge meter 56;
        let val result = action ()
        in active seed;result end)
       handle primary => (retire_seed seed;raise primary))
    end
  fun charge (Work seed) amount =
    let val Seed {request,charged,...} = seed
    in
      ((active seed;
        if amount >= 0 andalso RP.allows
            (RP.remaining (#work_limit request) (!charged)) amount then
          charged := !charged+amount
        else fail seed "charge" "original cumulative allowance exhausted")
       handle primary => (retire_seed seed;raise primary))
    end
  fun remaining (Work seed) =
    let val Seed {request,charged,...} = seed
    in active seed;RP.remaining (#work_limit request) (!charged) end
  (* Private fixed-program runner, never a public meter/callback port.
     R/G bill the SAME meter, including future finish work. *)
  fun paid_plan (Work seed) program =
    let val Seed {meter,...} = seed
    in
      (active seed;program meter)
      handle primary => (retire_seed seed;raise primary)
    end
  fun plan_lookup_int work args =
    paid_plan work (fn meter => R.scope_plan_lookup_int meter args)
  fun plan_lookup_string work args =
    paid_plan work (fn meter => R.scope_plan_lookup_string meter args)
  fun plan_insert_int work args =
    paid_plan work (fn meter => R.scope_plan_insert_int meter args)
  fun plan_insert_string work args =
    paid_plan work (fn meter => R.scope_plan_insert_string meter args)
  fun plan_insert_int_batch work args =
    paid_plan work (fn meter => R.scope_plan_insert_int_batch meter args)
  fun plan_list_int_batch work batch =
    paid_plan work (fn meter => R.scope_plan_list_int_batch meter batch)
  fun plan_placeholders work graph args =
    paid_plan work (fn meter =>
      G.plan_placeholders_with_meter graph meter args)

  fun request_for_work (Work seed) = (active seed;request_metadata seed)
  fun close_seed (seed as Seed {graph,root,...}) =
    (retire_seed seed;G.close_scope graph root)
  fun audit (Work (Seed {charged,publication,...})) =
    {charged= !charged,retired=(!publication=Dead),busy=false,
     publication=case !publication of Pending => "Pending"
       | Acquiring => "Acquiring" | Ready => "Ready" | Dead => "Dead"}
  (* Isolated SAME-payer coupling partial, still NONSELECTABLE.
     Defined productive administration: action entry32 + successful
     tail24 prepaid at entry.
     These DO NOT retrospectively price failure-only retirement, pure
     audit, billing primitives/IntInf CPU or the legacy producer's OPEN
     work. Existing G/R dynamic programmes still bill the SAME original
     meter. *)
  (* The payload exists exactly when the original is published Ready. *)
  fun ready (seed as Seed {payload,meter,...}) =
    ((active seed;
      R.scope_meter_charge meter 32;
      case !payload of
          SOME held => held
        | NONE => fail seed "ready" "original acquisition is not Ready")
     handle primary => (retire_seed seed;raise primary))
  fun require_ready (Work seed) = ignore (ready seed)

  (* This NEW partial route requires actual Uncapped fields, never changes
     them to Uncapped. The original construction/import request stays exact.
     Local inspection events below debit the SAME counter before effect;
     G initialization/execution and fresh guards are NOT fully invoiced. *)
  (* Additive Pending-only native component. All old functions stay literal.
     These are conservative prospective Source-operation reservations, NOT
     observed instruction counts, exact refusal equivalence or full tariff.
     No caller Term/profile/theorem/callback enters this interface. *)
  datatype boolean_original_view = BooleanOriginalView of
    {owner:seed,original:Abbrev.goal,
     rows:(Term.term * Thm.thm) list,count:IntInf.int,
     native_work:IntInf.int}
  type boolean_original_summary =
    {original_count:IntInf.int,original_annotations:IntInf.int,
     reflexive_raw_nodes:IntInf.int,reflexive_annotations:IntInf.int,
     prospective_native_work:IntInf.int,full_tariff:bool}

  fun uncapped RP.Uncapped=true | uncapped _=false
  fun take_ready_sources (Work expected) =
    let val Seed {graph,root,...}=expected
        val ReadyPayload {goal,assumptions,denied,...}=ready expected
    in {graph=graph,root=root,goal=goal,assumptions=assumptions,
      denied=denied} end

  (* Ordinary Work guard bookkeeping debits the SAME counter. *)
  val charge_guard = charge


  (* Closed ownership/list-capture PREFIX. All original occurrences are
     retained in goal-first order; no opaque Term is assigned a size1.
     The semantic/native executor and denial producer remain absent. *)
  datatype ordered_original_context = OrderedOriginalContext of
    {original:Abbrev.goal,originals:Term.term list,count:IntInf.int,
     graph_context:G.original_import_context,
     prepared:ready_payload option ref}

  fun prepare_ordered_original_context (work as Work seed) =
    let
      val Seed {original,request,meter,fixed_storage,root,
        publication,...} = seed
      val _ = active seed
      val _ = R.scope_meter_charge meter 128
    in with_action work (fn () =>
      let
        val _ = publication := Acquiring
        val (assumptions,goal) = original
        fun collect terms acc count =
          (R.scope_meter_charge meter 16;
           case terms of [] => (acc,count)
           | item::rest =>
               (R.scope_meter_charge meter 16;
                collect rest (item::acc) (count+1)))
        fun restore terms acc =
          (R.scope_meter_charge meter 16;
           case terms of [] => acc
           | item::rest =>
               (R.scope_meter_charge meter 16;
                restore rest (item::acc)))
        val _ = R.scope_meter_charge meter 16
        val (reverse,count) = collect assumptions [goal] (1:IntInf.int)
        val originals = restore reverse []
        (* restore above yields goal followed by assumptions in their
           original order, with duplicates and exact pointers retained. *)
        val graph_context = G.begin_original_import_context
          fixed_storage root
          {limits={construction_limits= #construction_limits request,
                   semantic_limits= #semantic_limits request,
                   native_limits= #native_limits request},
           originals=originals}
        val _ = R.scope_meter_charge meter 32
        val _ = R.scope_meter_charge meter 4
        val _ = R.scope_meter_charge meter 4
      in OrderedOriginalContext {original=original,
        originals=originals,count=count,
        graph_context=graph_context,prepared=ref NONE} end)
    end handle primary => (retire_seed seed;raise primary)

  fun ordered_original_progress_for (work as Work expected)
      (OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,root,meter,...} = expected
    in with_action work (fn () =>
      let
        val _ = R.scope_meter_charge meter 64
        val progress = G.original_import_progress fixed_storage root
          (#graph_context saved)
      in {originals= #count saved,completed= #completed progress,
        usage= #usage progress,revision= #revision progress,
        denial_complete= #denial_complete progress} end)
    end handle primary => (retire_seed expected;raise primary)

  (* The binding stores the original Work, not a successor wrapper or
     replacement allowance. *)
  fun bind_pending_sources (work as Work expected) =
    let
      val Seed {meter,...} = expected
      val _ = R.scope_meter_charge meter 64
    in SourceBinding {seed=expected,work=work} end
    handle primary => (retire_seed expected;raise primary)

  (* Pure immutable header DATA is available before Ready. No graph
     getter, activation, native grant or counter is issued here. *)
  fun source_binding_header (SourceBinding {seed,...}) =
    header_metadata seed

  fun source_binding_claim_work (SourceBinding {seed,work}) =
    with_action work (fn () =>
      let val Seed {meter,...} = seed
      in R.scope_meter_charge meter 32;work end)

  (* Failure-only retirement, usable after Work exhaustion. It cannot
     renew a Source or create a counter/native entitlement. *)
  fun source_binding_refuse_legacy (SourceBinding {seed,...}) =
    (retire_seed seed;
     raise Feedback.mk_HOL_ERR "SmtReplaySource" "claim_invocation_work"
       "original acquisition requires coupled Work")

  fun source_binding_sources (SourceBinding {seed,...}) =
    (
    let
      val ReadyPayload {goal,assumptions,denied,...} = ready seed
      val Seed {graph,root,meter,...} = seed
      val _ = R.scope_meter_charge meter 16
    in {graph=graph,root=root,goal=goal,assumptions=assumptions,
        denied=denied} end

     handle R.Limit => (retire_seed seed;raise R.Limit))

  fun source_binding_assumption_nodes (SourceBinding {seed,...}) =
    (
    let val ReadyPayload {assumption_nodes,...} = ready seed
        val Seed {meter,...} = seed
        val _ = R.scope_meter_charge meter 16
    in assumption_nodes end
     handle R.Limit => (retire_seed seed;raise R.Limit))

  fun source_binding_reconciliation (SourceBinding {seed,...}) =
    (
    let val ReadyPayload {reconciliation,...} = ready seed
        val Seed {meter,...} = seed
        val _ = R.scope_meter_charge meter 16
    in reconciliation end
     handle R.Limit => (retire_seed seed;raise R.Limit))

  fun source_binding_canonical_goal (SourceBinding {seed,...}) =
    (
    let val ReadyPayload {canonical_goal,...} = ready seed
        val Seed {meter,...} = seed
        val _ = R.scope_meter_charge meter 16
    in canonical_goal end
     handle R.Limit => (retire_seed seed;raise R.Limit))

  fun source_binding_original (SourceBinding {seed,...}) =
    (
    (active seed;
     let val Seed {meter,...} = seed
     in R.scope_meter_charge meter 16;original_metadata seed end)
     handle R.Limit => (retire_seed seed;raise R.Limit))

  fun source_binding_require_ready (SourceBinding {seed,...}) =
    ignore (ready seed)

  (* No arbitrary Term hash/traversal is needed for a raw theorem Hyp.
     Canonical representatives are fetched by genuine paid graph lookup;
     pointer membership has exactly the old private-array predicate. *)
  fun paid_source_hypotheses (seed as Seed {graph,meter,...}) nodes theorem =
    let
      val _ = R.scope_meter_charge meter 32
      val hypset = Thm.hypset theorem
      val count = IntInf.fromInt(HOLset.numItems hypset)
      (* Protected set's cached count, never a caller cardinality/quote.
         No comparator or native Term walk occurs in listItems. *)
      val _ = R.scope_meter_charge meter (256+256*count)
      val hypotheses = HOLset.listItems hypset
      fun member term held =
        (R.scope_meter_charge meter 16;
         case held of [] => false
         | node::rest =>
             (R.scope_meter_charge meter 32;
              if Portable.pointer_eq(term,
                  G.representative_with_meter graph node meter) then true
              else member term rest))
      fun all rows =
        (R.scope_meter_charge meter 16;
         case rows of [] => true
         | term::rest =>
             (R.scope_meter_charge meter 16;active seed;
              member term nodes andalso all rest))
    in all hypotheses end

  (* Only fixed private literals enter the expected side. Reject length
     before byte comparison: unknown names cannot trigger unbounded work. *)
  fun paid_fixed_string meter expected candidate =
    let
      val _ = R.scope_meter_charge meter 16
      val size = String.size expected
      val _ = if size<=8 then () else
        raise ERR "paid_fixed_string" "nonfixed private literal"
      fun bytes index =
        (R.scope_meter_charge meter 8;
         if index=size then true else
           (R.scope_meter_charge meter 8;
            String.sub(candidate,index)=String.sub(expected,index)
            andalso bytes(index+1)))
    in if String.size candidate=size then bytes 0 else false end

  fun paid_source_tags (Seed {meter,...}) theorem =
    let
      val _ = R.scope_meter_charge meter 32
      val tag = Thm.tag theorem
      (* Tag.dest_tag maps Nonce.dest over ALL axioms. Refuse a nonempty
         axiom head first; only its genuine empty case may be unpacked. *)
    in case Tag.axioms_of tag of _::_ => false
      | [] =>
        let
          val _ = R.scope_meter_charge meter 32
          val (oracles,_) = Tag.dest_tag tag
          fun all names =
            (R.scope_meter_charge meter 16;
             case names of [] => true
             | name::rest =>
                 (R.scope_meter_charge meter 16;
                  paid_fixed_string meter "DISK_THM" name andalso all rest))
        in all oracles end
    end

  fun paid_false_conclusion (Seed {meter,...}) conclusion =
    let
      val _ = R.scope_meter_charge meter 128
    in Portable.pointer_eq(conclusion,boolSyntax.F) orelse
      (Term.is_const conclusion andalso
       let
         val {Name=id,...} = Term.dest_thy_constid conclusion
         val {Thy,Name} = KernelSig.name_of_id id
         (* Both selected same_const implementations compare the complete
            immutable KernelSig id. Bound BOTH name fields before that
            structural equality; retain the actual identity predicate. *)
       in paid_fixed_string meter "bool" Thy andalso
          paid_fixed_string meter "F" Name andalso
          Term.same_const conclusion boolSyntax.F end)
    end

  (* Legacy Ready currently originates only in its exact uncapped route.
     These paid metadata programmes do not upgrade arbitrary raw proofs
     into finite native/type admission or a complete producer tariff. *)
  fun source_binding_check_goal (SourceBinding {seed,...}) theorem =
    ((let
      val ReadyPayload {goal,assumption_nodes,...} = ready seed
      val Seed {meter,...} = seed
      val _ = R.scope_meter_charge meter 32
      val err = Feedback.mk_HOL_ERR "SmtReplaySource" "check_goal"
      val _ = if Portable.pointer_eq(Thm.concl theorem,#original goal)
        then () else raise err "source conclusion was not retained exactly"
      val _ = if paid_source_hypotheses seed assumption_nodes theorem
        then () else raise err "hypothesis is not a retained permitted source"
      val _ = if paid_source_tags seed theorem then () else
        raise err "unexpected replay tags"
    in active seed end)
    handle R.Limit => (retire_seed seed;raise R.Limit))

  fun source_binding_check_contradiction
      (SourceBinding {seed,...}) theorem =
    ((let
      val ReadyPayload {denied,assumption_nodes,...} = ready seed
      val Seed {meter,...} = seed
      val _ = R.scope_meter_charge meter 32
      val err = Feedback.mk_HOL_ERR "SmtReplaySource" "check_contradiction"
      val conclusion = Thm.concl theorem
      val _ = if paid_false_conclusion seed conclusion then () else
        raise err "replay did not prove F"
      val _ = R.scope_meter_charge meter 16
      val nodes = #node denied::assumption_nodes
      val _ = if paid_source_hypotheses seed nodes theorem then () else
        raise err "hypothesis is not a retained permitted source"
      val _ = if paid_source_tags seed theorem then () else
        raise err "unexpected replay tags"
    in active seed end)
    handle R.Limit => (retire_seed seed;raise R.Limit))

  (* Own captured ordered occurrence only; never a caller term or proof.
     Native/semantic failure retires SAME A and preserves its actual prefix.
     Even InputsComplete leaves Acquiring: denial and Ready remain absent. *)
  fun advance_ordered_boolean_original (work as Work expected)
      (OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,root,meter,...} = expected
    in with_action work (fn () =>
      (R.scope_meter_charge meter 64;
       G.advance_original_boolean_leaf fixed_storage root
         (#graph_context saved)))
    end handle primary => (retire_seed expected;raise primary)

  fun complete_ordered_boolean_denial (work as Work expected)
      (OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,root,meter,...} = expected
    in with_action work (fn () =>
      (R.scope_meter_charge meter 64;
       G.complete_original_boolean_denial fixed_storage root
         (#graph_context saved)))
    end handle primary => (retire_seed expected;raise primary)

  (* Paid private preparation PREFIX. This never publishes Ready. The
     cached Sources originate only in the closed SAME-context G port. *)
  fun prepare_ordered_original_sources (work as Work expected)
      (OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,graph,root,meter,...} = expected
    in with_action work (fn () =>
      let
        val _ = R.scope_meter_charge meter 128
        val data = G.classified_original_source_preparation_data fixed_storage
          root
          (#graph_context saved)
        (* Each actual fixed-size array is fully admitted BEFORE allocation.
           These are defined structural fees, not unbounded native quotes. *)
        val _ = R.scope_meter_charge meter 4109
        val ordinary : Term.term list Array.array = Array.array(4093,[])
        val _ = R.scope_meter_charge meter 4109
        val allowed : Term.term list Array.array = Array.array(4093,[])
        fun put table (canonical:Term.term,bucket) =
          (R.scope_meter_charge meter 32;
           Array.update(table,bucket,canonical::Array.sub(table,bucket)))
        fun reverse rows acc =
          (R.scope_meter_charge meter 16;
           case rows of [] => acc
           | item::rest => (R.scope_meter_charge meter 16;
               reverse rest (item::acc)))
        (* Shapes follow the exact constructor-owned programme, not a
           generic proof validation or the looser admitted quota bounds. *)
        fun atomic_shape () : shape =
          (R.scope_meter_charge meter 16;
           {raw=SOME 1,inc=SOME 1,ann=SOME 1,root_type=1})
        fun equality_shape () : shape =
          (R.scope_meter_charge meter 16;
           {raw=SOME 5,inc=SOME 5,ann=SOME 11,root_type=1})
        val _ = R.scope_meter_charge meter 32
        val (goal,assumption_rows) = case #originals data of
            (source,_)::rest => (source,rest)
          | [] => fail expected "ordered_source_preparation"
            "missing original goal"
        val (denied,denied_bucket) = #denied data
        fun assumptions rows sources nodes shapes equalities =
          (R.scope_meter_charge meter 32;
           case rows of [] =>
             (sources,nodes,shapes,equalities)
           | (source:G.source,bucket)::rest =>
               let
                 val _ = R.scope_meter_charge meter 64
                 (* Exactly one paid canonical lookup per assumption row;
                    reuse it for both membership tables. *)
                 val _ = R.scope_meter_charge meter 32
                 val canonical = G.representative_with_meter graph
                   (#node source) meter
                 val _ = put ordinary (canonical,bucket)
                 val _ = put allowed (canonical,bucket)
                 val shape = atomic_shape ()
                 val equality = equality_shape ()
               in assumptions rest (source::sources) (#node source::nodes)
                 (shape::shapes) (equality::equalities) end)
        val (rev_sources,rev_nodes,rev_shapes,rev_equalities) =
          assumptions assumption_rows [] [] [] []
        val sources = reverse rev_sources []
        val nodes = reverse rev_nodes []
        val shapes = reverse rev_shapes []
        val _ = put allowed (#original denied,denied_bucket)
        val goal_shape = case #application data of NONE => atomic_shape ()
          | SOME _ => (R.scope_meter_charge meter 16;
              {raw=SOME 3,inc=SOME 3,ann=SOME 5,root_type=1})
        val goal_equality = case #application data of NONE => equality_shape ()
          | SOME _ => (R.scope_meter_charge meter 16;
              {raw=SOME 9,inc=SOME 9,ann=SOME 19,root_type=1})
        val _ = R.scope_meter_charge meter 128
        val denial_shape : shape = case #application data of
            NONE => {raw=SOME 3,inc=SOME 3,ann=SOME 5,root_type=1}
          | SOME _ => {raw=SOME 5,inc=SOME 5,ann=SOME 9,root_type=1}
        val denial_equality : shape = case #application data of
            NONE => {raw=SOME 9,inc=SOME 9,ann=SOME 19,root_type=1}
          | SOME _ => {raw=SOME 13,inc=SOME 13,ann=SOME 27,root_type=1}
        val portfolio : acquisition_portfolio =
          {originals=goal_shape::shapes,denied=denial_shape,
           equalities=goal_equality::reverse (denial_equality::rev_equalities)
             [],
           native_program=(case #application data of NONE =>
  ["closed ordered atomic REFL/assumption ALPHA and constructor-owned denial"]
            | SOME _ =>
              ["owned typed-child MK_COMB/ALPHA/TRANS and App denial"]),
           qualified_initial_inspection=true,full_tariff=false}
        (* New private owner record/Some and ref/field holds are paid now;
           allocate no new counter. *)
        val _ = R.scope_meter_charge meter 16
        val result = ReadyPayload
          {goal=goal,assumptions=sources,denied=denied,portfolio=portfolio,
           allowed=allowed,
           ordinary=ordinary,assumption_nodes=nodes,
           reconciliation=denied::sources,canonical_goal= #original goal,
           ordered_owner=SOME (case #application data of
               NONE => OrderedReadyOwner (#graph_context saved)
             | SOME completion =>
                 (R.scope_meter_charge meter 8;
                  OwnedApplicationReadyOwner
                    {graph_context= #graph_context saved,
                     completion=completion}))}
        (* Publication remains Acquiring. No Source/array/Ready extraction
           or setter is exported; failed postclosure retires this same A. *)
        val _ = #prepared saved := SOME result
      in () end)
    end handle primary => (retire_seed expected;raise primary)

  fun ordered_source_preparation_for (work as Work expected)
      (OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,root,meter,...} = expected
    in with_action work (fn () =>
      let
        val _ = R.scope_meter_charge meter 64
        val progress = G.original_import_progress fixed_storage root
          (#graph_context saved)
      in {originals= #count saved,ordinary_occurrences= #count saved-1,
        allowed_occurrences= #count saved,revision= #revision progress,
        prepared=true,full_tariff=false} end)
    end handle primary => (retire_seed expected;raise primary)

  (* Private prospective publication gate. The only exported wrapper
     returns unit. No Ready store or public payload/Source setter exists. *)
  fun ordered_prepared_publication_candidate (work as Work expected)
      (OrderedOriginalContext saved) =
    let
      val Seed {meter,...} = expected
    in with_action work (fn () =>
      (R.scope_meter_charge meter 128;
       case !(#prepared saved) of SOME payload => payload
       | NONE => fail expected "ordered_prepared_validation"
           "Sources not prepared"))
    end handle primary => (retire_seed expected;raise primary)

  (* Genuine closed proof operation on the SAME prepared owner, before
     or after publication. No quota renewal. Both public I finalisation
     and Ready Source closure use this exact captured G context. *)
  fun finalise_ordered_owner_inside (Work expected)
      (OrderedReadyOwner graph_context) raw_false =
    (let
      val Seed {meter,fixed_storage,root,...} = expected
      val _ = R.scope_meter_charge meter 128
      val _ = R.scope_meter_charge meter 32
    in G.finalise_original_boolean_goal fixed_storage root graph_context
        raw_false end
    handle primary => (retire_seed expected;raise primary))
    | finalise_ordered_owner_inside (Work expected)
        (OwnedApplicationReadyOwner saved) raw_false =
      let
        val Seed {meter,fixed_storage,root,...} = expected
        val _ = R.scope_meter_charge meter 128
        val _ = R.scope_meter_charge meter 32
      in G.finalise_owned_application_goal fixed_storage root
          (#graph_context saved) (#completion saved) raw_false end
      handle primary => (retire_seed expected;raise primary)

  fun finalise_ordered_boolean_goal (work as Work expected) context
      raw_false =
    let
      val Seed {meter,...} = expected
      val candidate = ordered_prepared_publication_candidate work context
    in with_action work (fn () =>
      let
        val _ = R.scope_meter_charge meter 32
        val ReadyPayload {ordered_owner,...} = candidate
        val owner = case ordered_owner of SOME owner => owner
          | NONE => fail expected "ordered_boolean_finalise"
              "missing ordered completion owner"
      in finalise_ordered_owner_inside work owner raw_false end)
    end handle primary => (retire_seed expected;raise primary)

  (* Authentic G Profile2 keeps these four geometry fields as monotone
     occurrence telemetry. Its closed producer checked every native call's
     actual per-payload capacities already; publication is no native call.
     Other eleven gates keep their current cumulative units unchanged. *)
  fun ordered_usage_admitted (request:request)
      (used:G.original_import_usage) =
    let
      val construction = #construction_limits request
      val recipes = #recipe_limits construction
      val semantic = #semantic_limits request
      val native = #native_limits request
      val ns = #semantic_limits native
      val allows = RP.allows
    in allows (#import_limit construction) (#construction_import used)
      andalso allows (#literal_limit construction) (#construction_literal used)
      andalso allows (#binder_limit construction) (#construction_binder used)
      andalso allows (#template_limit recipes) (#recipe_template used)
      andalso allows (#index_limit recipes) (#recipe_index used)
      andalso allows (#operand_limit recipes) (#recipe_operand used)
      andalso allows (#token_limit recipes) (#recipe_token used)
      andalso (#semantic_input used>=0)
      andalso (#semantic_output used>=0)
      andalso allows (#template_limit semantic) (#semantic_template used)
      andalso (#native_input used>=0)
      andalso (#native_output used>=0)
      andalso allows (#template_limit ns) (#native_template used)
      andalso allows (#import_limit native) (#native_import used)
      andalso allows (#type_work_limit native) (#type_work used) end

  (* Genuine closed producer publication. The complete immutable payload
     was privately built before this call; SAME Work/Source/counters stay.
     No arbitrary Ready setter or caller completion flag is exposed. *)
  fun complete_ordered_original_acquisition (work as Work expected)
      (context as OrderedOriginalContext saved) =
    let
      val Seed {meter,...} = expected
      val result = ordered_prepared_publication_candidate work context
    in with_action work (fn () =>
      let
        val _ = R.scope_meter_charge meter 128
        val Seed {publication,payload,fixed_storage,root,request,...}=expected
        (* Eleven cumulative gates plus four nonnegative occurrence
           telemetry checks; actual per-payload native admission remains G.
           All precede the private stores. *)
        val _ = R.scope_meter_charge meter 256
        val _ = R.scope_meter_charge meter 64
        val progress = G.original_import_progress fixed_storage root
          (#graph_context saved)
        val _ = if ordered_usage_admitted request (#usage progress) then ()
          else fail expected "ordered_acquisition"
            "captured cumulative original policy exhausted"
        (* No callback or native/semantic effect between closure and these
           two private stores. Tail failure retires SAME seed/no rollback. *)
        val _ = payload := SOME result
        val _ = publication := Ready
      in () end)
    end handle primary => (retire_seed expected;raise primary)

  (* Ready OriginalSources native closure shares the exact private
     finaliser of the ordered owner. *)
  fun source_binding_close_contradiction
      (binding as SourceBinding {seed,work,...}) theorem =
    let
      val payload = ready seed
      val Seed {meter,...} = seed
      val _ = R.scope_meter_charge meter 32
      val ReadyPayload {ordered_owner,...} = payload
    in case ordered_owner of SOME owner =>
        (let val result=finalise_ordered_owner_inside work owner theorem
             val _=source_binding_check_goal binding result
         in result end handle primary => (retire_seed seed;raise primary))
      | NONE =>
        (* Literal legacy native semantics: this payload can only be made
           by the existing all-Uncapped producer. No finite path adopts it. *)
        let
          val _=source_binding_check_contradiction binding theorem
          val canonical=Thm.CCONTR
            (source_binding_canonical_goal binding) theorem
          val bridge= #bridge (#goal (source_binding_sources binding))
          val result=Thm.EQ_MP (Thm.SYM bridge) canonical
          val _=source_binding_check_goal binding result
        in result end
    end handle R.Limit => (retire_seed seed;raise R.Limit)


  (* This prepares a typed child, not a non-Bool hypothesis. It retains
     exact SAME Work/context and exposes no native Source or graph ID. *)
  fun prepare_ordered_function_child (work as Work expected)
      (OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,root,meter,...} = expected
    in with_action work (fn () =>
      (R.scope_meter_charge meter 64;
       G.prepare_original_function_child fixed_storage root
         (#graph_context saved)))
    end handle primary => (retire_seed expected;raise primary)
  datatype owned_application_metadata = OwnedApplicationMetadata of
    {seed:seed,birth:G.owned_application_birth}

  (* One payer and one graph are born here. The native constructor executes
     before original Seed publication; no old Seed/Work is relabelled. *)
  fun new_owned_boolean_application_metadata request children =
    let
      val _ = if positive request then () else
        raise ERR "new_owned_application" "nonpositive original policy request"
      val initial : IntInf.int = case #work_limit request of
          RP.Uncapped => 41 | RP.AtMost _ => 44
      val _ = if RP.allows (#work_limit request) initial then () else
        raise ERR "new_owned_application" "original bootstrap Work exhausted"
      val charged = ref initial
      val meter = R.new_scope_meter_with_policy
        {limit= #work_limit request,charged=charged}
      val _ = R.scope_meter_charge meter 4
      val _ = R.scope_meter_charge meter 4
      val _ = R.scope_meter_charge meter 128
      val {function,argument} = children
      val {graph,root,storage,original,birth} =
        G.new_owned_boolean_application_with_bootstrap_meter meter
          {function=function,argument=argument,
           limits={construction_limits= #construction_limits request,
             semantic_limits= #semantic_limits request,
             native_limits= #native_limits request}}
      val _ = R.scope_meter_charge meter 36
      val seed = Seed {graph=graph,root=root,
        original=([],original),request=request,charged=charged,
        publication=ref Pending,payload=ref NONE,meter=meter,
        fixed_storage=storage}
      val owned = OwnedApplicationMetadata {seed=seed,birth=birth}
    in (seed,owned) end

  fun prepare_owned_application_context (work as Work expected)
      (OwnedApplicationMetadata retained) =
    let
      val Seed {original,meter,fixed_storage,root,publication,...} =
        expected
    in with_action work (fn () =>
      let
        val _ = R.scope_meter_charge meter 128
        val graph_context = G.begin_owned_application_import_context
          fixed_storage root (#birth retained)
        val _ = R.scope_meter_charge meter 64
        val originals = [#2 original]
        val _ = R.scope_meter_charge meter 40
        val context = OrderedOriginalContext
          {original=original,
           originals=originals,count=1,graph_context=graph_context,
           prepared=ref NONE}
        val _ = publication := Acquiring
      in context end)
    end handle primary => (retire_seed expected;raise primary)

  fun prepare_owned_application_children (work as Work expected)
      (OwnedApplicationMetadata retained) (OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,root,meter,...} = expected
    in with_action work (fn () =>
      (R.scope_meter_charge meter 96;
       G.prepare_owned_application_children fixed_storage root
         (#graph_context saved) (#birth retained)))
    end handle primary => (retire_seed expected;raise primary)

  (* Actual private App Source issuance. The atomic-only denial consumer
     is deliberately not fed a larger goal under its old native bound. *)
  fun complete_owned_application_source (work as Work expected)
      (OwnedApplicationMetadata retained) (OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,root,meter,...} = expected
    in with_action work (fn () =>
      (R.scope_meter_charge meter 128;
       G.complete_owned_application_source fixed_storage root
         (#graph_context saved) (#birth retained)))
    end handle primary => (retire_seed expected;raise primary)

  (* The birth and context, never caller terms/proofs, select this exact
     App-aware occurrence+denial programme. Old atomic bounds stay fenced. *)
  fun complete_owned_application_denial (work as Work expected)
      (OwnedApplicationMetadata retained) (OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,root,meter,...} = expected
    in with_action work (fn () =>
      (R.scope_meter_charge meter 128;
       G.complete_owned_application_denial fixed_storage root
         (#graph_context saved) (#birth retained)))
    end handle primary => (retire_seed expected;raise primary)


  (* Private workspace receipts expose no Work, Source, native proof,
     array, meter or G context. *)
  datatype ordered_proof_scope = OrderedProofScope of G.original_proof_scope

  fun ordered_proof_scope_payload (Work expected) =
    let val Seed {meter,...}=expected
    in R.scope_meter_charge meter 512;ready expected end

  (* Literal retained fields, no array/list walk/copy or new result latch.
     The productive local512 above prepays this fixed record/SOME and the
     two private stores below. *)
  fun ordered_proof_scope_payload_at
      (ReadyPayload {goal,assumptions,denied,portfolio,allowed,
        ordinary,assumption_nodes,reconciliation,canonical_goal,
        ordered_owner}) plan =
    let
      (* Only the closed actual scope plan can advance the opaque App
         token. Its one-use suffix was funded in G's stage1024; all A
         wrapper/variant/record allocation remains inside this stage512.
         No Source, quota or counter is replaced. *)
      val owner=case ordered_owner of
          SOME (OwnedApplicationReadyOwner held) =>
            SOME (OwnedApplicationReadyOwner
              {graph_context= #graph_context held,
               completion=G.stage_owned_application_completion_for_scope
                 (#completion held) plan})
        | _ => ordered_owner
    in SOME (ReadyPayload
      {goal=goal,assumptions=assumptions,denied=denied,
       portfolio=portfolio,allowed=allowed,
       ordinary=ordinary,assumption_nodes=assumption_nodes,
       reconciliation=reconciliation,canonical_goal=canonical_goal,
       ordered_owner=owner}) end

  fun commit_ordered_proof_scope (Work expected)
      (OrderedOriginalContext saved) plan replacement =
    let val Seed {fixed_storage,root,payload,...}=expected
    in
      G.commit_original_proof_scope fixed_storage root
        (#graph_context saved) plan;
      #prepared saved := replacement;
      payload := replacement
    end

  fun open_ordered_proof_scope (work as Work expected)
      (context as OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,root,...}=expected
      val (replacement,plan,result)=with_action work (fn () =>
        let
          val prior=ordered_proof_scope_payload work
          val staged=G.stage_original_proof_scope fixed_storage root
            (#graph_context saved)
        in (ordered_proof_scope_payload_at prior (#plan staged),
            #plan staged,OrderedProofScope (#workspace staged)) end)
      (* The billed action tail has completed before any graph effect. *)
      val _=commit_ordered_proof_scope work context plan replacement
    in result end
    handle primary => (retire_seed expected;raise primary)

  fun ordered_proof_scope_for (work as Work expected)
      (OrderedOriginalContext saved) (OrderedProofScope workspace) =
    let val Seed {fixed_storage,root,...}=expected
    in with_action work (fn () =>
      G.original_proof_scope_for fixed_storage root
        (#graph_context saved) workspace)
    end handle primary => (retire_seed expected;raise primary)

  fun close_ordered_proof_scope (work as Work expected)
      (context as OrderedOriginalContext saved)
      (OrderedProofScope workspace) =
    let
      val Seed {fixed_storage,root,...}=expected
      val (replacement,plan)=with_action work (fn () =>
        let
          val prior=ordered_proof_scope_payload work
          val staged=G.stage_original_proof_scope_close fixed_storage root
            (#graph_context saved) workspace
        in (ordered_proof_scope_payload_at prior (#plan staged),
            #plan staged) end)
    in commit_ordered_proof_scope work context plan replacement end
    handle primary => (retire_seed expected;raise primary)

  (* Captured public-view visitor output only. A never exposes G context,
     row IDs, native terms/Types, Source/proof handles or mutable tables. *)
  datatype external_original_stage = ExternalOriginalStage of
    G.external_original_stage
  type external_original_stage_summary = G.external_original_stage_summary

  fun prepare_ordered_external_original (work as Work expected)
      (OrderedOriginalContext saved) =
    let
      val Seed {fixed_storage,root,meter,...}=expected
    in with_action work (fn () =>
      let
        val _=R.scope_meter_charge meter 128
        val stage=G.prepare_external_original_stage fixed_storage root
          (#graph_context saved)
        val _=R.scope_meter_charge meter 32
      in ExternalOriginalStage stage end)
    end handle primary => (retire_seed expected;raise primary)

  fun ordered_external_original_summary_for (work as Work expected)
      (OrderedOriginalContext saved) (ExternalOriginalStage stage)
      : external_original_stage_summary =
    let
      val Seed {fixed_storage,root,meter,...}=expected
    in with_action work (fn () =>
      (R.scope_meter_charge meter 64;
       G.external_original_stage_summary fixed_storage root
         (#graph_context saved) stage))
    end handle primary => (retire_seed expected;raise primary)

  (* Both formats capture the exact suffix of the caller's one
     status-positioned stream. The stream remains owned by that caller.
     This fixed cap matches the pinned current SmtResource.max_proof_bytes;
     A does not import SmtResource or reopen a path.  All requested bytes
     and the EOF probe are prepaid on the original finite Work meter. *)
  val certificate_max_bytes = 32 * 1024 * 1024
  val certificate_chunk_bytes = 64 * 1024
  type certificate_contents = {chunks:string vector,bytes:int}
  datatype paid_cpc_certificate = PaidCpcCertificate of certificate_contents
  datatype paid_z3_certificate = PaidZ3Certificate of certificate_contents

  fun capture_certificate operation format make_receipt
      (work as Work expected) input =
    let
      val Seed {request,meter,...} = expected
      val _ = (case #work_limit request of RP.AtMost _ => ()
        | RP.Uncapped => fail expected operation
            ("full " ^ format ^ " capture requires finite original Work"))
    in with_action work (fn () =>
      let
        (* 8192 setup, 128 per inputN attempt, 16 per byte prepaid into
           a private carry-forward credit before inputN, 256 per sealed
           block, 1024 before vector construction.  Credit covers the
           whole requested span before each read.  Short reads carry the
           unused credit forward; only an empty read means EOF. *)
        val _ = R.scope_meter_charge meter 8192
        val pending = ref ([]:string list)
        val pending_bytes = ref 0
        val blocks = ref ([]:string list)
        val count = ref 0
        val prepaid_credit = ref 0
        fun seal () =
          if !pending_bytes = 0 then () else
            (R.scope_meter_charge meter 256;
             blocks := String.concat (List.rev (!pending)) :: !blocks;
             pending := [];
             pending_bytes := 0)
        fun retain text =
          let
            val size = String.size text
            fun fill offset =
              if offset = size then () else
                let
                  val room = certificate_chunk_bytes - !pending_bytes
                  val take = Int.min (room,size-offset)
                  val piece = if offset = 0 andalso take = size then text
                    else String.substring (text,offset,take)
                  val _ = pending := piece :: !pending
                  val _ = pending_bytes := !pending_bytes + take
                  val _ = if !pending_bytes = certificate_chunk_bytes
                    then seal () else ()
                in fill (offset+take) end
          in fill 0 end
        fun capture () =
          let
            val room = certificate_max_bytes - !count
            val requested = if room = 0 then 1
              else Int.min (certificate_chunk_bytes,room)
            val _ = R.scope_meter_charge meter 128
            val missing = Int.max (0,requested - !prepaid_credit)
            val _ = if missing = 0 then () else
              R.scope_meter_charge meter (16 * IntInf.fromInt missing)
            val _ = prepaid_credit := !prepaid_credit + missing
            val text = TextIO.inputN (input,requested)
            val observed = String.size text
            val _ = if observed <= requested then () else
              fail expected operation
                "inputN exceeded requested bound"
            val _ = prepaid_credit := !prepaid_credit - observed
          in
            if observed = 0 then ()
            else if observed > room then
              fail expected operation
                ("32 MiB " ^ format ^ " certificate cap exceeded")
            else (retain text;count := !count + observed;capture ())
          end
        val _ = capture ()
        val _ = seal ()
        val _ = R.scope_meter_charge meter 1024
        val chunks = Vector.fromList (List.rev (!blocks))
      in make_receipt {chunks=chunks,bytes= !count} end)
    end handle primary => (retire_seed expected;raise primary)

  (* Parsing reads immutable, prepaid chunks outside the capture action.
     The only supplier is a one-pass data view; it cannot mint Source or
     Work. *)
  fun with_certificate_input operation format (Work expected)
      (receipt : certificate_contents) consume =
    let
      val Seed {publication,...} = expected
      val _ = active expected
      val failed = ref (NONE:exn option)
      val block_index = ref 0
      val block_offset = ref 0
      val delivered = ref 0
      val eof_reads = ref 0
      fun next () =
        (((case !publication of
              Dead => fail expected operation "original Work retired"
            | _ => ());
          if !delivered = #bytes receipt then
            if !eof_reads < 16 then
              (eof_reads := !eof_reads + 1;NONE)
            else fail expected operation
              ("full " ^ format ^ " EOF allowance exhausted")
          else
            let
              val block = Vector.sub (#chunks receipt,!block_index)
              val offset = !block_offset
              val c = String.sub (block,offset)
              val _ = delivered := !delivered + 1
              val _ = if offset+1 = String.size block then
                (block_index := !block_index + 1;block_offset := 0)
                else block_offset := offset+1
            in SOME c end)
         handle primary =>
           ((case !failed of NONE => failed := SOME primary
             | SOME _ => ());
            retire_seed expected;raise primary))
      val outcome = Exn.capture consume next
    in
      case !failed of SOME primary => raise primary
      | NONE =>
          (case outcome of Exn.Exn primary => raise primary
           | Exn.Res result =>
               (if !delivered = #bytes receipt andalso
                   !eof_reads > 0 then () else
                  fail expected operation
                    ("full " ^ format ^ " input did not reach EOF");
                active expected;result))
    end handle primary => (retire_seed expected;raise primary)

  (* Distinct public constructors prevent cross-format receipt adoption.
     Only these private calls choose the data constructor and format. *)
  fun capture_cpc_certificate work input =
    capture_certificate "capture_cpc_certificate" "CPC"
      PaidCpcCertificate work input
  fun capture_z3_certificate work input =
    capture_certificate "capture_z3_certificate" "Z3"
      PaidZ3Certificate work input
  fun with_cpc_certificate_input work (PaidCpcCertificate receipt) consume =
    with_certificate_input "with_cpc_certificate_input" "CPC"
      work receipt consume
  fun with_z3_certificate_input work (PaidZ3Certificate receipt) consume =
    with_certificate_input "with_z3_certificate_input" "Z3"
      work receipt consume

end
