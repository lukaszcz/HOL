(* Task50: SAME-counter planning, including unsuccessful prefixes.
   No top-level tests: the selftest runner should call run().

   R planner budget failures retain R.Limit. G's own spends/guards retain
   the original plan_placeholders HOL_ERR diagnostics, including initial
   meter creation refusal; neither is accepted by a catch-all predicate.
   Direct G/meter tests compare these diagnostics with standalone G across
   low, middle and exact boundaries. W retires on either failure without
   refunding the successful prefix or publishing names. Cost DATA includes
   future finish reservations. *)
structure SmtReplayWorkOrderTests =
struct
  structure R = ReplayRedblackPrivateWork
  structure W = SmtReplayInvocationWork
  structure A = SmtReplayOriginalAcquisition
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure P = SmtReplayResourcePolicy

  fun require text yes = if yes then () else testutils.die text
  fun test label action =
    (testutils.tprint label; action (); testutils.OK ())
  fun limit action = (action (); false) handle R.Limit => true
  fun hol_error action =
    (action (); false) handle Feedback.HOL_ERR _ => true
  fun hol_diagnostic err =
    (Feedback.top_structure_of err,Feedback.top_function_of err,
     Feedback.message_of err)
  fun charged w = #charged (W.audit_policy w)
  fun planner_limit w action = action () handle R.Limit =>
    (require "planner did not retire W before propagating R.Limit"
       (#retired (W.audit_policy w));
     raise R.Limit)

  datatype meter_kind = IntegerMeter | PolicyMeter
  val meter_kinds = [IntegerMeter,PolicyMeter]
  fun meter IntegerMeter cap initial =
        R.new_scope_meter
          {limit=IntInf.toInt cap,charged=ref (IntInf.toInt initial)}
    | meter PolicyMeter cap initial =
        R.new_scope_meter_with_policy
          {limit=P.AtMost cap,charged=ref initial}
  val meter_charge = R.scope_meter_charged_policy

  (* Each callback creates a fresh genuine plan, then uses its ordinary
     finisher. Comparing the WHOLE cost also checks byte/node reservations,
     not just the work scalar. Three boundaries, not a combinatorial sweep. *)
  fun boundaries ordinary metered =
    let
      val expected = ordinary 100000
      val amount = #work (expected:R.cost)
      fun one allowance =
        let val succeeds = allowance >= amount
            val ordinary_result = Exn.capture ordinary allowance
            val _ = require "standalone cost boundary"
              (case ordinary_result of
                 Exn.Res cost => succeeds andalso cost=expected
               | Exn.Exn R.Limit => not succeeds
               | Exn.Exn primary => raise primary)
            fun coupled kind =
              let val m = meter kind (7+allowance) 7
                  val result = Exn.capture metered m
                  val paid = meter_charge m
              in require "meter boundary/delta differs from standalone"
                (case result of
                   Exn.Res cost => succeeds andalso cost=expected andalso
                     paid=7+amount
                 | Exn.Exn R.Limit => not succeeds andalso
                     paid>=23 andalso paid<=7+allowance
                 | Exn.Exn primary => raise primary)
              end
        in List.app coupled meter_kinds end
    in List.app one [amount-1,amount,amount+1] end

  fun cost_then cost finish plan =
    let val answer = cost plan val _ = finish plan in answer end

  fun table_boundaries () =
    let
      val base = R.put_int (R.put_int (R.empty_int (),2,"two"),1,"one")
      val strings = R.add_string (R.empty_string (),"aaaaA")
      fun int_answer p = require "integer lookup answer"
        (R.int_lookup_value (base,p)=SOME "one")
      fun string_answer p = require "string lookup answer"
        (not (R.string_lookup_value (strings,p)))
      fun int_finish p = require "integer insertion payload"
        (R.peek_int (R.finish_int (base,p,"three"),3)=SOME "three")
      fun string_finish p = require "string insertion payload"
        (R.member_string (R.finish_string (strings,p),"aaaaZ"))
      fun batch_finish p = require "batch duplicate/order payload"
        (R.list_int (R.finish_int_batch
          (base,p,["three","new-one","last"]))=
          [(1,"new-one"),(2,"two"),(3,"last")])
      fun list_finish p = require "listing order"
        (R.finish_list_int (base,p)=[(1,"one"),(2,"two")])
      fun listing_batch () = R.insert_int_batch (base,[3,1,3],100000)
      fun batch_list_finish p =
        let val table = R.finish_int_batch_with_listing
              (base,p,["three","new-one","last"])
        in require "bound batch listing payload"
          (R.finish_batch_list_int (table,p)=
            [(1,"new-one"),(2,"two"),(3,"last")]) end
    in
      boundaries
        (fn cap => cost_then R.int_lookup_cost int_answer
          (R.lookup_int (base,1,cap)))
        (fn m => cost_then R.int_lookup_cost int_answer
          (R.scope_plan_lookup_int m (base,1)));
      boundaries
        (fn cap => cost_then R.string_lookup_cost string_answer
          (R.lookup_string (strings,"aaaaZ",cap)))
        (fn m => cost_then R.string_lookup_cost string_answer
          (R.scope_plan_lookup_string m (strings,"aaaaZ")));
      boundaries
        (fn cap => cost_then R.int_insertion_cost int_finish
          (R.insert_int (base,3,cap)))
        (fn m => cost_then R.int_insertion_cost int_finish
          (R.scope_plan_insert_int m (base,3)));
      boundaries
        (fn cap => cost_then R.string_insertion_cost string_finish
          (R.insert_string (strings,"aaaaZ",cap)))
        (fn m => cost_then R.string_insertion_cost string_finish
          (R.scope_plan_insert_string m (strings,"aaaaZ")));
      boundaries
        (fn cap => cost_then R.int_batch_cost batch_finish
          (R.insert_int_batch (base,[3,1,3],cap)))
        (fn m => cost_then R.int_batch_cost batch_finish
          (R.scope_plan_insert_int_batch m (base,[3,1,3])));
      boundaries
        (fn cap => cost_then R.int_listing_cost list_finish
          (R.list_int_plan (base,cap)))
        (fn m => cost_then R.int_listing_cost list_finish
          (R.scope_plan_list_int m base));
      boundaries
        (fn cap => cost_then R.int_batch_listing_cost batch_list_finish
          (R.list_int_batch_plan (listing_batch (),cap)))
        (fn m => cost_then R.int_batch_listing_cost batch_list_finish
          (R.scope_plan_list_int_batch m (listing_batch ())))
    end

  fun rejected_prefixes () = List.app (fn kind =>
    let
      val empty = R.empty_int () : int R.int_map
      val m = meter kind 24 0
      val _ = require "empty lookup must keep setup16 + view1"
        (limit (fn () => ignore (R.scope_plan_lookup_int m (empty,0)))
         andalso meter_charge m=17)
      val strings = R.add_string (R.empty_string (),"aaaaA")
      (* setup16, view1, search1, comparison1, lengths2, loop1,
         byte pair2, char1, loop1 =26. Next byte pair2 is indivisible. *)
      val bytes = meter kind 27 0
      val _ = require "string byte refusal lost successful byte prefix"
        (limit (fn () => ignore
          (R.scope_plan_lookup_string bytes (strings,"aaaaZ")))
         andalso meter_charge bytes=26)
      val next = meter kind 28 0
    in require "accepted byte pair was rolled back on next refusal"
      (limit (fn () => ignore
        (R.scope_plan_lookup_string next (strings,"aaaaZ")))
       andalso meter_charge next=28)
    end) meter_kinds

  fun reservations () = List.app (fn kind =>
    let
      val base = R.empty_int () : string R.int_map
      val m = meter kind 100000 0
      val insertion = R.scope_plan_insert_int m (base,4)
      val reserved = meter_charge m
      val _ = require "insertion did not reserve future tree nodes"
        (#finish_nodes (R.int_insertion_cost insertion)>0)
      val table = R.finish_int (base,insertion,"four")
      val _ = require "finish charged again" (meter_charge m=reserved)
      val batch = R.scope_plan_insert_int_batch m (table,[2,4,2])
      val before_list = meter_charge m
      val listing = R.scope_plan_list_int_batch m batch
      val after_list = meter_charge m
      val _ = require "listing charged underlying batch a second time"
        (after_list-before_list= #work (R.int_batch_listing_cost listing))
      val result = R.finish_int_batch_with_listing
        (table,listing,["two","new-four","last-two"])
      val rows = R.finish_batch_list_int (result,listing)
    in require "batch/list finish refunded or recharged"
      (rows=[(2,"last-two"),(4,"new-four")] andalso
       meter_charge m=after_list)
    end) meter_kinds

  datatype mode = Ordinary | Finite | Uncapped
  val modes = [Ordinary,Finite,Uncapped]
  val bounded_modes = [Ordinary,Finite]
  val limits = {input_limit=64,output_limit=64,template_limit=64}
  val semantic = P.semantic_from_ints limits
  val generous : IntInf.int = 2000000
  type env = {graph:G.graph,scope:G.scope,work:W.portfolio,
              nodes:G.node list}

  fun setup mode cap : env =
    let
      val g = G.new () val s = G.root_scope g
      val sources = S.new g s 64 {assumptions=[],goal=boolSyntax.T}
      val a = G.variable g s G.RigidSource
        (Term.mk_var ("work_order_a",Type.bool))
      val b = G.constant g s boolSyntax.F
      val w = case mode of
          Ordinary => W.begin sources
            {limits=limits,work_limit=IntInf.toInt cap}
        | Finite => W.begin_with_policy sources
            {limits=semantic,work_limit=P.AtMost cap}
        | Uncapped => W.begin_with_policy sources
            {limits=semantic,work_limit=P.Uncapped}
    in {graph=g,scope=s,work=w,nodes=[a,b]} end

  fun fixture mode cap action =
    let val e = setup mode cap
        val answer = Exn.capture action e
        val cleanup = Exn.capture (fn () =>
          (W.close (#work e); G.close_scope (#graph e) (#scope e))) ()
    in case answer of Exn.Exn primary => raise primary
      | Exn.Res value => (Exn.release cleanup; value) end

  fun paid w cost make finish =
    let val start = charged w val plan = make ()
        val amount = #work (cost plan:R.cost)
        val after_plan = charged w
        val answer = finish plan
    in require "W cost/delta mismatch or finish double charge"
         (after_plan-start=amount andalso charged w=after_plan);
       (answer,amount)
    end

  fun cumulative mode = fixture mode generous (fn {work=w,...}:env =>
    let
      val start = charged w
      val total = W.with_step w (fn () =>
        let
          val base = R.empty_int () : string R.int_map
          val (table,c1) = paid w R.int_insertion_cost
            (fn () => W.plan_insert_int w (base,2))
            (fn p => R.finish_int (base,p,"two"))
          val (answer,c2) = paid w R.int_lookup_cost
            (fn () => W.plan_lookup_int w (table,2))
            (fn p => R.int_lookup_value (table,p))
          val strings = R.empty_string ()
          val (names,c3) = paid w R.string_insertion_cost
            (fn () => W.plan_insert_string w (strings,"shared-prefix"))
            (fn p => R.finish_string (strings,p))
          val (found,c4) = paid w R.string_lookup_cost
            (fn () => W.plan_lookup_string w (names,"shared-prefix"))
            (fn p => R.string_lookup_value (names,p))
          val (batch,c5) = paid w R.int_batch_cost
            (fn () => W.plan_insert_int_batch w (table,[1,2,1]))
            (fn p => p)
          val (_,c6) = paid w R.int_batch_listing_cost
            (fn () => W.plan_list_int_batch w batch)
            (fn p =>
              let val result = R.finish_int_batch_with_listing
                    (table,p,["one","new-two","last-one"])
              in require "W batch listing payload"
                (R.finish_batch_list_int (result,p)=
                  [(1,"last-one"),(2,"new-two")]) end)
        in require "W lookup payloads" (answer=SOME "two" andalso found);
           c1+c2+c3+c4+c5+c6
        end)
      val _ = require "operations did not share cumulative Work"
        (charged w-start=total)
      val before_second = charged w
      val (_,cost) = W.with_step w (fn () =>
        let val empty = R.empty_int () : int R.int_map
        in paid w R.int_lookup_cost
          (fn () => W.plan_lookup_int w (empty,0))
          (fn p => R.int_lookup_value (empty,p)) end)
    in require "next action reset the original allowance"
      (charged w-before_second=cost andalso
       not (#retired (W.audit_policy w))) end)

  fun retired w =
    let val before_retry = charged w val called = ref false
        val refused = hol_error (fn () => W.with_step w
          (fn () => called := true))
    in require "failed attempt was reusable or retry charged again"
      (#retired (W.audit_policy w) andalso refused andalso not (!called)
       andalso charged w=before_retry) end

  (* Two operations, one allowance: the second cannot start from ref0.
     The pilot only measures deterministic setup, not a new grant. *)
  fun budget_prefix mode =
    let
      val before_second = fixture mode generous
        (fn {work=w,...}:env => W.with_step w (fn () =>
          let val base = R.empty_int () : int R.int_map
              val first = W.plan_lookup_int w (base,0)
              val _ = ignore (R.int_lookup_value (base,first))
          in charged w end))
      val cap = before_second+24
    in fixture mode cap (fn {work=w,...}:env =>
      let val base = R.empty_int () : int R.int_map
          val no = limit (fn () => W.with_step w (fn () =>
            let val first = W.plan_lookup_int w (base,0)
                val _ = ignore (R.int_lookup_value (base,first))
            in planner_limit w (fn () =>
                 ignore (W.plan_lookup_int w (base,0))) end))
          val _ = require "W replaced first R.Limit or lost failed prefix"
            (no andalso charged w=before_second+17)
      in retired w end)
    end

  fun action_boundary mode =
    let
      fun two ({work=w,...}:env) = W.with_step w (fn () =>
        let val base = R.empty_int () : int R.int_map
            fun one () =
              let val p = W.plan_lookup_int w (base,0)
              in ignore (R.int_lookup_value (base,p)) end
        in one (); one () end)
      val exact = fixture mode generous (fn e => (two e;charged (#work e)))
      fun check cap succeeds = fixture mode cap (fn e =>
        let val w = #work e val result = Exn.capture two e
        in case result of
            Exn.Res () => require "cumulative exact/over action failed"
              (succeeds andalso charged w=exact andalso
               not (#retired (W.audit_policy w)))
          | Exn.Exn R.Limit =>
              (require "unexpected over-budget R refusal" (not succeeds);
               retired w)
          | Exn.Exn primary => raise primary
        end)
    in check (exact-1) false; check exact true; check (exact+1) true end

  fun naming mode = fixture mode generous
    (fn {graph=g,work=w,nodes,...}:env =>
      let
        val standalone = G.plan_placeholders_with_policy g
          {nodes=nodes,remaining_work=P.Uncapped}
        val before_names = G.placeholder_plan_names standalone
        val revision = G.validation_revision g
        val plan = W.with_step w (fn () =>
          let val start = charged w
              val p = W.plan_placeholders w g {nodes=nodes}
          in require "W naming delta is not already-paid genuine cost"
            (charged w-start=G.placeholder_plan_cost p);
             p end)
        val _ = require "planning published names or changed graph"
          (G.validation_revision g=revision andalso
           G.placeholder_plan_names plan=before_names andalso
           G.placeholder_plan_cost plan=
             G.placeholder_plan_cost standalone)
        val before_mint = charged w
        (* The reserved native suffix must not debit the plan's work a
           second time. *)
        val terms = W.with_step w (fn () => G.mint_placeholder_terms g plan)
      in require "naming mint payload/order"
          (List.map #1 terms=nodes andalso
           List.map (fn (_,t) => #1 (Term.dest_var t)) terms=
             List.map #2 (List.rev before_names) andalso
           charged w=before_mint)
      end)

  (* Compare the original integer/policy G planners with their same-meter
     routes, including failures inside R and G's own spends/guards. A
     refused indivisible charge need not leave the meter exactly at cap. *)
  fun naming_diagnostics () = fixture Ordinary generous
    (fn {graph=g,nodes,...}:env =>
      let
        val original = G.plan_placeholders_with_policy g
          {nodes=nodes,remaining_work=P.Uncapped}
        fun answer p = (G.placeholder_plan_cost p,G.placeholder_plan_names p)
        val expected as (cost,names) = answer original
        val revision = G.validation_revision g
        fun ordinary IntegerMeter cap = G.plan_placeholders g
              {nodes=nodes,remaining_work=IntInf.toInt cap}
          | ordinary PolicyMeter cap = G.plan_placeholders_with_policy g
              {nodes=nodes,remaining_work=P.AtMost cap}
        fun metered _ m = G.plan_placeholders_with_meter g m {nodes=nodes}
        fun same_error (R.Limit,R.Limit) = true
          | same_error (Feedback.HOL_ERR old,Feedback.HOL_ERR fresh) =
              hol_diagnostic old=hol_diagnostic fresh
          | same_error _ = false
        fun one kind cap =
          let
            val old = Exn.capture (answer o ordinary kind) cap
            val m = meter kind (7+cap) 7
            val fresh = Exn.capture (answer o metered kind) m
            val paid = meter_charge m
            val _ = require "G refusal lost or overcharged its paid prefix"
              (paid>=7 andalso paid<=7+cap)
            val _ = require "G meter changed standalone cost/names/diagnostic"
              (case (old,fresh) of
                 (Exn.Res a,Exn.Res b) => cap>=cost andalso
                   a=expected andalso b=expected andalso paid=7+cost
               | (Exn.Exn a,Exn.Exn b) => cap<cost andalso same_error (a,b)
               | _ => false)
            val _ = require "direct G planning published names"
              (G.validation_revision g=revision andalso
               answer (G.plan_placeholders_with_policy g
                 {nodes=nodes,remaining_work=P.Uncapped})=expected)
          in (fresh,paid) end
        (* Both meters, hence all four entries, agree on outcome and on the
           paid prefix, also for a refusal. *)
        fun both cap =
          let val (a,pa) = one IntegerMeter cap
              val (b,pb) = one PolicyMeter cap
          in require "int and policy meters disagree"
            (pa=pb andalso
             (case (a,b) of
                (Exn.Res x,Exn.Res y) => x=y
              | (Exn.Exn x,Exn.Exn y) => same_error (x,y)
              | _ => false)) end
        val _ = List.app both [0,1,2,cost div 2,cost-1,cost,cost+1]
        (* A finite cap wider than int and Uncapped project to no int. *)
        val wide = IntInf.fromInt (valOf Int.maxInt)+5
        fun wide_meter limit =
          let val m = R.new_scope_meter_with_policy
                {limit=limit,charged=ref 7}
          in (answer (G.plan_placeholders_with_meter g m {nodes=nodes}),
              meter_charge m) end
        val _ = require "wide or Uncapped limit changed planning"
          (answer (G.plan_placeholders g
             {nodes=nodes,remaining_work=valOf Int.maxInt})=expected andalso
           answer (G.plan_placeholders_with_policy g
             {nodes=nodes,remaining_work=P.AtMost wide})=expected andalso
           wide_meter (P.AtMost (wide+7))=(expected,7+cost) andalso
           wide_meter P.Uncapped=(expected,7+cost))
        val terms = G.mint_placeholder_terms g original
      in require "direct G refusal changed original naming snapshot"
        (List.map #1 terms=nodes andalso
         List.map (fn (_,t) => #1 (Term.dest_var t)) terms=
           List.map #2 (List.rev names)) end)

  (* The owned function child is reached through the graph's
     prepare_owned_application_children. A closed programme is refused
     inside the shared function-child body before the already/memo reuse;
     it is compared within this run against the child already being
     memoised. *)
  type owned = {graph:G.graph,root:G.scope,storage:G.fixed_storage,
                birth:G.owned_application_birth,
                context:G.original_import_context,
                meter:R.scope_meter}
  fun owned_application () : owned =
    let
      val n = 100000
      val cap = P.AtMost (IntInf.fromInt n)
      val big = P.semantic_from_ints {input_limit=n,output_limit=n,
                                      template_limit=n}
      val m = R.new_scope_meter_with_policy {limit=P.Uncapped,charged=ref 0}
      val limits : G.first_boolean_variable_limits =
        {construction_limits=P.graph_from_ints
           {import_limit=n,literal_limit=n,binder_limit=n,
            recipe_limits={template_limit=n,index_limit=n,
                           operand_limit=n,token_limit=n}},
         semantic_limits=big,
         native_limits={semantic_limits=big,import_limit=cap,
                        type_work_limit=cap}}
      val {graph,root,storage,birth,...} =
        G.new_owned_boolean_application_with_bootstrap_meter m
          {function=boolSyntax.negation,argument=boolSyntax.F,limits=limits}
      val context = G.begin_owned_application_import_context
        storage root birth
    in {graph=graph,root=root,storage=storage,birth=birth,
        context=context,meter=m} end

  fun owned_function_child () =
    let
      fun prepare ({storage,root,birth,context,meter=m,...} : owned) =
        let val start = meter_charge m
            val outcome = Exn.capture (fn () =>
              G.prepare_owned_application_children storage root context
                birth) ()
        in (outcome,meter_charge m-start) end
      val prepared = owned_application ()
      fun ok (Exn.Res (),paid) = paid
        | ok (Exn.Exn primary,_) = raise primary
      val first = ok (prepare prepared)
      val again = ok (prepare prepared)
      val _ = require "memoised child preparation did not charge its checks"
        (again>0 andalso again<first)
      val {storage,root,birth,context,...} = prepared
      fun source_then_denial () =
        (G.complete_owned_application_source storage root context birth;
         G.complete_owned_application_denial storage root context birth)
      val _ = require "owned application did not complete"
        (case Exn.capture source_then_denial () of
           Exn.Res () => true | Exn.Exn primary => raise primary)
    in G.close_scope (#graph prepared) (#root prepared) end

  fun naming_rejection mode =
    let
      val (prefix,cost) = fixture mode generous
        (fn {graph=g,work=w,nodes,...}:env =>
          W.with_step w (fn () =>
            let val start = charged w
                val p = W.plan_placeholders w g {nodes=nodes}
            in (start,G.placeholder_plan_cost p) end))
      (* One below R/G's full programme. The final indivisible G spend
         retains its original diagnostic and successful prefix, before any
         publication/native mint. *)
      val cap = prefix+cost-1
    in fixture mode cap (fn {graph=g,work=w,nodes,...}:env =>
      let
        val old = G.plan_placeholders_with_policy g
          {nodes=nodes,remaining_work=P.Uncapped}
        val revision = G.validation_revision g
        val no =
          ((W.with_step w (fn () =>
              (ignore (W.plan_placeholders w g {nodes=nodes})
               handle primary as Feedback.HOL_ERR _ =>
                 (require "G failure did not retire W before propagating"
                    (#retired (W.audit_policy w));
                  raise primary)));
            false)
           handle Feedback.HOL_ERR err => hol_diagnostic err=
             ("SmtReplayGraph","plan_placeholders",
              "original remaining Work exhausted"))
        val _ = require "naming rejection changed diagnostic or paid prefix"
          (no andalso charged w>prefix andalso charged w<=cap)
        val fresh = G.plan_placeholders_with_policy g
          {nodes=nodes,remaining_work=P.Uncapped}
        val _ = require "rejected naming published a name/native suffix"
          (G.validation_revision g=revision andalso
           G.placeholder_plan_names fresh=G.placeholder_plan_names old
           andalso G.placeholder_plan_cost fresh=
             G.placeholder_plan_cost old)
        (* The OLD snapshot must still mint the original first candidates.
           This checks placeholders/reserved/next_name, not just output text.
           There is no native callback/finisher in the rejected action. *)
        val terms = G.mint_placeholder_terms g old
        val _ = require "rejection invalidated original naming snapshot"
          (List.map #1 terms=nodes)
      in retired w end)
    end

  datatype original_owner = AOwner of A.work | WOwner of W.portfolio
  fun original_step (AOwner a) action = A.with_action a action
    | original_step (WOwner w) action = W.with_step w action
  fun original_audit (AOwner a) =
        let val {charged,retired,...} = A.audit a
        in {charged=charged,retired=retired} end
    | original_audit (WOwner w) = W.audit_policy w
  fun original_charged owner = #charged (original_audit owner)
  fun original_remaining (AOwner a) = A.remaining a
    | original_remaining (WOwner w) = W.remaining_policy w
  fun original_lookup (AOwner a) args = A.plan_lookup_int a args
    | original_lookup (WOwner w) args = W.plan_lookup_int w args

  fun original_fixture invocation cap action =
    let
      val request : A.request =
        {construction_limits=P.graph_from_ints
           {import_limit=64,literal_limit=64,binder_limit=64,
            recipe_limits={template_limit=64,index_limit=64,
                           operand_limit=64,token_limit=64}},
         semantic_limits=semantic,work_limit=P.AtMost cap,
         native_limits={semantic_limits=semantic,import_limit=P.AtMost 64,
                        type_work_limit=P.AtMost 64}}
      val seed = A.new_metadata request ([],boolSyntax.T)
      (* Pending binding/header operations are permitted here. Do not call
         S.owner/S.goal or pretend that acquisition has published Ready. *)
      val held = ref NONE
      val answer = Exn.capture (fn () =>
        let val owner = if invocation then
              WOwner (W.begin_original (S.new_pending seed))
            else AOwner (A.claim_work seed)
            val _ = held := SOME owner
        in action owner end) ()
      val cleanup = Exn.capture (fn () => A.close_seed seed
        handle R.Limit => require "cleanup Limit on a live original"
          (case !held of SOME owner =>
             #retired (original_audit owner) | NONE => false)) ()
    in case answer of Exn.Exn primary => raise primary
      | Exn.Res value => (Exn.release cleanup;value) end

  fun original_success invocation = original_fixture invocation generous
    (fn owner => original_step owner (fn () =>
      let
        val base = R.empty_int () : int R.int_map
        val start = original_charged owner
        val plan = original_lookup owner (base,0)
        val amount = #work (R.int_lookup_cost plan)
        val after_plan = original_charged owner
        val _ = require "original lookup payload or finish double debit"
          (R.int_lookup_value (base,plan)=NONE andalso
           original_charged owner=after_plan)
        val cap = case original_remaining owner of
            P.AtMost n => n
          | P.Uncapped => raise Fail "original fixture must be finite"
        val old = R.lookup_int (base,0,cap)
        val old_amount = #work (R.int_lookup_cost old)
      in require "original planner differs from the standalone plan cost"
        (amount=old_amount andalso after_plan-start=old_amount
         andalso R.int_lookup_value (base,old)=NONE andalso
         not (#retired (original_audit owner))) end))

  fun original_failure invocation =
    let
      val (prefix,overhead) = original_fixture invocation generous
        (fn owner => original_step owner (fn () =>
          let val start = original_charged owner
              val _ = original_remaining owner
          in (start,original_charged owner-start) end))
      fun check (allowance,paid_prefix) =
        original_fixture invocation (prefix+overhead+allowance) (fn owner =>
          let
            val base = R.empty_int () : int R.int_map
            val no = limit (fn () => original_step owner (fn () =>
              (require "original failure fixture changed its prefix"
                 (original_charged owner=prefix);
               (ignore (original_lookup owner (base,0)) handle R.Limit =>
                 (require "original planner did not retire before Limit"
                    (#retired (original_audit owner));
                  raise R.Limit)))))
            val before_retry = original_charged owner
            val _ = require "original failure hid Limit or paid later guards"
              (no andalso before_retry=prefix+overhead+paid_prefix)
            val called = ref false
            val refused = hol_error (fn () => original_step owner
              (fn () => called := true))
          in require "failed original planner was reusable or retry charged"
            (refused andalso not (!called) andalso
             #retired (original_audit owner) andalso
             original_charged owner=before_retry) end)
    in List.app check [(1,0),(24,17)] end

  fun run () =
    (test "Task50 R standalone/meter exact under/over" table_boundaries;
     test "Task50 R retains lookup and byte prefixes" rejected_prefixes;
     test "Task50 R finish reservations" reservations;
     test "Task50 W cumulative operations in all modes"
       (fn () => List.app cumulative modes);
     test "Task50 W first R.Limit preserves failed cumulative prefix"
       (fn () => List.app budget_prefix bounded_modes);
     test "Task50 original A/W planners preserve success payer sequence"
       (fn () => List.app original_success [false,true]);
     test "Task50 original A/W first Limit preserves prefix and retires"
       (fn () => List.app original_failure [false,true]);
     test "Task50 W cumulative action exact under/over"
       (fn () => List.app action_boundary bounded_modes);
     test "Task50 W placeholder cost/delta and mint"
       (fn () => List.app naming modes);
     test "Task50 G standalone/meter exact diagnostics across boundaries"
       naming_diagnostics;
     test "Task50 G owned function child memo is cheaper"
       owned_function_child;
     test "Task50 W rejected naming keeps G diagnostic and paid prefix"
       (fn () => List.app naming_rejection bounded_modes))
end
