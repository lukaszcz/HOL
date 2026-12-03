(* Task50: SAME-counter planning, including unsuccessful prefixes.
   No top-level tests: the selftest runner should call run().

   R planner budget failures retain R.Limit. W and the original retire
   on their first R.Limit; a refused W naming plan keeps G's diagnostic
   and publishes no name. Cost DATA includes future finish
   reservations. *)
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
  fun hol_diagnostic err =
    (Feedback.top_structure_of err,Feedback.top_function_of err,
     Feedback.message_of err)
  (* A retired owner refuses every later action, with `text`, without
     running it. *)
  fun refuses_later step text =
    let val called = ref false
        val refused = (step (fn () => called := true);false)
          handle Feedback.HOL_ERR err => Feedback.message_of err=text
    in require "retired Work ran or misreported a later action"
      (refused andalso not (!called)) end

  datatype meter_kind = IntegerMeter | PolicyMeter
  val meter_kinds = [IntegerMeter,PolicyMeter]
  fun meter IntegerMeter cap initial =
        R.new_scope_meter_with_policy
          {limit=P.from_int (IntInf.toInt cap),charged=ref initial}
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
        (fn cap => cost_then R.string_insertion_cost string_finish
          (R.insert_string (strings,"aaaaZ",cap)))
        (fn m => cost_then R.string_insertion_cost string_finish
          (R.scope_plan_insert_string m (strings,"aaaaZ")));
      boundaries
        (fn cap => cost_then R.int_batch_cost batch_finish
          (R.insert_int_batch (base,[3,1,3],cap)))
        (fn m => cost_then R.int_batch_cost batch_finish
          (R.scope_plan_insert_int_batch m (base,[3,1,3])));
      List.app (fn kind =>
        let val m = meter kind 100000 0
        in int_finish (R.scope_plan_insert_int m (base,3));
           batch_list_finish
             (R.scope_plan_list_int_batch m (listing_batch ())) end)
        meter_kinds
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
      val table = R.finish_int (base,insertion,"four")
      val _ = require "finish charged again" (meter_charge m=reserved)
      val batch = R.scope_plan_insert_int_batch m (table,[2,4,2])
      val listing = R.scope_plan_list_int_batch m batch
      val after_list = meter_charge m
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
  (* The graph policy for these finite int limits. *)
  fun graph_from_ints {import_limit,literal_limit,binder_limit,
                       recipe_limits} : P.graph_policy =
    {import_limit=P.from_int import_limit,
     literal_limit=P.from_int literal_limit,
     binder_limit=P.from_int binder_limit,
     recipe_limits=P.recipe_from_ints recipe_limits}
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

  fun cumulative mode = fixture mode generous (fn {work=w,...}:env =>
    let
      val _ = W.with_step w (fn () =>
        let
          val base = R.empty_int () : string R.int_map
          val table = R.finish_int (base,W.plan_insert_int w (base,2),"two")
          val answer = R.int_lookup_value
            (table,W.plan_lookup_int w (table,2))
          val strings = R.empty_string ()
          val names = R.finish_string
            (strings,W.plan_insert_string w (strings,"shared-prefix"))
          val found = R.string_lookup_value
            (names,W.plan_lookup_string w (names,"shared-prefix"))
          val batch = W.plan_insert_int_batch w (table,[1,2,1])
          val listing = W.plan_list_int_batch w batch
          val result = R.finish_int_batch_with_listing
            (table,listing,["one","new-two","last-one"])
          val _ = require "W batch listing payload"
            (R.finish_batch_list_int (result,listing)=
              [(1,"last-one"),(2,"new-two")])
        in require "W lookup payloads" (answer=SOME "two" andalso found)
        end)
      val _ = W.with_step w (fn () =>
        let val empty = R.empty_int () : int R.int_map
        in ignore (R.int_lookup_value (empty,W.plan_lookup_int w (empty,0)))
        end)
    in require "next action found the original Work retired"
      (not (SmtTestWork.retired w)) end)

  fun naming mode = fixture mode generous
    (fn {graph=g,work=w,nodes,...}:env =>
      let
        val revision = G.validation_revision g
        val plan = W.with_step w (fn () =>
          W.plan_placeholders w g {nodes=nodes})
        val _ = require "planning published names or changed graph"
          (G.validation_revision g=revision)
        val terms = W.with_step w (fn () => G.mint_placeholder_terms g plan)
      in require "naming mint payload/order" (List.map #1 terms=nodes)
      end)

  (* Two lookups in one action share one allowance: the action succeeds
     exactly when the cap covers both plan costs. Below that the second
     lookup propagates the first R.Limit and retires W. *)
  fun lookup_boundary mode =
    let
      val empty = R.empty_int () : int R.int_map
      val cost = #work (R.int_lookup_cost (R.lookup_int (empty,0,generous)))
      fun check cap = fixture mode cap (fn {work=w,...}:env =>
        let
          val first = ref false
          val outcome = Exn.capture (fn () => W.with_step w (fn () =>
            let val p = W.plan_lookup_int w (empty,0)
            in require "W lookup payload" (R.int_lookup_value (empty,p)=NONE);
               first := true;
               ignore (W.plan_lookup_int w (empty,0)) end)) ()
        in case outcome of
            Exn.Res () => require "W lookups ran below their cost or retired"
              (cap>=2*cost andalso not (SmtTestWork.retired w))
          | Exn.Exn R.Limit =>
              (require "W refused funded lookups or lost the first one"
                 (cap<2*cost andalso !first);
               refuses_later (W.with_step w) "work portfolio retired")
          | Exn.Exn primary => raise primary
        end)
    in List.app check [cost,2*cost-1,2*cost,2*cost+1] end

  (* W.plan_placeholders succeeds at the cost of the naming programme.
     One below, it keeps G's diagnostic, publishes nothing and retires W;
     an earlier snapshot still mints. *)
  fun naming_rejection mode =
    let
      fun standalone g nodes =
        let val m = R.new_scope_meter_with_policy
              {limit=P.Uncapped,charged=ref 0}
            val plan = G.plan_placeholders_with_meter g m {nodes=nodes}
        in (plan,meter_charge m) end
      val cost = fixture mode generous
        (fn {graph=g,nodes,...}:env => #2 (standalone g nodes))
      val _ = fixture mode cost (fn {graph=g,work=w,nodes,...}:env =>
        let val plan = W.with_step w (fn () =>
              W.plan_placeholders w g {nodes=nodes})
            val terms = W.with_step w (fn () =>
              G.mint_placeholder_terms g plan)
        in require "naming refused at its cost" (List.map #1 terms=nodes)
        end)
    in fixture mode (cost-1) (fn {graph=g,work=w,nodes,...}:env =>
      let
        val (old,_) = standalone g nodes
        val revision = G.validation_revision g
        val diagnostic =
          (W.with_step w (fn () =>
             ignore (W.plan_placeholders w g {nodes=nodes}));NONE)
          handle Feedback.HOL_ERR err => SOME (hol_diagnostic err)
        val _ = require "naming rejection changed its diagnostic"
          (diagnostic=SOME ("SmtReplayGraph","plan_placeholders",
                            "original remaining Work exhausted"))
        val _ = require "rejected naming published a name"
          (G.validation_revision g=revision andalso
           #2 (standalone g nodes)=cost)
        val _ = refuses_later (W.with_step w) "work portfolio retired"
        val terms = G.mint_placeholder_terms g old
      in require "rejection invalidated the earlier naming snapshot"
        (List.map #1 terms=nodes) end)
    end

  (* Compare the integer/policy meters of the G planner across the cost
     boundary, including failures inside R and G's own spends/guards. A
     refused indivisible charge need not leave the meter exactly at cap. *)
  fun naming_diagnostics () = fixture Ordinary generous
    (fn {graph=g,nodes,...}:env =>
      let
        val revision = G.validation_revision g
        fun metered _ m = G.plan_placeholders_with_meter g m {nodes=nodes}
        fun wide_meter limit =
          let val m = R.new_scope_meter_with_policy
                {limit=limit,charged=ref 7}
              val plan = G.plan_placeholders_with_meter g m {nodes=nodes}
          in (plan,meter_charge m) end
        val (original,uncapped) = wide_meter P.Uncapped
        val cost = uncapped-7
        fun same_error (R.Limit,R.Limit) = true
          | same_error (Feedback.HOL_ERR old,Feedback.HOL_ERR fresh) =
              hol_diagnostic old=hol_diagnostic fresh
          | same_error _ = false
        fun one kind cap =
          let
            val m = meter kind (7+cap) 7
            val fresh = Exn.capture (metered kind) m
            val paid = meter_charge m
            val _ = require "G refusal lost or overcharged its paid prefix"
              (paid>=7 andalso paid<=7+cap)
            val _ = require "G meter changed cost boundary"
              (case fresh of
                 Exn.Res _ => cap>=cost andalso paid=7+cost
               | Exn.Exn _ => cap<cost)
            val _ = require "direct G planning published names"
              (G.validation_revision g=revision)
          in (fresh,paid) end
        (* Both meters, hence all four entries, agree on outcome and on the
           paid prefix, also for a refusal. *)
        fun both cap =
          let val (a,pa) = one IntegerMeter cap
              val (b,pb) = one PolicyMeter cap
          in require "int and policy meters disagree"
            (pa=pb andalso
             (case (a,b) of
                (Exn.Res _,Exn.Res _) => true
              | (Exn.Exn x,Exn.Exn y) => same_error (x,y)
              | _ => false)) end
        val _ = List.app both [0,1,2,cost div 2,cost-1,cost,cost+1]
        (* A finite cap wider than int and Uncapped project to no int. *)
        val wide = IntInf.fromInt (valOf Int.maxInt)+5
        val _ = require "wide or Uncapped limit changed planning"
          (#2 (wide_meter (P.AtMost (wide+7)))=7+cost)
        val terms = G.mint_placeholder_terms g original
      in require "direct G refusal changed original naming snapshot"
        (List.map #1 terms=nodes) end)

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
        {construction_limits=graph_from_ints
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

  datatype original_owner = AOwner of A.work | WOwner of W.portfolio
  fun original_step (AOwner a) action = A.with_action a action
    | original_step (WOwner w) action = W.with_step w action
  (* A retired original refuses every new action. *)
  fun original_retired owner =
    (original_step owner (fn () => ()); false) handle _ => true
  fun original_lookup (AOwner a) args = A.plan_lookup_int a args
    | original_lookup (WOwner w) args = W.plan_lookup_int w args

  fun original_fixture invocation cap action =
    let
      val request : A.request =
        {construction_limits=graph_from_ints
           {import_limit=64,literal_limit=64,binder_limit=64,
            recipe_limits={template_limit=64,index_limit=64,
                           operand_limit=64,token_limit=64}},
         semantic_limits=semantic,work_limit=P.AtMost cap,
         native_limits={semantic_limits=semantic,import_limit=P.AtMost 64,
                        type_work_limit=P.AtMost 1312}}
      (* The owned application admits its fixed native programme of 1312
         Type units at construction. *)
      val (seed,_) = A.new_owned_boolean_application_metadata request
        {function=boolSyntax.negation,argument=boolSyntax.F}
      val {graph,root} = A.header_metadata seed
      (* Pending binding/header operations are permitted here. Do not call
         S.owner/S.goal or pretend that acquisition has published Ready. *)
      val held = ref NONE
      val answer = Exn.capture (fn () =>
        let val owner = if invocation then
              WOwner (W.begin_original (S.new_pending seed))
            else AOwner (A.claim_work seed)
            val _ = held := SOME owner
        in action owner end) ()
      val cleanup = Exn.capture (fn () =>
        ((case !held of SOME (AOwner a) => A.retire_work a
            | SOME (WOwner w) => W.close w | NONE => ());
         G.close_scope graph root)
        handle R.Limit => require "cleanup Limit on a live original"
          (case !held of SOME owner => original_retired owner
             | NONE => false)) ()
    in case answer of Exn.Exn primary => raise primary
      | Exn.Res value => (Exn.release cleanup;value) end

  fun original_success invocation = original_fixture invocation generous
    (fn owner =>
      (original_step owner (fn () =>
         let
           val base = R.empty_int () : int R.int_map
           val plan = original_lookup owner (base,0)
           val amount = #work (R.int_lookup_cost plan)
           val _ = require "original lookup payload"
             (R.int_lookup_value (base,plan)=NONE)
           val old = R.lookup_int (base,0,generous)
           val old_amount = #work (R.int_lookup_cost old)
         in require "original planner differs from the standalone plan cost"
           (amount=old_amount andalso R.int_lookup_value (base,old)=NONE)
         end);
       require "original lookup retired its Work"
         (not (original_retired owner))))

  (* Find the least cap that funds the fixture and one lookup step. One
     unit less, or only the step entry funded, the lookup propagates
     R.Limit and retires the original, which refuses every later action. *)
  fun original_failure invocation =
    let
      val empty = R.empty_int () : int R.int_map
      val cost = #work (R.int_lookup_cost (R.lookup_int (empty,0,generous)))
      fun lookup owner = ignore (original_lookup owner (empty,0))
      fun funds cap =
        (original_fixture invocation cap (fn owner =>
           original_step owner (fn () => lookup owner));true)
        handle R.Limit => false | Feedback.HOL_ERR _ => false
      fun search low high = if high-low <= 1 then high else
        let val middle = (low+high) div 2
        in if funds middle then search low middle else search middle high
        end
      val least = search 0 generous
      fun refused cap = original_fixture invocation cap (fn owner =>
        let val entered = ref false
            val no = limit (fn () => original_step owner (fn () =>
              (entered := true;lookup owner)))
        in require "original lookup refusal hid R.Limit or the step"
             (no andalso !entered);
           refuses_later (original_step owner) "original protocol retired"
        end)
    in refused (least-1);refused (least-cost) end

  (* Original invocation Work spends policy amounts on its own original
     allowance; an amount past that allowance retires it. *)
  fun original_policy_spend () = original_fixture true generous
    (fn AOwner _ => raise Fail "original fixture lacks its invocation Work"
      | owner as WOwner w =>
          (original_step owner (fn () => W.spend_policy w 1);
           require "original policy spend retired its Work"
             (not (original_retired owner));
           require "original policy spend past its allowance was accepted"
             ((original_step owner (fn () => W.spend_policy w generous);
               false) handle Feedback.HOL_ERR _ => true);
           require "exhausted original policy spend kept its Work"
             (original_retired owner)))

  fun run () =
    (test "Task50 R standalone/meter exact under/over" table_boundaries;
     test "Task50 R retains lookup and byte prefixes" rejected_prefixes;
     test "Task50 R finish reservations" reservations;
     test "Task50 W cumulative operations in all modes"
       (fn () => List.app cumulative modes);
     test "Task50 W cumulative lookups exact under/over and retire"
       (fn () => List.app lookup_boundary bounded_modes);
     test "Task50 original A/W planners match the standalone plan"
       (fn () => List.app original_success [false,true]);
     test "Task50 original A/W first Limit retires the original"
       (fn () => List.app original_failure [false,true]);
     test "Original policy spend admits and then exhausts its own Work"
       original_policy_spend;
     test "Task50 W placeholder planning and mint"
       (fn () => List.app naming modes);
     test "Task50 W rejected naming keeps G diagnostic and publishes none"
       (fn () => List.app naming_rejection bounded_modes);
     test "Task50 G standalone/meter exact diagnostics across boundaries"
       naming_diagnostics;
     test "Task50 G owned function child memo is cheaper"
       owned_function_child)
end
