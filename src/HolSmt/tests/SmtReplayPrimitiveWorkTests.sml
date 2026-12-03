(* Prepared policy executions run exactly their native rule, return the
   expected theorem and are refused exactly below their cost; prepared
   Symmetry realizes binder and cloned-name premises and fixed names keep
   their Type identity. No top-level tests: the selftest runner calls
   run().

   The fixture follows selftest group 278. External
   callback order, Primary and caught reentry are covered by groups 35/49;
   these five prepared execution suffixes have no external callback. *)
structure SmtReplayPrimitiveWorkTests =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure P = SmtReplayProof
  structure NC = SmtReplayNativeContract
  structure RP = SmtReplayResourcePolicy
  structure R = ReplayRedblackPrivateWork

  fun require text yes = if yes then () else raise Fail text
  fun test label action =
    (testutils.tprint label; action (); testutils.OK ())
  val metadata : RP.semantic_policy =
    {input_limit=RP.Uncapped,output_limit=RP.Uncapped,
     template_limit=RP.Uncapped}
  val allowance : IntInf.int = 100000000

  (* Tree shape is observable through subsequent authentic plan costs.
     Compare ordinary updates with the literal planned programme across
     rotations, replacement, shared prefixes and persistent snapshots. *)
  fun ordinary_tables () =
    let
      fun integers key value (direct,planned) =
        let
          val pp = R.scope_plan_insert_int
            (R.new_scope_meter_with_policy
               {limit=RP.AtMost allowance,charged=ref 0})
            (planned,key)
          val next = R.put_int (direct,key,value)
          val expected = R.finish_int (planned,pp,value)
          val _ = require "ordinary map changed persistent contents"
            (R.list_int next = R.list_int expected)
          fun lookup k =
            let val a = R.lookup_int (next,k,allowance)
                val b = R.lookup_int (expected,k,allowance)
            in require "ordinary map changed lookup geometry/value"
              (R.int_lookup_cost a = R.int_lookup_cost b andalso
               R.int_lookup_value (next,a) =
                 R.int_lookup_value (expected,b)) end
          val _ = List.app lookup [key,~key,key+1,0,127,257]
        in (next,expected) end
      fun strings key (direct,planned) =
        let
          val dp = R.insert_string (direct,key,allowance)
          val pp = R.insert_string (planned,key,allowance)
          val _ = require "ordinary set changed insertion geometry"
            (R.string_insertion_cost dp = R.string_insertion_cost pp)
          val next = R.add_string (direct,key)
          val expected = R.finish_string (planned,pp)
          fun lookup k =
            let val a = R.lookup_string (next,k,allowance)
                val b = R.lookup_string (expected,k,allowance)
            in require "ordinary set changed lookup geometry/value"
              (R.string_lookup_cost a = R.string_lookup_cost b andalso
               R.string_lookup_value (next,a) =
                 R.string_lookup_value (expected,b)) end
          val _ = List.app lookup [key,"",key ^ "x","shared_prefix"]
        in (next,expected) end
      val ascending = List.tabulate (127,fn n => n)
      val keys = ascending @ List.rev ascending @
        List.tabulate (509,fn n => (n*53) mod 257)
      fun step (key,(maps,sets,saved)) =
        let
          val maps = integers key (List.length saved) maps
          val name = "shared_prefix_" ^ Int.toString key
          val sets = strings name sets
        in (maps,sets,(maps,sets)::saved) end
      val (_,_,saved) = List.foldl step
        ((R.empty_int (),R.empty_int ()),
         (R.empty_string (),R.empty_string ()),[]) keys
    in List.app (fn ((a,b),(c,d)) =>
      (require "ordinary update mutated a map snapshot"
         (R.list_int a = R.list_int b);
       require "ordinary update mutated a set snapshot"
         (R.member_string (c,"shared_prefix_5") =
          R.member_string (d,"shared_prefix_5")))) saved end

  (* Run BOTH cleanups even when the test, setup, or first cleanup raises;
     never mask the original exception with a cleanup failure. *)
  fun fixture action =
    let
      val g = G.new ()
      val r = G.root_scope g
      val held = ref (NONE : W.portfolio option)
      val outcome = Exn.capture (fn () =>
        let
          val s = S.new_with_policy g r RP.Uncapped
            {goal=boolSyntax.T,assumptions=[]}
          val w = W.begin_with_policy s
            {limits=metadata,work_limit=RP.AtMost allowance}
          val _ = held := SOME w
          val n = NC.capture w
            {semantic_limits={input_limit=1,output_limit=1,
               template_limit=8192},
             import_limit=1000000,type_work_limit=4000000}
        in action (g,r,w,n) end) ()
      val work_cleanup = Exn.capture (fn () =>
        case !held of NONE => () | SOME w => W.close w) ()
      val scope_cleanup = Exn.capture (fn () => G.close_scope g r) ()
    in case outcome of
         Exn.Exn primary => raise primary
       | Exn.Res value =>
           (Exn.release work_cleanup; Exn.release scope_cleanup; value)
    end

  fun fact g r proof =
    let
      val s = G.import_with_policy g r RP.Uncapped (Thm.concl proof)
      val v = G.record_opened_view_with_policy g r RP.Uncapped (#node s)
    in P.record_closed_from_import g r
      {node= #node v,theorem=proof,template_limit=8192,
       check_type=fn _ => ()}
    end

  fun block w n roots facts =
    let
      val f = P.prepare_scoped_original_realization_frontier_with_policy w
        {frame=SmtReplayOwnedScopeReceipt.root_with_policy w,roots=roots,
         additional_sources=[],closed_facts=facts,conversions=[]}
      val t = W.with_step w (fn () =>
        P.prepare_owned_realization_tables_with_policy w f)
      val p = W.with_step w (fn () =>
        P.prepare_native_realization_freeze_with_policy w
          {tables=t,contract=n,profiles=[],ordinal=0,check_type=fn _ => ()})
    in W.with_step w (fn () =>
      P.freeze_owned_realization_tables_with_policy w p)
    end

  datatype instruction = ReflexiveName | ApplyNamedArgument
                       | Symmetry | ClosedInst | Conjunction

  (* Preparing and executing are DISTINCT Work actions. All expected
     theorem construction and operand queries precede the native meter. *)
  fun prepare w b t opnode law instruction =
    W.with_step w (fn () => case instruction of
        ReflexiveName =>
          let
            val expected = Thm.REFL (P.name b t)
            val saved = P.prepare_primitive_with_policy w b
              (P.ReflexiveName t) []
          in (fn () => P.execute_primitive_with_policy w saved,expected) end
      | ApplyNamedArgument =>
          let
            val refl = P.execute_primitive_with_policy w
              (P.prepare_primitive_with_policy w b
                (P.ReflexiveName opnode) [])
            val expected = Thm.AP_THM (P.theorem b refl) (P.name b t)
            val saved = P.prepare_primitive_with_policy w b
              (P.ApplyNamedArgument t) [refl]
          in (fn () => P.execute_primitive_with_policy w saved,expected) end
      | Symmetry =>
          let
            val refl = P.execute_primitive_with_policy w
              (P.prepare_primitive_with_policy w b (P.ReflexiveName t) [])
            val expected = Thm.SYM (P.theorem b refl)
            val saved = P.prepare_primitive_with_policy w b P.Symmetry
              [refl]
          in (fn () => P.execute_primitive_with_policy w saved,expected) end
      | ClosedInst =>
          let
            val hole = Term.mk_var ("policy_work_schema_hole",Type.bool)
            val schema = Thm.REFL hole
            val substitution = [{redex=hole,residue=P.name b t}]
            val expected = Thm.INST substitution schema
            val saved = P.prepare_closed_named_inst_with_policy w b
              {substitution=substitution,theorem=schema}
          in (fn () => P.execute_closed_named_inst_with_policy w saved,
              expected) end
      | Conjunction =>
          let
            val edge = P.closed b law
            val proof = P.theorem b edge
            val expected = Thm.CONJ proof proof
            val saved = P.prepare_boolean_primitive_with_policy w b
              P.PolicyConjunction [edge,edge]
          in (fn () => P.execute_boolean_primitive_with_policy w saved,
              expected) end)

  fun same_theorem actual expected =
    let
      fun exact (a,b) = Term.compare (a,b) = EQUAL
      val a = Thm.tag actual
      val b = Thm.tag expected
    in exact (Thm.concl actual,Thm.concl expected) andalso
       ListPair.allEq exact (Thm.hyp actual,Thm.hyp expected) andalso
       Tag.dest_tag a = Tag.dest_tag b andalso
       Tag.axioms_of a = Tag.axioms_of b andalso
       Tag.dep_of a = Tag.dep_of b
    end

  val exhausted = "original cumulative work allowance exhausted"
  (* Spend `spend` inside the execution action, then execute. Returns
     whether the execution ran. A refusal precedes every native rule and
     retires the Work; `funded` inspects a successful execution. *)
  fun attempt instruction spend funded = fixture (fn (g,r,w,n) =>
    let
      val law = fact g r boolTheory.TRUTH
      val t = P.closed_node law
      val opnode = #node (G.import_with_policy g r RP.Uncapped
        boolSyntax.negation)
      val b = block w n [t,opnode] [law]
      val (execute,expected) = prepare w b t opnode law instruction
      val prior = Count.thm_count ()
      val outcome = Exn.capture (fn () => W.with_step w (fn () =>
        (W.spend_policy w spend;execute ()))) ()
      val after_count = Count.thm_count ()
    in case outcome of
        Exn.Res edge =>
          let
            val rule_count = case instruction of
                ReflexiveName => #REFL after_count - #REFL prior
              | ApplyNamedArgument => #AP_THM after_count - #AP_THM prior
              | Symmetry => #SYM after_count - #SYM prior
              | ClosedInst => #INST after_count - #INST prior
              | Conjunction => #CONJ after_count - #CONJ prior
            val _ = require "funded execution omitted its native rule"
              (rule_count=1 andalso #total after_count - #total prior=1
               andalso not (SmtTestWork.retired w))
          in funded (w,b,edge,expected);true end
      | Exn.Exn (Feedback.HOL_ERR detail) =>
          (require "Work refusal followed a native effect or kept Work"
             (Feedback.message_of detail=exhausted andalso
              after_count=prior andalso SmtTestWork.retired w);
           false)
      | Exn.Exn ReplayRedblackPrivateWork.Limit =>
          (require "name lookup refusal followed a native effect"
             (after_count=prior andalso SmtTestWork.retired w);
           false)
      | Exn.Exn primary => raise primary
    end)

  fun probe instruction = ignore (attempt instruction 0
    (fn (w,b,edge,expected) =>
      let
        (* A policy theorem query is paid separately. *)
        val proof = W.with_step w (fn () => P.theorem b edge)
      in require "execution changed exact Goal/Hyp/full Tag"
        (same_theorem proof expected) end))

  (* The largest prior spend that still funds the execution leaves no
     Work after it, one unit less leaves exactly one unit, and one unit
     more is refused (by the execution, or by the spend itself when the
     preparation already paid the whole execution). *)
  fun cutoff instruction =
    let
      fun funds spend = attempt instruction spend (fn _ => ())
      fun search low high = if high-low <= 1 then low else
        let val middle = (low+high) div 2
        in if funds middle then search middle high else search low middle
        end
      val _ = require "ample execution was refused" (funds 0)
      val most = search 0 (allowance+1)
      fun refuses_one w = (W.spend_policy w 1;false)
        handle Feedback.HOL_ERR detail =>
          Feedback.message_of detail=exhausted
      val exact = attempt instruction most (fn (w,_,_,_) =>
        require "funded execution left Work behind" (refuses_one w))
      val under = attempt instruction (most-1) (fn (w,_,_,_) =>
        require "execution charge depends on the balance"
          (not (refuses_one w) andalso refuses_one w))
    in require "prepared execution changed its funded cutoff"
      (exact andalso under andalso not (funds (most+1))) end

  (* The block CPC replay freezes for the int Work route, rooted at a
     variable of Type ty. *)
  fun named_block ty action =
    let
      val g = G.new ()
      val r = G.root_scope g
      val s = S.new g r 10000 {goal=boolSyntax.T,assumptions=[]}
      val w = W.begin s {limits=
        {input_limit=5,output_limit=1,template_limit=10000},
        work_limit=5000000}
      val outcome = Exn.capture (fn () =>
        let
          val node = #node (G.import g r 10000
            (Term.mk_var ("primitive_work_operand",ty)))
          val b = W.with_step w (fn () =>
            P.freeze_owned_realization_tables_plan w
              (P.prepare_owned_realization_tables w
                (P.prepare_original_realization_frontier_with_extras w
                  {roots=[node],additional_sources=[],closed_facts=[],
                   conversions=[]})))
        in action (g,w,b,node) end) ()
      val work_cleanup = Exn.capture (fn () => W.close w) ()
      val scope_cleanup = Exn.capture (fn () => G.close_scope g r) ()
    in case outcome of
         Exn.Exn primary => raise primary
       | Exn.Res value =>
           (Exn.release work_cleanup;Exn.release scope_cleanup;value)
    end

  (* Symmetry over a checked premise: a closed binder, a clone of a block
     name, shadowed same-name binders or an INST_TYPE binder. *)
  fun symmetry ty premise_of = named_block ty (fn (_,w,b,node) =>
    let
      val (premise,proof) = W.with_step w (fn () =>
        let val premise = premise_of (P.name b node)
            val edge = P.execute_primitive w
              (P.prepare_primitive w b P.Symmetry [P.checked b premise])
        in (premise,P.theorem b edge) end)
    in require "symmetry changed exact Goal/Hyp/full Tag"
      (same_theorem proof (Thm.SYM premise) andalso
       not (SmtTestWork.retired w)) end)

  (* Fixed-name Type identity: the block name keeps the node's own Type,
     and its REFL is exactly REFL of that name. *)
  fun authentic_type () =
    let fun nested 0 = Type.bool
          | nested n = Type.mk_type ("fun",[Type.bool,nested (n-1)])
    in named_block (nested 8) (fn (g,w,b,node) =>
      let
        val (variable,proof) = W.with_step w (fn () =>
          let val variable = P.name b node
              val edge = P.execute_primitive w
                (P.prepare_primitive w b (P.ReflexiveName node) [])
          in (variable,P.theorem b edge) end)
      in require "authentic identity changed its Type or endpoint"
        (Portable.pointer_eq (Term.type_of variable,G.type_of g node)
         andalso same_theorem proof (Thm.REFL variable) andalso
         not (SmtTestWork.retired w)) end)
    end
  (* A distinct but equal Type of the block name still has a fixed SYM. *)
  val distinct_type = Type.mk_vartype "'primitive_distinct"
  fun distinct_clone name =
    let val clone = Term.mk_var (#1 (Term.dest_var name),
          Type.mk_vartype "'primitive_distinct")
    in require "clone shares the block name's Type"
         (not (Portable.pointer_eq (Term.type_of name,Term.type_of clone)));
       Thm.REFL clone end
  (* The checked gate refuses a block name at a wrong Type. *)
  fun wrong_type () = named_block Type.bool (fn (_,w,b,node) =>
    let
      val refused = (W.with_step w (fn () =>
          let val name = #1 (Term.dest_var (P.name b node))
              val wrong = Term.mk_var (name,Type.mk_type
                ("fun",[Type.bool,Type.bool]))
          in ignore (P.checked b (Thm.REFL wrong)) end);NONE)
        handle Feedback.HOL_ERR err => SOME (Feedback.message_of err)
    in require "wrong Type entered the fixed proof block"
      (refused=SOME "unowned compact variable" andalso
       SmtTestWork.retired w) end)
  (* Preparation keeps its owning action's own exception. *)
  exception Primary of unit ref
  fun keeps_primary () = named_block Type.bool (fn (_,w,b,node) =>
    let
      val token = ref ()
      val kept = (W.with_step w (fn () =>
          (ignore (P.prepare_primitive w b (P.ReflexiveName node) []);
           raise Primary token));false)
        handle Primary actual => Portable.pointer_eq (actual,token)
    in require "fixed preparation replaced Primary or kept Work"
      (kept andalso SmtTestWork.retired w) end)

  fun identity name ty =
    let val v = Term.mk_var (name,ty) in Term.mk_abs (v,v) end
  fun closed_binder _ = Thm.REFL (identity "primitive_bound" Type.bool)
  fun cloned_name name =
    let val clone = Term.mk_var (Term.dest_var name)
    in require "clone is the block name itself"
         (not (Portable.pointer_eq (name,clone)));
       Thm.REFL clone end
  fun shadowed _ =
    let val a = Term.mk_var ("primitive_shadow",Type.alpha)
        val c = Term.mk_var ("primitive_shadow",Type.bool)
    in Thm.REFL (Term.mk_abs (a,Term.mk_abs (c,c))) end
  fun instantiated _ = Thm.INST_TYPE [{redex=Type.alpha,residue=Type.bool}]
    (Thm.REFL (identity "primitive_lazy" Type.alpha))

  fun run () =
    let
      val outcome = Exn.capture (fn () =>
        (Count.counting_thms true;
         test "Ordinary fixed tables retain exact later plan costs"
           ordinary_tables;
         test "Prepared named REFL executes its exact native rule"
           (fn () => probe ReflexiveName);
         test "Prepared named AP_THM executes its exact native rule"
           (fn () => probe ApplyNamedArgument);
         test "Prepared policy symmetry executes its exact native rule"
           (fn () => probe Symmetry);
         test "Prepared closed named INST executes its exact native rule"
           (fn () => probe ClosedInst);
         test "Prepared policy boolean executes its exact native rule"
           (fn () => probe Conjunction);
         test "Prepared executions are refused exactly below their cost"
           (fn () => List.app cutoff
              [ReflexiveName,ApplyNamedArgument,Symmetry,ClosedInst,
               Conjunction]);
         test "Symmetry realizes a closed binder premise"
           (fn () => symmetry Type.bool closed_binder);
         test "Symmetry realizes an equal-name cloned premise"
           (fn () => symmetry Type.bool cloned_name);
         test "Symmetry realizes shadowed same-name binders"
           (fn () => symmetry Type.bool shadowed);
         test "Symmetry realizes an INST_TYPE binder premise"
           (fn () => symmetry Type.bool instantiated);
         test "Fixed-name REFL keeps the authentic Type" authentic_type;
         test "Distinct equal Type reaches the fixed SYM"
           (fn () => symmetry distinct_type distinct_clone);
         test "Checked gate refuses a block name at a wrong Type"
           wrong_type;
         test "Fixed preparation keeps the owning action's exception"
           keeps_primary)) ()
      val _ = Count.counting_thms false
    in Exn.release outcome end
end
