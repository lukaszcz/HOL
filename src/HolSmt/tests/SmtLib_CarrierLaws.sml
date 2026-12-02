structure SmtLib_CarrierLaws :> SmtLib_CarrierLaws =
struct
  structure G = SmtReplayGraph
  structure P = SmtReplayProof
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  val ERR = Feedback.mk_HOL_ERR "SmtLib_CarrierLaws"
  datatype kind = NumForall | NumExists | BagForall | BagExists
  type count = {raw : IntInf.int,binder : IntInf.int,
                ann : IntInf.int,ty : IntInf.int}
  datatype syntax = Atom of Term.term
    | Application of Term.term * syntax * syntax
    | Abstraction of Term.term * Term.term * syntax
  type row = {kind : kind,fact : P.closed_fact}
  fun ordinal NumForall = 0
    | ordinal NumExists = 1 | ordinal BagForall = 2 | ordinal BagExists = 3
  fun fixed NumForall = HolSmtTheory.NUM_FORALL_TO_INT
    | fixed NumExists = HolSmtTheory.NUM_EXISTS_TO_INT
    | fixed BagForall = HolSmtTheory.BAG_FORALL_TO_INT
    | fixed BagExists = HolSmtTheory.BAG_EXISTS_TO_INT

  (* Type-tree weight walk used by prepare_with.  The caller's charging
     (tick), saturating plus, template bound, and the two kernel
     inspections are passed in, so every
     charge and refusal is that of the entry being prepared. *)
  fun type_weight_with {tick,plus,bounded,is_vartype,type_args} ty =
    let fun walk pending n =
          (tick ();case pending of [] => n | spine::more =>
            (tick ();case spine of [] => walk more n
             | current::rest =>
               let val n = plus n 1 val _ = bounded "law Type tree" n
                   val _ = tick ()
               in if is_vartype current then
                    (tick ();walk (rest::more) n)
                  else let val args = type_args current
                    val _ = tick () val _ = tick ()
                  in walk (args::rest::more) n end end))
        val _ = tick () val _ = tick ()
    in walk [[ty]] 0 end

  (* The operations in which the int, policy and native stock-law
     preparers differ: Work charging, the budget and cap comparisons, the
     refusals only the native contract makes, and the Graph and Proof
     calls.  The preparation walk below is the same for all three. *)
  type 'p prepare_ops =
    {name : string,
     spend : int -> unit,
     plus : IntInf.int -> IntInf.int -> IntInf.int,
     template_ok : IntInf.int -> bool,
     output_ok : IntInf.int -> bool,
     check_plan : {eq_raw : IntInf.int,eq_binder : IntInf.int,
                   ann : IntInf.int} -> unit,
     check_total : IntInf.int -> unit,
     fits_work : IntInf.int -> bool,
     reserve : kind -> IntInf.int -> unit,
     early_import : bool,
     plan_import : Term.term -> 'p,
     execute_import : 'p -> G.source,
     record_opened : G.node -> G.source,
     record_closed : G.node -> Thm.thm -> (Type.hol_type -> unit) ->
       P.closed_fact}

  fun prepare_with (ops : 'p prepare_ops) {needed,check_type} =
    let
      val {name,spend,plus,template_ok,output_ok,check_plan,
           check_total,fits_work,reserve,early_import,plan_import,
           execute_import,record_opened,record_closed} = ops
      fun tick () = spend 1
      fun bounded label n = if template_ok n then () else
        raise ERR name (label ^ " exceeds original template cap")
      (* The enum admits exactly four declarations, not arbitrary theorem
         DATA. Each supplied spine/comparison is billed before inspection. *)
      fun unique pending seen =
        (tick ();case pending of [] => [] | kind::rest =>
          let fun duplicate [] = false
                | duplicate (old::more) =
                    (tick ();kind = old orelse duplicate more)
              val _ = if duplicate seen then
                raise ERR name "duplicate requested stock law"
                else ()
              val _ = tick () val suffix = unique rest (kind::seen)
              val _ = tick ()
          in kind::suffix end)
      val kinds = unique needed []
      val _ = tick () val types = ref ([] : Type.hol_type list)
      fun skeleton term =
        let val _ = tick ()
        in if Term.is_comb term then
            let val (f,x) = Term.dest_comb term
                val left = skeleton f val right = skeleton x
                val _ = tick () val _ = tick ()
            in Application (term,left,right) end
           else if Term.is_abs term then
            let val (v,b) = Term.dest_abs term
                val body = skeleton b val _ = tick () val _ = tick ()
            in Abstraction (term,v,body) end
           else if Term.is_var term orelse Term.is_const term
             then (tick ();Atom term)
           else raise ERR name "unknown fixed law syntax"
        end
      fun size (Atom _) = (tick ();(1 : IntInf.int,1 : IntInf.int))
        | size (Application (_,a,b)) =
            let val (ar,ab) = size a val (br,bb) = size b val _ = tick ()
            in (plus 1 (plus ar br),plus 1 (plus ab bb)) end
        | size (Abstraction (_,_,b)) =
            let val (r,i) = size b val _ = tick ()
            in (plus 1 r,plus 2 i) end
      val type_weight = type_weight_with
        {tick = tick,plus = plus,bounded = bounded,
         is_vartype = Type.is_vartype,
         type_args = fn ty => #2 (Type.dest_type ty)}
      fun annotate term =
        let val _ = tick () val ty = Term.type_of term
            val weight = type_weight ty
            val _ = tick () val _ = tick () val _ = types := ty :: !types
        in weight end
      fun profile (Atom term) =
            let val t = annotate term val _ = tick ()
            in {raw = 1,binder = 1,ann = t,ty = t} : count end
        | profile (Application (term,a,b)) =
            let val x = profile a val y = profile b val t = annotate term
                val _ = tick ()
            in {raw = plus 1 (plus (#raw x) (#raw y)),
                binder = plus 1 (plus (#binder x) (#binder y)),
                ann = plus t (plus (#ann x) (#ann y)),ty = t} : count end
        | profile (Abstraction (term,variable,b)) =
            let val body = profile b val v = annotate variable
                val t = annotate term val _ = tick ()
            in {raw = plus 1 (#raw body),binder = plus 2 (#binder body),
                ann = plus t (plus v (#ann body)),ty = t} : count end
      fun plan kind =
        let val _ = tick () val theorem = fixed kind
            val term = Thm.concl theorem
            (* Fixed stock input only. term_size is theorem-free; its
               primitive full traversal is an explicit unclosed cost. *)
            val measured = Term.term_size term
            val _ = bounded "stock law raw" (IntInf.fromInt measured)
            val syntax = skeleton term val (r,b) = size syntax
            val _ = bounded "stock law raw" r
            val _ = bounded "stock law binder-inclusive" b
            val counts = profile syntax
            (* Import/opened/whole-anchor records preserve the complete law
               alpha shape. These are nominal full equation and EQ_MP
               inventories, not proof-operation-count or private G costs. *)
            val eq_raw = plus 3 (plus r r)
            val eq_binder = plus 3 (plus b b)
            val eq_ann = plus 9 (plus (#ann counts) (#ann counts))
            val _ = if output_ok eq_raw andalso output_ok eq_binder
              then () else raise ERR name
                "whole law bridge exceeds original output cap"
            val _ = check_plan {eq_raw = eq_raw,eq_binder = eq_binder,
                                ann = #ann counts}
            val equation = plus eq_raw (plus eq_binder eq_ann)
            val amount = plus r (plus b (plus (#ann counts)
              (plus equation (plus equation equation))))
            val _ = tick () val _ = tick ()
        in (kind,theorem,term,amount) end
      fun plans pending =
        (tick ();case pending of [] => [] | k::rest =>
          let val row = plan k val suffix = plans rest val _ = tick ()
          in row::suffix end)
      val plans = plans kinds
      fun total [] result = result
        | total ((_,_,_,amount)::rest) result =
            (tick ();total rest (plus result amount))
      val amount = total plans 0
      val _ = check_total amount
      val _ = if fits_work amount then () else
        raise ERR name "needed laws exhaust original Work"
      (* This lazy owner invokes prepare for one needed kind at a time.
         Fixed LawInstance ordinals 0..3 never overlap selected C/L
         LocalCarrier/ClosedRecord names. A second owner cannot reissue one
         and renew its allowance; global Work remains the original object. *)
      val _ = case kinds of [] => () | [kind] => reserve kind amount
        | _ => raise ERR name "private lazy preparation shape"
      (* The native entry plans every import before its Type policy runs;
         the others plan each import just before executing it. *)
      val staged = List.map (fn (kind,theorem,term,_) =>
        (kind,theorem,term,
         if early_import then SOME (plan_import term)
         else NONE)) plans
      (* Equality is Boolean: exact newly built schema types are admitted
         from known fixed Boolean constructors after the nominal debit. *)
      val _ = tick ()
      val bool_arrow = Type.mk_type ("fun",[Type.bool,Type.bool])
      val _ = tick ()
      val eq_type = Type.mk_type ("fun",[Type.bool,bool_arrow])
      val _ = List.app check_type (eq_type::bool_arrow:: !types)
      fun build [] = []
        | build ((kind,theorem,term,early)::rest) =
          let val _ = tick ()
              val prepared = case early of SOME prepared => prepared
                | NONE => plan_import term
              val source = execute_import prepared
              val opened = record_opened (#node source)
              val fact = record_closed (#node opened) theorem check_type
              val _ = tick ()
              val row = {kind = kind,fact = fact}
              val suffix = build rest val _ = tick ()
          in row::suffix end
    in build staged end

  fun prepare_inside work {needed,check_type} =
    let
      val _ = W.spend work 0
      val sources = W.original_sources work
      val graph = S.owning_graph sources val root = S.owning_scope sources
      val limits = W.semantic_limits work
      val ceiling = IntInf.fromInt (W.work_limit work)
      val cap = IntInf.fromInt (#template_limit limits)
      val output = IntInf.fromInt (#output_limit limits)
    in prepare_with
        {name = "prepare_inside",
         spend = fn n => W.spend work n,
         plus = fn a => fn b => IntInf.min (ceiling+1,a+b),
         template_ok = fn n => n <= cap,
         output_ok = fn n => n <= output,
         check_plan = fn _ => (),
         check_total = fn _ => (),
         fits_work = fn amount => amount <= IntInf.fromInt
           (W.work_limit work - #charged (W.audit work)),
         reserve = fn kind => fn amount =>
           let val token = W.reserve work
                 {role = W.LawInstance,ordinal = ordinal kind,
                  amount = IntInf.toInt amount}
           in W.consume work token (IntInf.toInt amount) end,
         early_import = false,
         plan_import = fn term => G.plan_import graph root
           (#template_limit limits) term,
         execute_import = G.execute_import,
         record_opened = fn node => G.record_opened_view graph root
           (#template_limit limits) node,
         record_closed = fn node => fn theorem => fn policy =>
           P.record_closed_from_import graph root
             {node = node,theorem = theorem,
              template_limit = #template_limit limits,check_type = policy}}
        {needed = needed,check_type = check_type}
    end
    handle primary => (W.close work;raise primary)

  fun find kind (rows : row list) =
    Option.map #fact (List.find (fn row => #kind row = kind) rows)
  fun kind_of {natural,universal} =
    case (natural,universal) of
      (true,true) => NumForall | (true,false) => NumExists
    | (false,true) => BagForall | (false,false) => BagExists

  (* Lazy per-kind cache over one original Work; a miss owns one action. *)
  type cache = (kind * row list) list ref
  fun cached work (cache : cache) kind prepare name =
    let
      val prepared = case List.find (fn (old,_) => old = kind) (!cache) of
          SOME (_,rows) => rows
        | NONE =>
          let val rows = W.with_step work prepare
              val _ = cache := (kind,rows) :: !cache
          in rows end
    in case find kind prepared of
         SOME fact => fact
       | NONE => raise ERR name "missing privately prepared stock law"
    end
    handle primary => (W.close work;raise primary)

  datatype owner = Owner of
    {work : W.portfolio,check_type : Type.hol_type -> unit,cache : cache}
  fun begin work {check_type} =
    Owner {work = work,check_type = check_type,cache = ref []}
  fun get (Owner {work,check_type,cache}) flags =
    let val kind = kind_of flags
    in cached work cache kind (fn () =>
         prepare_inside work {needed = [kind],check_type = check_type}) "get"
    end
  structure RP = SmtReplayResourcePolicy
  (* The policy preparer's operations; the native preparer reuses them with
     its own caps, checks and early import planning. *)
  fun policy_ops work graph root limits
      {cap,import_cap,early_import,check_plan,check_total} =
    {name = "laws_prepare_policy",
     spend = fn n => W.spend_policy work (IntInf.fromInt n),
     plus = fn a => fn b => RP.add_up_to (W.work_policy work) (a,b),
     template_ok = fn n => RP.allows cap n,
     output_ok = fn n => RP.allows (#output_limit limits) n,
     check_plan = check_plan,
     check_total = check_total,
     fits_work = fn amount => RP.allows (W.remaining_policy work) amount,
     reserve = fn kind => fn amount =>
       let val token = W.reserve_policy work
             {role = W.LawInstance,ordinal = ordinal kind,amount = amount}
       in W.consume_policy work token amount end,
     early_import = early_import,
     plan_import = fn term => G.plan_import_with_policy graph root
       import_cap term,
     execute_import = G.execute_import_with_policy,
     record_opened = fn node => G.record_opened_view_with_policy graph root
       cap node,
     record_closed = fn node => fn theorem => fn policy =>
       P.record_closed_from_import_with_policy graph root
         {node = node,theorem = theorem,
          template_limit = #template_limit limits,check_type = policy}}

  fun laws_prepare_policy work {needed,check_type} =
    let
      val _ = W.spend_policy work 0
      val sources = W.original_sources work
      val graph = S.owning_graph sources val root = S.owning_scope sources
      val limits = W.semantic_policy work
    in prepare_with
        (policy_ops work graph root limits
          {cap = #template_limit limits,import_cap = #template_limit limits,
           early_import = false,check_plan = fn _ => (),
           check_total = fn _ => ()})
        {needed = needed,check_type = check_type}
    end
    handle primary => (W.close work;raise primary)

  datatype policy_owner = PolicyOwner of
    {work : W.portfolio,check_type : Type.hol_type -> unit,cache : cache}
  fun begin_with_policy work {check_type} =
    PolicyOwner {work = work,check_type = check_type,cache = ref []}
  fun get_with_policy (PolicyOwner {work,check_type,cache}) flags =
    let val kind = kind_of flags
    in cached work cache kind (fn () =>
         laws_prepare_policy work {needed = [kind],check_type = check_type})
         "get_with_policy"
    end

  fun nl_min RP.Uncapped b=b
    | nl_min a RP.Uncapped=a
    | nl_min (RP.AtMost a)(RP.AtMost b)=RP.AtMost(IntInf.min(a,b))
  fun nl_prepare work contract {needed,check_type} =
    let
      val native = SmtReplayNativeContract.for_work contract
      val native_limits = #semantic_limits native
      val native_work = IntInf.fromInt (#type_work_limit native)
      val _ = W.spend_policy work 0
      val sources = W.original_sources work
      val graph = S.owning_graph sources val root = S.owning_scope sources
      val limits = W.semantic_policy work
      val cap = nl_min (#template_limit limits)
        (RP.AtMost (IntInf.fromInt (#template_limit native_limits)))
      val import_cap = nl_min (#template_limit limits)
        (RP.AtMost (IntInf.fromInt (#import_limit native)))
      fun check_plan {eq_raw,eq_binder,ann} =
        let val output = IntInf.fromInt (#output_limit native_limits)
            val _ = if eq_raw <= output andalso eq_binder <= output
              then () else raise ERR "native_law"
                "native stock law output exceeds original cap"
            (* Complete annotation vector, plus P's unique graph vector;
               whole-import anchoring adds no composite atom Type roots.
               The two fixed Boolean arrows have Type weights 5 and 3. *)
            val callback_forest = 2 * ann + 8
        in if callback_forest <= native_work then () else
             raise ERR "native_law"
               "native stock law callback forest exceeds Type work" end
      fun check_total amount =
        if amount <= native_work then () else
          raise ERR "native_law"
            "native stock law portfolio exceeds caller Type work"
    in prepare_with
        (policy_ops work graph root limits
          {cap = cap,import_cap = import_cap,early_import = true,
           check_plan = check_plan,check_total = check_total})
        {needed = needed,check_type = check_type}
    end
    handle primary => (W.close work;raise primary)

  (* The legacy owner is private and can only be populated by nl_prepare.
     Its single per-kind cache therefore retains actual native preflight. *)
  datatype native_policy_owner=NativePolicyOwner of
    {contract:SmtReplayNativeContract.contract,legacy:policy_owner}
  fun begin_native_with_policy work {native_contract,check_type}=
    NativePolicyOwner{contract=native_contract,
      legacy=begin_with_policy work {check_type=check_type}}
  fun get_native_with_policy_for expected
      (NativePolicyOwner{contract,legacy=PolicyOwner{cache,check_type,...}})
      flags=
    let val kind=kind_of flags
    in cached expected cache kind (fn()=>nl_prepare
         expected contract {needed=[kind],check_type=check_type})
         "native_law"
    end
end
