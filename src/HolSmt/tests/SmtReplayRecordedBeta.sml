structure SmtReplayRecordedBeta :> SmtReplayRecordedBeta =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure F = SmtReplayFocusAdmission
  val _ = SmtReplayFocusAdmission.describe_for
  fun ERR message = Feedback.mk_HOL_ERR "SmtReplayRecordedBeta" "beta" message
  type request =
    {graph : G.graph,scope : G.scope,sources : S.sources,
     work : W.portfolio,ordinal : int,redex : G.closure_child,
     check_type : Type.hol_type -> unit,scope_opened : G.scope -> unit}
  type admitted_request =
    {graph : G.graph,scope : G.scope,sources : S.sources,
     work : W.portfolio,ordinal : int,admission : F.focus,
     check_type : Type.hol_type -> unit,scope_opened : G.scope -> unit}
  type size = {raw : int,binder : int,types : int}
  datatype recipe =
      Retain of G.node
    | Insert
    | Apply of G.node * bool * recipe * recipe
    | Lambda of G.node * bool * G.binder_closure * recipe
  (* Discovered redex and the reservation paid for its reduct. *)
  type discovery =
    {source : G.node,operand : G.node,recipe : recipe,
     annotations : Type.hol_type list,entitlement : W.entitlement,
     footprint : int}
  datatype plan = Plan of
    {request : request,output_limit : int,discovery : discovery}
  datatype conversion = Conversion of
    {source : G.node,target : G.node,theorem : Thm.thm}
  (* Extra exact limits of the policy half; the finite half admits all. *)
  type admits =
    {source : int -> bool,output : int -> bool,template : int -> bool}
  val unlimited : admits =
    {source = fn _ => true,output = fn _ => true,template = fn _ => true}

  fun plus limit (a,b) =
    if a > limit orelse b > limit orelse a > limit-b then
      raise ERR "prospective syntax/type budget exhausted"
    else a+b
  fun sum limit values = List.foldl (fn (n,a)=>plus limit (n,a)) 0 values
  fun check maximum type_maximum ({raw,binder,types} : size) =
    if raw<=maximum andalso binder<=maximum andalso types<=type_maximum
    then ()
    else raise ERR "prospective syntax/type budget exhausted"

  (* The type getter is discovery, not a policy or proof callback. Each child
     and association is charged before descent. Getter allocation is not
     thereby a whole private-kernel cost bound. *)
  fun weight charge limit ty =
    (charge 1;
     if Type.is_vartype ty then 1
     else
       let val {Args,...}=Type.dest_thy_type ty
           fun next [] total = total
             | next (x::xs) total =
                 (charge 1;
                  next xs (plus limit (total,weight charge limit x)))
       in next Args 1 end)

  fun copied charge (size : size) lists =
    (charge (#types size);List.concat lists)

  fun inspect (graph,scope,charge) maximum annotation_maximum root =
    let
      val memo=ref (Redblackmap.mkDict Int.compare)
      fun walk child =
        let
          val _=charge 1
          val node=G.closure_child_node graph scope child
          val id=G.node_id node
        in
          case Redblackmap.peek (!memo,id) of
            SOME answer=>answer
          | NONE=>
              let
                val ty=G.type_of graph node
                val t=weight charge annotation_maximum ty
                val result=case G.view graph node of
                    G.Variable _=>({raw=1,binder=1,types=t},[ty])
                  | G.Constant _=>({raw=1,binder=1,types=t},[ty])
                  | G.Application _=>
                      let val (f,x)=
                            G.closure_application_children graph scope child
                          val (fs,ft)=walk f val (xs,xt)=walk x
                          val size : size=
                            {raw=sum maximum [1,#raw fs,#raw xs],
                             binder=sum maximum [1,#binder fs,#binder xs],
                             types=sum annotation_maximum
                               [t,#types fs,#types xs]}
                      in (size,copied charge size [[ty],ft,xt]) end
                  | G.AdmittedBinder _=>
                      let val closure=G.closure_child_binder graph scope child
                          val data=G.binder_closure_data graph scope closure
                          val binder_ty=G.type_of graph (#binder data)
                          val bt=weight charge annotation_maximum binder_ty
                          val (bs,ts)=
                            walk (G.binder_closure_body graph scope closure)
                          val size : size=
                            {raw=plus maximum (1,#raw bs),
                             binder=plus maximum (2,#binder bs),
                             types=sum annotation_maximum [t,bt,#types bs]}
                      in (size,copied charge size [[ty,binder_ty],ts]) end
                  | G.OpaqueRetained=>
                      raise ERR "unrecorded opaque beta syntax"
                val _=check maximum annotation_maximum (#1 result)
                val _=memo:=Redblackmap.insert (!memo,id,result)
              in result end
        end
    in walk root end

  (* Substitution recipe of the body: `bound` is replaced by the operand
     while no inner binder of the same node shadows it. *)
  fun plan_recipe (graph,scope,charge) maximum allowance bound
      (arg_size,arg_types) body =
    let
      val memo=ref (Redblackmap.mkDict
        (fn ((a,b),(c,d))=>case Int.compare (a,c) of
            EQUAL=>if b=d then EQUAL else if b then GREATER else LESS
          | answer=>answer))
      fun plan child enabled =
        let
          val _=charge 1
          val node=G.closure_child_node graph scope child
          val key=(G.node_id node,enabled)
        in case Redblackmap.peek (!memo,key) of
            SOME answer=>answer
          | NONE=>
            let
              val ty=G.type_of graph node
              val t=weight charge allowance ty
              val answer=
                if enabled andalso node=bound then (Insert,arg_size,arg_types)
                else case G.view graph node of
                  G.Variable _=>(Retain node,{raw=1,binder=1,types=t},[ty])
                | G.Constant _=>(Retain node,{raw=1,binder=1,types=t},[ty])
                | G.Application _=>
                    let val (f,x)=
                          G.closure_application_children graph scope child
                        val (fr,fs,ft)=plan f enabled
                        val (xr,xs,xt)=plan x enabled
                        val size : size=
                          {raw=sum maximum [1,#raw fs,#raw xs],
                           binder=sum maximum [1,#binder fs,#binder xs],
                           types=sum allowance [t,#types fs,#types xs]}
                    in (Apply (node,enabled,fr,xr),size,
                        copied charge size [[ty],ft,xt]) end
                | G.AdmittedBinder _=>
                    let val inner=G.closure_child_binder graph scope child
                        val inner_bound= #binder
                          (G.binder_closure_data graph scope inner)
                        val binder_ty=G.type_of graph inner_bound
                        val bt=weight charge allowance binder_ty
                        val nested=G.binder_closure_body graph scope inner
                        val (br,bs,ts)=plan nested
                          (enabled andalso inner_bound<>bound)
                        val size : size=
                          {raw=plus maximum (1,#raw bs),
                           binder=plus maximum (2,#binder bs),
                           types=sum allowance [t,bt,#types bs]}
                    in (Lambda (node,enabled,inner,br),size,
                        copied charge size [[ty,binder_ty],ts]) end
                | G.OpaqueRetained=>raise ERR "unrecorded beta body"
              val (_,size,_)=answer
              val _=check maximum allowance size
              val _=charge 1
              val _=memo:=Redblackmap.insert (!memo,key,answer)
            in answer end
        end
    in plan body true end

  fun discover {graph,scope,charge,reserve,ordinal,redex,source_limit,
                allowance,limits : W.limits,allows : admits} : discovery =
    let
      val _=charge 1
      val _=if ordinal>=0 then () else raise ERR "negative stage ordinal"
      val source=G.closure_child_node graph scope redex
      fun admitted metric =
        case G.unfolded_nodes graph metric source_limit source of
            SOME size=>
              if size<=source_limit andalso #source allows size then ()
              else raise ERR "cached input syntax exceeds original cap"
          | NONE=>raise ERR "cached input syntax is unknown"
      val _=admitted G.RawNodes
      val _=admitted G.BinderInclusiveNodes
      val (lambda,arg)=G.closure_application_children graph scope redex
      val closure=G.closure_child_binder graph scope lambda
      val bound= #binder (G.binder_closure_data graph scope closure)
      val operand=G.closure_child_node graph scope arg
      val walk=(graph,scope,charge)
      val (input_size,input_types)=inspect walk source_limit allowance redex
      val inserted=inspect walk source_limit allowance arg
      val maximum= #output_limit limits
      val (recipe,output_size,output_types)=plan_recipe walk maximum
        allowance bound inserted (G.binder_closure_body graph scope closure)
      fun within admits ({raw,binder,...} : size)=
        if admits raw andalso admits binder then () else
          raise ERR "prospective syntax/type budget exhausted"
      val _=within (#output allows) output_size
      val result_ty=G.type_of graph source
      val t=weight charge allowance result_ty
      val template= #template_limit limits
      val equality_size : size=
        {raw=sum template [3,#raw input_size,#raw output_size],
         binder=sum template [3,#binder input_size,#binder output_size],
         types=sum allowance
           [6,t,t,t,#types input_size,#types output_size]}
      val _=check template allowance equality_size
      val alignment_size : size=
        {raw=sum template [3,#raw output_size,#raw output_size],
         binder=sum template [3,#binder output_size,#binder output_size],
         types=sum allowance
           [6,t,t,t,#types output_size,#types output_size]}
      val _=check template allowance alignment_size
      val _=List.app (within (#template allows))
        [equality_size,alignment_size]
      fun extent ({raw,binder,types} : size)=
        sum allowance [raw,binder,types]
      (* The named reservation is charged ONCE and consumed ONCE.
         Build/control debits below are separate retained-step visits. *)
      val footprint=sum allowance
        [extent output_size,extent equality_size,extent alignment_size,
         extent equality_size]
      val entitlement=reserve footprint
      (* Admit the entire repeated annotation/list portfolio BEFORE
         future type constructors, policies or public beta/ALPHA. *)
      val _=charge (sum allowance
        [#types input_size,#types output_size,#types equality_size,
         #types alignment_size,#types equality_size])
      val partial=Type.mk_type ("fun",[result_ty,Type.bool])
      val header=[Type.bool,partial,Type.mk_type ("fun",[result_ty,partial])]
      val annotations=List.concat
        [input_types,output_types,header,input_types,output_types,
         header,output_types,output_types,header,input_types,output_types]
    in {source=source,operand=operand,recipe=recipe,annotations=annotations,
        entitlement=entitlement,footprint=footprint} end

  (* Builds the reduct graph and its beta theorem; on failure the scopes
     opened here are closed again. *)
  fun construct {graph,scope,check_type,scope_opened,charge,ceiling,
                 output_limit}
      ({source,operand,recipe,annotations,...} : discovery) =
    let
      val frames=ref ([] : G.scope list)
      fun opened parent bindings =
        let val frame=G.new_scope graph parent bindings
            val _=frames:=frame :: !frames
            val _=scope_opened frame
        in frame end
      fun mapped [] _ = NONE
        | mapped ((old,new)::rest) node =
            (charge 1;if old=node then SOME new else mapped rest node)
      val next_env=ref 0
      val built=ref (Redblackmap.mkDict
        (fn ((a,b,c,d),(e,f,h,i))=>
          case Int.compare (a,e) of EQUAL=>
            (case Int.compare (b,f) of EQUAL=>
              (case Int.compare (c,h) of EQUAL=>Int.compare (d,i)
                | answer=>answer) | answer=>answer) | answer=>answer))
      fun build current env_id env retained =
        let
          val _=charge 1
          val (node_id,mode)=case retained of
              Retain node=>(G.node_id node,0)
            | Insert=>(~1,1)
            | Apply (node,enabled,_,_)=>(G.node_id node,
                if enabled then 2 else 3)
            | Lambda (node,enabled,_,_)=>(G.node_id node,
                if enabled then 2 else 3)
          val key=(node_id,mode,G.scope_id current,env_id)
        in case Redblackmap.peek (!built,key) of
            SOME node=>node
          | NONE=>
              let
                val node=case retained of
                    Retain node=>(case mapped env node of SOME new=>new
                      | NONE=>node)
                  | Insert=>operand
                  | Apply (_,_,f,x)=>
                      let val f=build current env_id env f
                          val x=build current env_id env x
                      in G.application graph current (f,x) end
                  | Lambda (_,_,closure,body)=>
                      let val data=G.binder_closure_data graph scope closure
                          val frame=opened current []
                          val binder=G.fresh_bound_variable graph frame
                            (#binder_term data)
                          (* Subsequent checked rules re-import the NEW
                             body syntax. Bind its canonical spelling, not
                             the old binder alias (which may now be free in
                             an inserted operand). Graph-ID substitution
                             below still maps the original bound node. *)
                          val canonical=G.representative graph binder
                          val body_frame=opened frame [(canonical,binder)]
                          val _=charge 1
                          val token=plus ceiling (!next_env,1)
                          val _=next_env:=token
                          val body=build body_frame token
                            ((#binder data,binder)::env) body
                      in G.recorded_abstraction graph current output_limit
                          {binder=binder,body=body,body_frame=body_frame} end
                val _=built:=Redblackmap.insert (!built,key,node)
              in node end
        end
      fun reduce () =
        let
          val _=List.app check_type annotations
          val target=build scope 0 [] recipe
          val primitive=Thm.BETA_CONV (G.representative graph source)
          val (_,actual)=boolSyntax.dest_eq (Thm.concl primitive)
          val align=Thm.ALPHA actual (G.representative graph target)
          val theorem=Thm.TRANS primitive align
          val _=if null (Thm.hyp theorem) andalso
                   Tag.dest_tag (Thm.tag theorem)=([],[]) then ()
                else raise ERR "beta Hyp/tag mismatch"
        in Conversion {source=source,target=target,theorem=theorem} end
    in reduce ()
       handle primary =>
         (List.app (fn frame=>G.close_scope graph frame handle _=>())
            (!frames);
          raise primary)
    end

  fun prepare_internal source_limit
      (request as {graph,scope,work,ordinal,redex,...} : request) =
    W.with_step work (fn () =>
      let val limits=W.semantic_limits work
      in Plan {request=request,output_limit= #output_limit limits,
          discovery=discover {graph=graph,scope=scope,charge=W.spend work,
            reserve=fn amount=>W.reserve work
              {role=W.LocalCarrier,ordinal=ordinal,amount=amount},
            ordinal=ordinal,redex=redex,
            source_limit=getOpt (source_limit,#input_limit limits),
            allowance=W.work_limit work,limits=limits,allows=unlimited}}
      end)

  fun prepare request = prepare_internal NONE request
  fun prepare_admitted
      ({graph,scope,sources,work,ordinal,admission,check_type,scope_opened}
       : admitted_request) =
    let val d = F.describe_for
          {graph = graph,scope = scope,sources = sources,work = work} admission
    in prepare_internal (SOME (#source_limit d))
      {graph = graph,scope = scope,sources = sources,work = work,
       ordinal = ordinal,redex = #child d,check_type = check_type,
       scope_opened = scope_opened} end

  fun execute (Plan {request={graph,scope,work,check_type,scope_opened,...},
                     output_limit,discovery}) =
    W.with_step work (fn () =>
      (W.consume work (#entitlement discovery) (#footprint discovery);
       construct {graph=graph,scope=scope,check_type=check_type,
         scope_opened=scope_opened,charge=W.spend work,
         ceiling=W.work_limit work,output_limit=output_limit} discovery))

  fun endpoints (Conversion conversion) = conversion
  structure RP = SmtReplayResourcePolicy
  structure NativeContract = SmtReplayNativeContract
  type native_budget = NativeContract.contract
  val native_budget_for = NativeContract.for_work

  fun native_source_limit
      (budget:NativeContract.limits) category =
    let val {semantic_limits,...} = budget
    in case category of
        F.Original => #input_limit semantic_limits
      | F.Generated => #output_limit semantic_limits
      | F.Auxiliary => #template_limit semantic_limits
    end

  type policy_request =
    {graph:G.graph,scope:G.scope,sources:S.sources,work:W.portfolio,
     ordinal:int,redex:G.closure_child,native_budget:native_budget,
     check_type:Type.hol_type -> unit,scope_opened:G.scope -> unit}
  type policy_admitted_request =
    {graph:G.graph,scope:G.scope,sources:S.sources,work:W.portfolio,
     ordinal:int,admission:F.policy_focus,native_budget:native_budget,
     check_type:Type.hol_type -> unit,scope_opened:G.scope -> unit}
  datatype policy_plan = PolicyPlan of
    {request:policy_request,output_limit:int,discovery:discovery}
  type policy_conversion = conversion

  fun prepare_admitted_with_policy
      ({graph,scope,sources,work,ordinal,admission,native_budget,
        check_type,scope_opened}
       : policy_admitted_request) =
    let
      val d = F.describe_with_policy_for
        {graph = graph,scope = scope,sources = sources,work = work} admission
      val request : policy_request =
        {graph = graph,scope = scope,sources = sources,work = work,
         ordinal = ordinal,redex = #child d,native_budget = native_budget,
         check_type = check_type,scope_opened = scope_opened}
    in W.with_step work (fn () =>
      let
        val native=native_budget_for native_budget
        val limits= #semantic_limits native
        val policy=W.semantic_policy work
        fun allows limit size=RP.allows limit (IntInf.fromInt size)
      in PolicyPlan {request=request,output_limit= #output_limit limits,
          discovery=discover {graph=graph,scope=scope,
            charge=fn n=>W.spend_policy work (IntInf.fromInt n),
            reserve=fn amount=>W.reserve_policy work
              {role=W.LocalCarrier,ordinal=ordinal,
               amount=IntInf.fromInt amount},
            ordinal=ordinal,redex= #child d,
            source_limit=native_source_limit native (#category d),
            allowance= #type_work_limit native,limits=limits,
            allows={source=allows (#source_limit d),
              output=allows (#output_limit policy),
              template=allows (#template_limit policy)}}}
      end) end

  fun execute_with_policy (PolicyPlan {request={graph,scope,work,check_type,
        scope_opened,native_budget,...},output_limit,discovery}) =
    W.with_step work (fn () =>
      (W.consume_policy work (#entitlement discovery)
         (IntInf.fromInt (#footprint discovery));
       construct {graph=graph,scope=scope,check_type=check_type,
         scope_opened=scope_opened,
         charge=fn n=>W.spend_policy work (IntInf.fromInt n),
         ceiling= #type_work_limit (native_budget_for native_budget),
         output_limit=output_limit} discovery))

  val endpoints_with_policy = endpoints

end
