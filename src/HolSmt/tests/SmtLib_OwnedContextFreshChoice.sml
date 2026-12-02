(* Exact stock variant name selection from authentic per-proof Hyp origins.
   This module issues DATA only, not a variable/closure/proof entitlement. *)
structure SmtLib_OwnedContextFreshChoice :> SmtLib_OwnedContextFreshChoice =
struct
  structure G=SmtReplayGraph
  structure W=SmtReplayInvocationWork
  structure P=SmtReplayProof
  structure C=SmtLib_OwnedNamedContextSeeds
  structure Scope=SmtReplayOwnedScopeReceipt
  val _=SmtReplayProof.prepare_source_condition_freshness_origins
  val _=SmtReplayProof.prepare_source_condition_binder_origins
  val _=SmtLib_OwnedNamedContextSeeds.prepare_context_origin_metadata
  val ERR=Feedback.mk_HOL_ERR "SmtLib_OwnedContextFreshChoice"
  datatype choice=Choice of
    {evidence:P.source_condition_evidence,proof:P.source_freshness_origins,
     origins:C.context_origin_metadata list,
     frame:Scope.receipt,name:string,ty:Type.hol_type}
  fun protect work operation=operation()handle primary=>
    (W.close work;raise primary)
  fun prepare_existential work {evidence,context}=
    protect work(fn()=>
    let
      val proof=P.prepare_source_condition_freshness_origins work evidence
      val pd=P.source_condition_freshness_origins_for work proof
      val binders=P.prepare_source_condition_binder_origins work evidence
      val bd=P.source_condition_binder_origins_for work binders
      (* Each exact unknown proof origin must be resolved by the genuine
         matching origin slice, never the aggregate whole-Gamma variables. *)
      val origins=List.map
        (C.prepare_context_origin_metadata work context)(#unknown pd)
    in W.with_step work(fn()=>
      let
        fun tick n=W.spend work n
        fun append [] all=all
          | append(v::rest)all=(tick 1;v::append rest all)
        val variables=List.foldl(fn(origin,all)=>
          let val d=C.context_origin_metadata_for work origin
              val values=case #variables d of SOME values=>values | NONE=>
                raise ERR "prepare_existential"
                  "actual proof origin FV remains unknown"
          in append values all end)(#variables pd)origins
        fun first_exists path term=
          (tick 1;if boolSyntax.is_imp_only term then
             let val(ant,body)=boolSyntax.dest_imp_only term
             in if boolSyntax.is_exists ant then
                  (path@[0,1,1],#1(boolSyntax.dest_exists ant))
                else first_exists(path@[1])body end
           else raise ERR "prepare_existential"
             "actual implication spine has no existential antecedent")
        val statement= #statement pd
        val(statement,path)=if boolSyntax.is_eq statement then
              let val(a,b)=boolSyntax.dest_eq statement
              in if Term.is_const b andalso Term.same_const b boolSyntax.T
                   then (a,[0,1])else (statement,[])end
            else (statement,[])
        val(route,emitted)=first_exists path statement
        val original=case List.find(fn(path,_,actual)=>
            (tick(length path+length route+1);
             path=route andalso Term.term_eq actual emitted))
            (#binders bd)of
            SOME(_,variable,_)=>variable
          | NONE=>raise ERR "prepare_existential"
              "missing actual lexical binder origin"
        val(base,_)=Term.dest_var original
        val ty=Term.type_of emitted
        (* Public Term.variant owns the exact signature-name test. The
           restored kernel does not export its private signature table.
           Pay both temporary native VARIABLE construction footprints and
           repeated actual type annotations before these native effects. *)
        fun type_weight current=
          (tick 1;if Type.is_vartype current then
             (tick(String.size(Type.dest_vartype current));1)
           else let val {Thy,Tyop,Args}=Type.dest_thy_type current
                val _=tick(String.size Thy+String.size Tyop)
             in 1+List.foldl(fn(arg,all)=>all+type_weight arg)0 Args end)
        val weight=type_weight ty
        val _=List.app(fn variable=>
          let val(name,_)=Term.dest_var variable
          in tick(String.size name+1)end)variables
        val _=tick(String.size base+1)
        val _=tick(4+2*weight+2)
        val native=Term.mk_var(base,ty)
        val selected=Term.variant variables native
        val(name,_)=Term.dest_var selected
      in Choice {evidence=evidence,proof=proof,origins=origins,
          frame= #frame pd,name=name,ty=ty} end)
    end)
  fun describe_for (Choice {frame,name,ty,...})=
    {frame=frame,name=name,ty=ty}
  datatype antecedent_plan=AntecedentPlan of
    {argument:P.source_condition_argument_plan,available:bool ref}
  fun prepare_antecedent expected (Choice {evidence,frame,name,ty,...})
      {check_type}=
    protect expected(fn()=>
      let val d=Scope.description_for frame
          val argument=P.prepare_source_condition_exists_argument expected
            {evidence=evidence,frame=frame,caller= #scope d,name=name,
             ty=ty,check_type=check_type}
      in AntecedentPlan {argument=argument,available=ref true} end)
  fun execute_antecedent expected (AntecedentPlan {argument,available})=
    protect expected(fn()=>
      (if !available then ()else raise ERR "execute_antecedent"
         "antecedent plan already consumed";
       available:=false;
       let
         val ready=P.admit_source_condition_exists_argument expected
           argument
         val quoted=P.source_condition_argument_ready_for expected ready
         val child=W.with_step expected(fn()=>
           let
             val d=Scope.description_for (#frame quoted)
             val graph= #graph d val scope= #scope d
             (* Whole prospective P grammar and all type policies have
                completed BEFORE either native/graph VARIABLE effect. *)
             val _=W.spend expected 2
             val variable=Term.mk_var(#name quoted,#ty quoted)
             val node=G.variable graph scope G.Generated variable
           in G.closure_root graph scope node end)
       in P.execute_source_condition_exists_argument expected
           {ready=ready,argument=child} end))

  datatype canonical_plan=CanonicalPlan of
    {raw:P.source_canonical_plan,available:bool ref}
  fun prepare_canonical_exists expected {state,context,check_type}=
    protect expected(fn()=>
      let val evidence=P.source_canonical_current_for expected state
          (* Retain all original proof/row/lexical provenance. The current
             DATA shadow additionally supplies the stock destructor stem. *)
          val Choice {proof,origins,...}=
            prepare_existential expected{evidence=evidence,context=context}
          val syntax=P.source_canonical_syntax_for expected state
          val(name,ty)=W.with_step expected(fn()=>
            let fun tick n=W.spend expected n
                val pd=P.source_condition_freshness_origins_for expected proof
                fun append [] all=all
                  | append(v::rest)all=(tick 1;v::append rest all)
                val variables=List.foldl(fn(origin,all)=>
                  let val d=C.context_origin_metadata_for expected origin
                      val values=case #variables d of SOME values=>values
                        | NONE=>raise ERR "canonical_exists"
                            "actual Hyp FV remains unknown"
                  in append values all end)(#variables pd)origins
                val(ant,_)=boolSyntax.dest_imp_only(#statement syntax)
                val(v,_)=boolSyntax.dest_exists ant
                val(base,ty)=Term.dest_var v
                fun type_weight current=
                  (tick 1;if Type.is_vartype current then
                     (tick(String.size(Type.dest_vartype current));1)
                   else let val {Thy,Tyop,Args}=Type.dest_thy_type current
                            val _=tick(String.size Thy+String.size Tyop)
                        in 1+List.foldl(fn(t,n)=>n+type_weight t)0 Args end)
                val weight=type_weight ty
                val _=List.app(fn variable=>
                  let val(old,_)=Term.dest_var variable
                  in tick(String.size old+1)end)variables
                val _=tick(String.size base+1)
                val _=tick(4+2*weight+2)
                val native=Term.mk_var(base,ty)
                val selected=Term.variant variables native
                val(name,_)=Term.dest_var selected
            in(name,ty)end)
          val raw=P.prepare_source_canonical_future expected
            {state=state,operation=P.CanonicalExists,
             quotations=[(name,ty)],check_type=check_type}
      in CanonicalPlan {raw=raw,available=ref true} end)
  fun prepare_canonical_universals expected {state,context,check_type}=
    protect expected(fn()=>
    let
      val evidence=P.source_canonical_current_for expected state
      val proof=P.prepare_source_condition_freshness_origins expected evidence
      val pd=P.source_condition_freshness_origins_for expected proof
      val origins=List.map
        (C.prepare_context_origin_metadata expected context)(#unknown pd)
      val arguments=W.with_step expected(fn()=>
      let
        fun tick n=W.spend expected n
        fun append [] all=all
          | append(v::rest)all=(tick 1;v::append rest all)
        val variables=List.foldl(fn(origin,all)=>
          let val d=C.context_origin_metadata_for expected origin
              val values=case #variables d of SOME values=>values | NONE=>
                raise ERR "canonical_universals" "actual Hyp FV is unknown"
          in append values all end)(#variables pd)origins
        val syntax=P.source_canonical_syntax_for expected state
        (* Public strip_forall performs the stock simultaneous prefix
           unclashing. Repeated dest_forall has different mixed-name rules. *)
        val(vars,_)=boolSyntax.strip_forall(#statement syntax)
        val originals=List.map Term.dest_var vars
        val _=if null originals then raise ERR "canonical_universals"
          "actual universal block is empty"else ()
        fun type_weight current=
          (tick 1;if Type.is_vartype current then
             (tick(String.size(Type.dest_vartype current));1)
           else let val {Thy,Tyop,Args}=Type.dest_thy_type current
                val _=tick(String.size Thy+String.size Tyop)
             in 1+List.foldl(fn(arg,all)=>all+type_weight arg)0 Args end)
        (* SPEC_ALL varies the entire binder list from RIGHT to LEFT and
           uses prim_variant: signature-name avoidance belongs to EXISTS. *)
        fun choose [] avoid=(avoid,[])
          | choose((base,ty)::rest)avoid=
            let val(used,selected)=choose rest avoid
                val weight=type_weight ty
                val _=List.app(fn variable=>
                  let val(name,_)=Term.dest_var variable
                  in tick(String.size name+1)end)used
                val _=tick(String.size base+1)
                val _=tick(4+2*weight+2)
                val native=Term.mk_var(base,ty)
                val varied=Term.prim_variant used native
                val(name,_)=Term.dest_var varied
            in(varied::used,(name,ty)::selected)end
      in #2(choose originals variables)end)
      val raw=P.prepare_source_canonical_future expected
        {state=state,operation=P.CanonicalUniversals,quotations=arguments,
         check_type=check_type}
    in CanonicalPlan {raw=raw,available=ref true} end)
  fun execute_canonical expected (CanonicalPlan {raw,available})=
    protect expected(fn()=>
      (if !available then ()else raise ERR "canonical_execute"
         "canonical argument plan consumed";
       available:=false;
       let val ready=P.admit_source_canonical_plan expected raw
           val quoted=P.source_canonical_arguments_for expected ready
           val children=W.with_step expected(fn()=>
             let val d=Scope.description_for (#frame quoted)
                 val graph= #graph d val scope= #scope d
                 val _=W.spend expected(2*length(#arguments quoted))
                 fun mint []=[]
                   | mint((name,ty)::rest)=
                     let val variable=Term.mk_var(name,ty)
                         val node=G.variable graph scope
                           G.Generated variable
                     in G.closure_root graph scope node::mint rest end
             in mint(#arguments quoted)end)
       in P.execute_source_canonical_plan expected
             {ready=ready,arguments=children} end))

end
