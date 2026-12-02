(* Fixed original Source Goal closure; no receipt publication. *)
structure SmtReplayGoalClose :> SmtReplayGoalClose =
struct
  structure G=SmtReplayGraph
  structure W=SmtReplayInvocationWork
  structure RP=SmtReplayResourcePolicy
  type profile=SmtReplayNamedContext.profile
  datatype pc_type_task = PCTypeVisit of Type.hol_type
    | PCTypeJoin of Type.hol_type * Type.hol_type list
  fun type_counter error () =
    let
      val memo=ref ([]:(Type.hol_type * IntInf.int) list)
      fun known ty=case List.find
          (fn (held,_)=>Portable.pointer_eq (ty,held)) (!memo) of
          NONE=>NONE | SOME(_,amount)=>SOME amount
      fun saved ty=case known ty of SOME amount=>amount
        | NONE=>raise error ()
      fun count root =
        let
          fun loop []=saved root
            | loop (PCTypeVisit ty::rest)=
                (case known ty of SOME _=>loop rest
                 | NONE=>if Type.is_vartype ty then
                     (memo := (ty,1):: !memo;loop rest)
                   else let val children= #2 (Type.dest_type ty)
                     in loop (List.map PCTypeVisit children @
                       PCTypeJoin (ty,children)::rest) end)
            | loop (PCTypeJoin (ty,children)::rest)=
                let val amount=List.foldl
                      (fn (child,total)=>total+saved child) 1 children
                in memo := (ty,amount):: !memo;loop rest end
        in loop [PCTypeVisit root] end
    in count end
  (* Only the already admitted Source import skeleton is observed here.
     A shared opaque term is cut by pointer identity; a distinct opaque
     pair declines this optimization without opening either binder. Thus
     the final alpha comparison cannot enter a nonidentical abstraction.
     These helpers return a prospectively paid comparison envelope, never
     a proof or a Source correspondence. *)
  exception AlphaOpaque
  fun alpha_type_cost pay ty =
    (pay 4;
     if Type.is_vartype ty then
       let val _=pay 4 val name=Type.dest_vartype ty
           val n=IntInf.fromInt(String.size name)
           val _=pay n
       in 8+n end
     else
       let val _=pay 13 val {Thy,Tyop,Args}=Type.dest_thy_type ty
           val n=IntInf.fromInt(String.size Thy+String.size Tyop)
           val _=pay n
       in 8+n+alpha_types_cost pay Args end)
  and alpha_types_cost pay []=(pay 1;0)
    | alpha_types_cost pay(ty::rest)=
        (pay 4;3+alpha_type_cost pay ty+alpha_types_cost pay rest)
  fun alpha_atom_cost pay term =
    let val _=pay 5
        val ty=Term.type_of term
        val types=alpha_type_cost pay ty
    in if Term.is_var term then
         let val _=pay 7 val(name,_)=Term.dest_var term
             val n=IntInf.fromInt(String.size name)
             val _=pay n
         in 8+types+n end
       else if Term.is_const term then
         let val _=pay 12 val {Thy,Name,...}=Term.dest_thy_const term
             val n=IntInf.fromInt(String.size Thy+String.size Name)
             val _=pay n
         in 8+types+n end
       else (pay 1;raise AlphaOpaque)
    end
  fun alpha_source_cost pay graph node left right =
    (pay 6;
     if Portable.pointer_eq(left,right)then 1
     else case G.view graph node of
       G.Application(a,b)=>
         let val _=pay 9
             val _=if Term.is_comb left andalso Term.is_comb right then ()
               else raise AlphaOpaque
             val(x,y)=Term.dest_comb left
             val(u,v)=Term.dest_comb right
             val _=pay 8
             val l=alpha_source_cost pay graph a x u
             val r=alpha_source_cost pay graph b y v
         in 6+l+r end
     | G.Variable _=>
         (pay 2;alpha_atom_cost pay left+alpha_atom_cost pay right)
     | G.Constant _=>
         (pay 2;alpha_atom_cost pay left+alpha_atom_cost pay right)
     | _=>(pay 1;raise AlphaOpaque))
  datatype plan=Plan of
    {sources:SmtReplaySource.sources,goal:Term.term,canonical:Term.term,
     bridge:Thm.thm,proof:Thm.thm,types:Type.hol_type list,
     check_type:Type.hol_type -> unit,direct:bool}
  fun prepare
      {work,native=(native:SmtReplayNativeContract.limits),
       sources,graph,scope,proof,
       profiles,check_type,error,type_weight,counter} =
    let
        fun pay amount=W.spend_policy work amount
        fun spend amount=pay(IntInf.fromInt amount)
        fun future amount=W.spend_policy work amount
        val _=SmtReplaySource.check_contradiction sources proof
        val goal_source=SmtReplaySource.goal_source sources
        val goal= #original goal_source
        val canonical=SmtReplaySource.canonical_goal sources
        val bridge=SmtReplaySource.goal_bridge sources
        val limits= #semantic_limits native
        val input=IntInf.fromInt(#input_limit limits)
        val output=IntInf.fromInt(#output_limit limits)
        val ceiling=IntInf.fromInt(#type_work_limit native)
        val policy=W.semantic_policy work
        fun fail text=raise error text
        fun tick()=spend 1
        fun bounded role cap maximum(p:profile)=
          if #raw p<=cap andalso #inc p<=cap andalso
              RP.allows maximum(#raw p)andalso
              RP.allows maximum(#inc p)andalso #ann p<=ceiling then ()else
            fail role
        fun in_bound p=bounded "final Source input exceeds caller cap"
          input(#input_limit policy)p
        fun out_bound p=bounded "final Source output exceeds caller cap"
          output(#output_limit policy)p
        val types=ref([]:Type.hol_type list)
        val count_type=counter()
        fun own ty=
          let val _=tick()val n=count_type ty
              val _=pay(1+n)
              val _=if n<=ceiling then ()else
                fail "final Source Type exceeds caller cap"
              val _=types:=ty:: !types
          in n end
        val memo=ref([]:(G.node * profile)list)
        fun find_node _ []=NONE
          | find_node n((old,p)::rest)=
              (tick();if old=n then SOME p else find_node n rest)
        fun opaque node=
          let fun seek []=fail "final Source lacks actual opaque profile"
                | seek(p::rest)=
                    (tick();case G.opaque_profile_for_node_with_policy
                       graph scope node p of SOME data=>data
                     | NONE=>seek rest)
          in seek profiles end
        (* No Term destructor or binder opening precedes this genuine graph
           acquisition. Source import itself only exposes applications;
           its opaque leaves retain the identical original term object. *)
        fun graph_shape node=case find_node node(!memo)of SOME p=>p|NONE=>
          let val _=tick()val ty=own(G.type_of graph node)
              val p:profile=case G.view graph node of
                  G.Application(a,b)=>
                    let val x=graph_shape a val y=graph_shape b
                    in {raw=1+ #raw x+ #raw y,inc=1+ #inc x+ #inc y,
                        ann=ty+ #ann x+ #ann y,ty=ty}end
                | G.OpaqueRetained=>
                    let val data=opaque node
                        val _=types:=List.revAppend(#types data,!types)
                    in {raw= #raw data,inc= #inc data,ann= #ann data,ty=ty}
                    end
                | G.Variable _=>{raw=1,inc=1,ann=ty,ty=ty}
                | G.Constant _=>{raw=1,inc=1,ann=ty,ty=ty}
                | _=>fail "Source import geometry needs its genuine producer"
              val _=in_bound p
              val _=memo:=(node,p):: !memo
          in p end
        fun geometry node=
          let val _=tick()
              val capture=G.prepare_scoped_profiled_metric graph scope
                {node=node,profiles=profiles}
              val data=G.profiled_metric_data graph scope capture
              val _=if #raw data<=input andalso #inc data<=input andalso
                  RP.allows(#input_limit policy)(#raw data)andalso
                  RP.allows(#input_limit policy)(#inc data)then ()else
                fail "final Source geometry exceeds caller input cap"
          in graph_shape node end
        val canonical_p=geometry(#node goal_source)
        val sources_list=SmtReplaySource.reconciliation_sources sources
        fun hyp_node term []=fail "actual Hyp is outside original Source"
          | hyp_node term((source:G.source)::rest)=
              (tick();if Portable.pointer_eq(term,
                G.representative graph(#node source))then #node source
                else hyp_node term rest)
        val hypotheses=Thm.hyp proof
        val hyp_profiles=List.map(fn term=>
          geometry(hyp_node term sources_list))hypotheses
        (* Source_for/execute_import retain this pairing, not an arbitrary
           ALPHA theorem. Actual original Type ports are measured separately
           and every original application follows the retained graph child. *)
        val original_memo=ref([]:
          (G.node * Term.term * profile)list)
        fun find_original _ _ []=NONE
          | find_original node term((n,t,p)::rest)=
              (tick();if n=node andalso Portable.pointer_eq(t,term)then SOME p
               else find_original node term rest)
        fun original_shape node term=
          case find_original node term(!original_memo)of SOME p=>p|NONE=>
          let val known=graph_shape node
              val _=in_bound known
              val _=tick()val ty=own(Term.type_of term)
              val p:profile=case G.view graph node of
                  G.Application(a,b)=>
                    let val _=if Term.is_comb term then ()else
                          fail "original Source application differs"
                        val(x,y)=Term.dest_comb term
                        val l=original_shape a x val r=original_shape b y
                    in {raw=1+ #raw l+ #raw r,inc=1+ #inc l+ #inc r,
                        ann=ty+ #ann l+ #ann r,ty=ty}end
                | G.OpaqueRetained=>known
                | G.Variable _=>if Term.is_var term then
                    {raw=1,inc=1,ann=ty,ty=ty}else
                      fail "original Source variable differs"
                | G.Constant _=>if Term.is_const term then
                    {raw=1,inc=1,ann=ty,ty=ty}else
                      fail "original Source constant differs"
                | _=>fail "unsupported original Source import producer"
              val _=in_bound p
              val _=original_memo:=(node,term,p):: !original_memo
          in p end
        val original_p=original_shape(#node goal_source)goal
        val bool_ty=own Type.bool
        val false_p:profile={raw=1,inc=1,ann=bool_ty,ty=bool_ty}
        fun negate(p:profile):profile=
          {raw=2+ #raw p,inc=2+ #inc p,ann=4+ #ann p,ty=bool_ty}
        fun equality(a:profile)(b:profile)
              :profile=
          {raw=3+ #raw a+ #raw b,inc=3+ #inc a+ #inc b,
           ann=9+ #ann a+ #ann b,ty=bool_ty}
        val denied_p=negate canonical_p
        val bridge_p=equality original_p canonical_p
        val inverse_p=equality canonical_p original_p
        val _=pay 7
        val direct=
          ((let val cost=alpha_source_cost pay graph
                  (#node goal_source)goal canonical
                val _=pay(1+cost)
            in Term.aconv goal canonical end)
           handle AlphaOpaque=>(pay 1;false))
        val _=pay 1
        val original_denied_p=if direct then
            (pay 12;negate original_p)else denied_p
        val _=if direct then
            (List.app in_bound
               (false_p::original_p::original_denied_p::hyp_profiles);
             out_bound original_p)
          else
            (List.app in_bound
               (false_p::canonical_p::denied_p::bridge_p::hyp_profiles);
             List.app out_bound[canonical_p,inverse_p,original_p])
        (* Fixed function ports are actual operands of the native wrapper,
           even when Goal and all Hyp roots have only Boolean root types.
           Check their fixed structural envelope before the public getters;
           no new Type constructor is needed for this borrowed portfolio. *)
        val _=if ceiling>=7 then ()else
          fail "final Source fixed function Type exceeds caller cap"
        val neg_type=Term.type_of boolSyntax.negation
        val (partial,_)=Term.dest_comb(Thm.concl bridge)
        val (head,_)=Term.dest_comb partial
        val equality_type=Term.type_of head
        val partial_type=Term.type_of partial
        val _=List.app(ignore o own)[neg_type,equality_type,partial_type]
        fun weight(p:profile)= #raw p+ #inc p+ #ann p
        fun sum ps=List.foldl(fn(p,n)=>n+weight p)0 ps
        fun quote result inputs incoming outgoing=
          let val n=1+weight result+sum inputs+sum incoming+sum outgoing
          in if n<=ceiling then n else
            fail "final Source native input/result/Hyp/Type exceeds caller cap"
          end
        (* Incoming Hyp incidences are retained separately per operand. No
           deduplication or early CCONTR removal reduces this native quote. *)
        val closure_work=if direct then
            quote original_p[original_p,false_p,original_denied_p]
              hyp_profiles hyp_profiles
          else
            let val ccontr=quote canonical_p
                  [canonical_p,false_p,denied_p]hyp_profiles hyp_profiles
                val sym=quote inverse_p[bridge_p][][]
                val eqmp=quote original_p[inverse_p,canonical_p]
                  hyp_profiles hyp_profiles
            in ccontr+sym+eqmp end
        val forest=List.rev(!types)
        val callback_work=List.foldl(fn(ty,n)=>
          n+type_weight ceiling ty)0 forest
        val _=if callback_work<=ceiling then ()else
          fail "final Source callback Type forest exceeds caller cap"
        val _=future(closure_work+callback_work+60)
    in Plan{sources=sources,goal=goal,canonical=canonical,bridge=bridge,
      proof=proof,types=forest,check_type=check_type,direct=direct}end
  fun execute expected (Plan{sources,goal,canonical,bridge,proof,types,
      check_type,direct}) =
    ((let val _=List.app check_type types
          val result=if direct then
              SmtReplayRuleObservation.CCONTR goal proof
            else
              let val canonical_proof=
                    SmtReplayRuleObservation.CCONTR canonical proof
              in SmtReplayRuleObservation.EQ_MP
                (SmtReplayRuleObservation.SYM bridge) canonical_proof end
          val _=SmtReplaySource.check_goal sources result
      in result end)
     handle primary=>(W.close expected;raise primary))
end
