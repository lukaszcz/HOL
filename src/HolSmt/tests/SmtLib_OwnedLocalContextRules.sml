(* Bounded conditional proof seeds; no PURE or REV_FULL_SIMP replacement. *)
structure SmtLib_OwnedLocalContextRules :> SmtLib_OwnedLocalContextRules =
struct
  structure G=SmtReplayGraph
  structure S=SmtReplaySource
  structure W=SmtReplayInvocationWork
  structure P=SmtReplayProof
  structure Q=SmtLib_OwnedStrippedNaturalQuery
  structure Scope=SmtReplayOwnedScopeReceipt
  val _=SmtLib_OwnedStrippedNaturalQuery.description_for
  val ERR=Feedback.mk_HOL_ERR "SmtLib_OwnedLocalContextRules"
  datatype phase=Fresh | Prepared | Executed | Retired
  datatype owner=Owner of
    {work:W.portfolio,graph:G.graph,
     query:Q.query,frame:Scope.receipt,scope:G.scope,
     assumptions:G.node list,limits:W.limits,phase:phase ref,
     check_type:Type.hol_type -> unit}
  datatype proof=Proof of {conclusion:Term.term,rule:operation}
  and operation=Assume of G.node | Conjunct of bool * proof
    | Truth of proof | Falsehood of proof
    | Discharge of Term.term * proof
  datatype syntax=Held of G.node | Constant of Term.term
    | Application of syntax * syntax
  type row={slot:int,assumption:G.node,fixed:Term.term list,
    generalized:Term.term list,program:proof,target:syntax}
  datatype plan=Plan of {owner:owner,rows:row list,used:bool ref}
  datatype catalogue=Catalogue of {owner:owner,rules:rule list}
  and rule=Rule of {owner:owner,row:row,conditional:P.closed_fact}
  fun close (Owner {work,phase,...})=(phase:=Retired;W.close work)
  fun protect owner action=action () handle primary =>
    (close owner;raise primary)
  fun expected work (Owner {phase,...})=
    if !phase=Retired then
      (W.close work;raise ERR "expected" "context owner retired")
    else ()
  fun tick (Owner {work,...}) n=W.spend work n
  fun begin work {query,check_type}=
    let val data=Q.description_for work query
        val frame= #frame data
    in Owner {work=work,graph=S.owning_graph (W.original_sources work),
         query=query,frame=frame,scope= #scope (Scope.description_for frame),
         assumptions= #assumptions data,limits=W.semantic_limits work,
         phase=ref Fresh,check_type=check_type}
    end handle primary => (W.close work;raise primary)
  fun conclusion (Proof {conclusion,...})=conclusion
  fun make term rule=Proof {conclusion=term,rule=rule}
  fun raw (Owner {graph,...}) node=G.representative graph node
  fun children (Proof {rule,...})=case rule of Assume _=>[]
    | Conjunct (_,p)=>[p] | Truth p=>[p]
    | Falsehood p=>[p] | Discharge (_,p)=>[p]
  fun quote owner limit types term=
    let
      fun ty t=
        (tick owner 1;types:=t:: !types;
         if Type.is_vartype t then
           tick owner (String.size (Type.dest_vartype t))
         else let val {Thy,Tyop,Args}=Type.dest_thy_type t
              in tick owner (String.size Thy+String.size Tyop);
                 List.app ty Args end)
      fun walk [] raw inc=()
        | walk (t::rest) raw inc=
          let val _=tick owner 1 val raw=raw+1 val inc=inc+1
              val _=if raw<=limit andalso inc<=limit then () else
                raise ERR "quote" "bounded context proof operation exceeded"
              val _=ty (Term.type_of t)
          in if Term.is_comb t then let val (f,x)=Term.dest_comb t
               in walk (f::x::rest) raw inc end
             else if Term.is_abs t then let val (v,b)=Term.dest_abs t
                 val _=if inc+1<=limit then () else
                   raise ERR "quote" "binder VARIABLE operation exceeded"
                 val _=ty (Term.type_of v)
                 val _=tick owner (String.size (#1 (Term.dest_var v)))
               in walk (b::rest) raw (inc+1) end
             else (if Term.is_var t then
                 tick owner (String.size (#1 (Term.dest_var t)))
               else if Term.is_const t then
                 let val {Thy,Name,...}=Term.dest_thy_const t
                 in tick owner (String.size Thy+String.size Name) end else ();
               walk rest raw inc) end
    in walk [term] 0 0 end
  fun held (Owner {graph,scope,...}) node=G.closure_root graph scope node
  fun operator owner node term=case owner of Owner {graph,...}=>
    (tick owner 1;case G.view graph node of G.Constant _=>
       Term.same_const (raw owner node) term | _=>false)
  fun binary owner child term=
    let val Owner {graph,scope,...}=owner val _=tick owner 1
        val node=G.closure_child_node graph scope child
    in case G.view graph node of G.Application _=>
      let val (left,right)=G.closure_application_children graph scope child
          val n=G.closure_child_node graph scope left
      in case G.view graph n of G.Application _=>
           let val (head,a)=G.closure_application_children graph scope left
           in if operator owner (G.closure_child_node graph scope head) term
                then SOME (a,right) else NONE end
         | _=>NONE end
      | _=>NONE end
  fun unary owner child term=
    let val Owner {graph,scope,...}=owner val _=tick owner 1
        val node=G.closure_child_node graph scope child
    in case G.view graph node of G.Application _=>
      let val (head,a)=G.closure_application_children graph scope child
      in if operator owner (G.closure_child_node graph scope head) term
           then SOME a else NONE end
      | _=>NONE end
  fun node_of (Owner {graph,scope,...}) child=
    G.closure_child_node graph scope child
  fun prepare (owner as Owner
      {work,graph,scope,assumptions,limits,phase,check_type,...})=
    protect owner (fn()=>W.with_step work (fn()=>
    let
      val _=if !phase=Fresh then phase:=Prepared else
        raise ERR "prepare" "context preparation consumed"
      val types=ref ([]:Type.hol_type list)
      val cap= #output_limit limits
      fun inspected term=quote owner cap types term
      (* The equality operator is derived from the already admitted leaf
         type. It is syntax metadata here, not a graph node or proof. *)
      fun eqop t=
        #1 (Term.dest_comb (#1 (Term.dest_comb
          (boolSyntax.mk_eq (t,t)))))
      fun imp a b=Application (Application
        (Constant boolSyntax.implication,Held a),b)
      fun original slot assumption=
        let val term=raw owner assumption
            val _=inspected term
            (* FV enumeration is prospective metadata; actual primitive
               constructor/name work is quoted by the full syntax walk. *)
            val fixed=Term.free_vars term
            val seed=make term (Assume assumption)
            fun leaves child program=
              case binary owner child boolSyntax.conjunction of
                SOME (a,b)=>
                  let val pa=make (raw owner (node_of owner a))
                        (Conjunct (true,program))
                      val pb=make (raw owner (node_of owner b))
                        (Conjunct (false,program))
                  in leaves a pa @
                     leaves b pb end
              | NONE=>
                  let
                    val current=node_of owner child
                    val value=raw owner current
                    val (base,target)=case binary owner child
                        (eqop value) of
                        SOME _ => (program,Held current)
                      | NONE=> if boolSyntax.is_imp_only value then
                          (program,Held current)
                        else (case unary owner child boolSyntax.universal of
                          SOME _ => (program,Held current)
                        | NONE=> (case unary owner child boolSyntax.negation of
                          SOME p=>
                            let val n=node_of owner p val t=raw owner n
                            in (make (boolSyntax.mk_eq (t,boolSyntax.F))
                                  (Falsehood program),
                                Application (Application
                                  (Constant (eqop t),Held n),
                                  Constant boolSyntax.F)) end
                        | NONE=>
                            (make (boolSyntax.mk_eq (value,boolSyntax.T))
                               (Truth program),
                             Application (Application
                               (Constant (eqop value),Held current),
                               Constant boolSyntax.T))))
                    val closed=make (boolSyntax.mk_imp (term,conclusion base))
                      (Discharge (term,base))
                  in [{slot=slot,assumption=assumption,fixed=fixed,
                    generalized=[],program=closed,
                    target=imp assumption target}:row] end
        in leaves (held owner assumption) seed end
      fun rows [] _=[]
        | rows (a::rest) slot=(tick owner 1;
            original slot a @ rows rest (slot+1))
      val prepared=rows assumptions 0
      fun portfolio (row:row)=
        let val origin=raw owner (#assumption row)
            fun walk p=
              (List.app walk (children p);
               inspected (conclusion p);inspected origin;
               case p of Proof {rule=Truth previous,...}=>
                   let val t=conclusion previous
                       val v= #1 (boolSyntax.dest_forall
                         (Thm.concl boolTheory.EQ_CLAUSES))
                       val instantiated=boolSyntax.mk_eq
                         (boolSyntax.mk_eq (t,boolSyntax.T),t)
                       val original=boolSyntax.mk_forall (v,
                         boolSyntax.mk_eq
                           (boolSyntax.mk_eq (v,boolSyntax.T),v))
                   in inspected instantiated;
                      quote owner (#template_limit limits) types original end
                 | Proof {rule=Falsehood previous,...}=>
                   let val t=boolSyntax.dest_neg (conclusion previous)
                       val v= #1 (boolSyntax.dest_forall
                         (Thm.concl boolTheory.EQ_CLAUSES))
                       val instantiated=boolSyntax.mk_eq
                         (boolSyntax.mk_eq (t,boolSyntax.F),
                           boolSyntax.mk_neg t)
                       val original=boolSyntax.mk_forall (v,
                         boolSyntax.mk_eq (boolSyntax.mk_eq (v,boolSyntax.F),
                           boolSyntax.mk_neg v))
                   in inspected instantiated;
                      quote owner (#template_limit limits) types original end
                 | _=>())
            val _=walk (#program row)
            val final=conclusion (#program row)
            val bridge=boolSyntax.mk_eq (final,final)
            val _=List.app inspected [final,bridge]
            val _=List.app (quote owner (#template_limit limits) types)
              [final,bridge,bridge,bridge]
        in () end
      val _=List.app portfolio prepared
      val _=List.app check_type (List.rev (!types))
    in Plan {owner=owner,rows=prepared,used=ref false} end))
  fun materialize graph caller target =
    case target of Held node=>node
      | Constant term=>G.constant graph caller term
      | Application (left,right)=>
          let val f=materialize graph caller left
              val x=materialize graph caller right
          in G.application graph caller (f,x) end
  fun execute (Plan {owner=owner as Owner
      {work,graph,scope,limits,phase,check_type,...},rows,used})=
    protect owner (fn()=>W.with_step work (fn()=>
    let
      val _=if !phase=Prepared andalso not (!used) then
        (used:=true;phase:=Executed) else
        raise ERR "execute" "context rule plan consumed"
      val memo=ref ([]:(proof * Thm.thm) list)
      fun replay value=
        let
          fun find []=NONE
            | find ((held,theorem)::rest)=
                (tick owner 1;if Portable.pointer_eq (held,value) then
                   SOME theorem else find rest)
          fun compute (Proof {rule,...})=case rule of
              Assume node=>Thm.ASSUME (raw owner node)
            | Conjunct (yes,proof)=>
                let val th=replay proof
                in if yes then Thm.CONJUNCT1 th else Thm.CONJUNCT2 th end
            | Truth proof=>Drule.EQT_INTRO (replay proof)
            | Falsehood proof=>Drule.EQF_INTRO (replay proof)
            | Discharge (assumption,proof)=>
                Thm.DISCH assumption (replay proof)
        in case find (!memo) of SOME theorem=>theorem
          | NONE=>let val th=compute value
                  in memo:=(value,th):: !memo;th end
        end
      fun record (row:row)=
        let val theorem=replay (#program row)
            val node=materialize graph scope (#target row)
            val statement=raw owner node
            val aligned=Thm.EQ_MP
              (Thm.ALPHA (Thm.concl theorem) statement) theorem
            val _=if null (Thm.hyp aligned) then () else
              raise ERR "execute" "local hypothesis escaped its condition"
            val fact=P.record_closed graph scope
              {node=node,theorem=aligned,
               template_limit= #template_limit limits,
               check_type=check_type}
        in Rule {owner=owner,row=row,conditional=fact} end
      val rules=List.map record rows
    in Catalogue {owner=owner,rules=rules} end))
  fun context_for work (Catalogue {owner,...}) =
    let val _=expected work owner
        val Owner {query,frame,assumptions,...}=owner
    in {query=query,frame=frame,assumptions=assumptions} end
  fun rules_for work (Catalogue {owner,rules})=(expected work owner;rules)
  fun describe_for work (Rule {owner,row,conditional})=
    let val _=expected work owner
        val Owner {query,frame,assumptions,...}=owner
    in {query=query,frame=frame,original_assumptions=assumptions,
      assumption_slot= #slot row,assumption= #assumption row,
      fixed_variables= #fixed row,generalized_variables= #generalized row,
      conditional=conditional} end
end
