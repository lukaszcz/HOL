structure SmtReplayScopedNativeQueue :> SmtReplayScopedNativeQueue =
struct
  structure N=SmtReplayNamedContext
  val ERR=Feedback.mk_HOL_ERR "SmtReplayScopedNativeQueue"
  datatype proof=Proof of {index:int,conclusion:Term.term,
    hypotheses:Term.term list,native:unit -> Thm.thm}
  (* Private, fixed actual circuit workers. No arbitrary native callback
     or caller theorem may enter this instruction inventory. *)
  datatype circuit = CircuitTruth
    | DefinitionCNF of Term.term
    | ProveCNF of Term.term * Term.term
  datatype instruction=
      Seed of int * Term.term
    | Circuit of circuit * Term.term
    | Recorded of (unit -> Thm.thm) * Term.term
    | Fixed of Term.term N.primitive * int list * Term.term
    | Boolean of Term.term N.boolean_rule * int list * Term.term
  datatype queue=Queue of
    {admission:N.admission,fixed:N.fixed_admission,
     profile:Term.term -> N.profile,
     types:Type.hol_type list ref,seen:Term.term list ref,
     next:int ref,commands:(int * instruction) list ref,
     results:(int,Thm.thm) Redblackmap.dict ref}
  fun held(Proof data)=data
  fun same_name term=term
  fun conclusion(Proof{conclusion,...})=conclusion
  fun hypotheses(Proof{hypotheses,...})=hypotheses
  (* Existing checked theorem metadata, never an oracle or inference. *)
  val clean_forecast_tag=Thm.tag boolTheory.TRUTH
  fun forecast_tag(_:proof)=clean_forecast_tag
  fun fixed_arity_error ()=ERR "execute" "fixed arity changed"
  fun boolean_arity_error ()=ERR "execute" "Boolean arity changed"
  fun pay(Queue{admission,...})amount=(#pay admission)amount
  fun create(admission:N.admission)=
    let
      val spend= #pay admission
      (* Ten retained fields+constructor, five refs, two helper
         closures, dictionary comparator and fixed record. *)
      val _=spend 26
      fun compare(a,b)=(spend 1;Int.compare(a,b))
      val inspect=N.inspector admission
      val fixed:N.fixed_admission=
        {pay=spend,template_limit= #template_limit admission,
         type_work_limit= #type_work_limit admission,
         error= #error admission}
    in Queue{admission=admission,fixed=fixed,profile= #profile inspect,
      types=ref [],seen=ref [],next=ref 0,commands=ref [],
      results=ref(Redblackmap.mkDict compare)}end
  fun profile(queue as Queue{profile=inspect,types,seen,...}) term=
    let
      (* Actual native geometry admission precedes the additional Type
         inventory walk; no raw body or theorem effect is performed. *)
      val value=inspect term
      val _=pay queue 2
      fun member _ []=false
        | member term (old::rest)=
            (pay queue 1;Portable.pointer_eq(term,old)orelse
              member term rest)
      fun visit current=
        (pay queue 1;if member current (!seen)then ()else
          let val _=pay queue 5 val ty=Term.type_of current
              val _=seen:=current:: !seen
              val _=types:=ty:: !types
          in if Term.is_comb current then
              let val _=pay queue 3 val(f,x)=Term.dest_comb current
              in visit f;visit x end
            else if Term.is_abs current then
              raise ERR "profile" "unexpected compact binder"else ()end)
      val _=visit term
    in value end
  val compact_profile=profile
  fun weight(p:N.profile)= #raw p+ #inc p+ #ann p
  fun spelling queue root=
    let
      val _=pay queue 1
      fun visit term=
        (pay queue 1;if Term.is_var term then
            let val _=pay queue 1 val(name,_)=Term.dest_var term
            in IntInf.fromInt(String.size name)end
          else if Term.is_const term then
            let val _=pay queue 1 val row=Term.dest_thy_const term
            in IntInf.fromInt(String.size(#Thy row))+
              IntInf.fromInt(String.size(#Name row))end
          else if Term.is_comb term then
            let val _=pay queue 3 val(f,x)=Term.dest_comb term
            in visit f+visit x end
          else raise ERR "spelling" "unexpected compact binder")
    in visit root end
  fun compare_terms queue(a,b)=
    let val p=profile queue a val q=profile queue b
        val bytes=spelling queue a+spelling queue b
        val _=pay queue(1+weight p+weight q+bytes)
    in Term.compare(a,b)end
  fun same_term queue pair=compare_terms queue pair=EQUAL
  fun copy queue action []=[]
    | copy queue action(x::rest)=
        (pay queue 2;action x::copy queue action rest)
  fun union queue rows=
    let
      val _=pay queue 2
      fun add term []=(pay queue 1;[term])
        | add term (old::rest)=
            (pay queue 1;case compare_terms queue(term,old)of
                LESS=>(pay queue 1;term::old::rest)
              | EQUAL=>old::rest
              | GREATER=>(pay queue 1;old::add term rest))
      fun visit [] result=result
        | visit(x::rest)result=(pay queue 1;visit rest(add x result))
    in visit rows []end
  fun type_equal queue a b=
    let val Queue{admission,...}=queue
        val ceiling=IntInf.fromInt(#type_work_limit admission)
        val _=pay queue 2
        val x=N.type_weight_using (pay queue)(#error admission)ceiling a
        val y=N.type_weight_using (pay queue)(#error admission)ceiling b
        val _=pay queue(1+x+y)
    in Type.compare(a,b)=EQUAL end
  (* Shape walking is syntax, not a second fixed-rule registry. Its
     arithmetic describes precisely the supplied shared prepared shape. *)
  fun describe queue shape=
    let
      val Queue{admission,...}=queue
      val ceiling=IntInf.fromInt(#type_work_limit admission)
      (* Actual four captured callbacks. The observer prices this new
         caller's expression visits and result metadata; old N callers
         keep their independently checked static specialization. *)
      val _=pay queue 4
      fun own ty=N.type_weight_using(pay queue)(#error admission)ceiling ty
      fun observe(N.HeldSyntax _)=pay queue 4
        | observe _=pay queue 8
    in N.describe_shape observe(profile queue)own(type_equal queue)shape end
  fun materialize queue shape=
    let
      val Queue{admission,...}=queue
      val(p,_)=describe queue shape
      val cap=IntInf.fromInt(#template_limit admission)
      val ceiling=IntInf.fromInt(#type_work_limit admission)
      val _=if #raw p<=cap andalso #inc p<=cap andalso
          #ann p<=ceiling then ()else
        raise ERR "materialize" "forecast syntax exceeds native cap"
      (* This extra syntax construction is distinct from the already
         quoted future kernel result. Charge its actual geometry too. *)
      val _=pay queue(1+weight p)
      val _=pay queue 1
      val result=N.realize_shape(fn _=>pay queue 1)shape
      val _=ignore(profile queue result)
    in result end
  fun boolean_shape queue shape=
    let val _=pay queue 1
        fun observe(N.PBHeld _)=pay queue 3
          | observe N.PBFalse=pay queue 3
          | observe(N.PBNegation _)=pay queue 5
          | observe _=pay queue 7
    in N.boolean_syntax observe shape end
  fun publish(queue as Queue{next,commands,results,...})command term hyp=
    let (* Four proof fields+constructor, one retained closure, tuple,
           cons, two writes and scalar next/index reads. *)
        val _=pay queue 12 val id= !next
        val _=next:=id+1 val _=commands:=(id,command):: !commands
    in Proof{index=id,conclusion=term,hypotheses=hyp,native=fn()=>
        (pay queue 2;Redblackmap.find(!results,id))}end
  fun seed queue slot term=
    let val _=ignore(profile queue term)
        val _=if slot>=0 andalso type_equal queue
            (Term.type_of term) Type.bool then ()else
          raise ERR "seed" "invalid constructor slot"
        val Queue{admission,...}=queue
        val _=pay queue 4
        val(lhs,rhs)=boolSyntax.dest_eq term
        fun named value=Term.is_var value andalso (#member admission)value
        val constructor=named lhs andalso
          (Term.is_const rhs orelse (Term.is_comb rhs andalso
            let val _=pay queue 3 val(f,x)=Term.dest_comb rhs
            in named f andalso named x end))
        val _=if constructor then ()else
          raise ERR "seed" "not an actual sparse constructor shape"
        val _=pay queue 4
    in publish queue(Seed(slot,term))term[term]end
  fun premise_ids queue proofs=
    (pay queue 1;
     copy queue(fn proof=> #index(held proof))proofs)
  fun fixed queue recipe proofs=
    let val Queue{admission,fixed,...}=queue
        val ids=premise_ids queue proofs
        val _=pay queue 1
        val prepared=N.prepare_fixed_quoted (#pay admission)
          conclusion hypotheses fixed (profile queue) same_name
          recipe proofs
        (* The shared preparation has already checked arities and actual
           equation/implication syntax. These joins validate the exact
           intermediate operands before any kernel programme starts. *)
        val _=pay queue 2
        fun joins(a,b)=if same_term queue(a,b)then ()else
          raise ERR "fixed" "incompatible actual fixed operands"
        val _=case(recipe,proofs)of
            (N.Transitivity,[a,b])=>
              joins(#2(boolSyntax.dest_eq(conclusion a)),
                #1(boolSyntax.dest_eq(conclusion b)))
          | (N.EqualityMP,[a,b])=>
              joins(#1(boolSyntax.dest_eq(conclusion a)),conclusion b)
          | (N.ImplicationMP,[a,b])=>
              joins(#1(boolSyntax.dest_imp_only(conclusion a)),conclusion b)
          | _=>()
        val term=materialize queue(#shape prepared)
        val hyp=union queue(#hypotheses prepared)
        val _=pay queue 5
    in publish queue(Fixed(recipe,ids,term))term hyp end
  fun boolean queue opcode proofs=
    let val Queue{admission,fixed,...}=queue
        val ids=premise_ids queue proofs
        (* CCONTR's node argument is an authentic compact placeholder.
           Every seed Hyp is a constructor equation, so no hidden local
           negated assumption is introduced or silently dropped here. *)
        val _=case opcode of N.PolicyContradiction term=>
            if Term.is_var term andalso (#member admission)term andalso
                type_equal queue(Term.type_of term)Type.bool then ()else
              raise ERR "boolean" "contradiction target is not a name"
          | _=>()
        val _=pay queue 1
        val prepared=N.prepare_boolean_quoted (#pay admission)
          conclusion hypotheses fixed(profile queue)same_name
          opcode proofs
        val _=case(opcode,proofs)of
            (N.PolicyImplicationMP,[a,b])=>
              if same_term queue(#1(boolSyntax.dest_imp(conclusion a)),
                  conclusion b)then ()else
                raise ERR "boolean" "incompatible actual MP operands"
          | _=>()
        val shape=boolean_shape queue(#shape prepared)
        val term=materialize queue shape
        val hyp=union queue(#hypotheses prepared)
        val _=pay queue 5
    in publish queue(Boolean(opcode,ids,term))term hyp end
  (* These forecast constructors are private to the static instance
     below. The shared Boolean worker has already admitted its complete
     actual CNF/REFL/public-SAT portfolios before calling them. We price
     the additional forecast syntax work, not a second inference quote. *)
  fun circuit_truth queue=
    let val _=ignore(profile queue boolSyntax.T)
        val _=pay queue 4
    in publish queue(Circuit(CircuitTruth,boolSyntax.T))boolSyntax.T[]end
  fun circuit_definition queue definition=
    let
      val _=ignore(profile queue definition)
      val Queue{admission,...}=queue
      val cap=IntInf.fromInt(#template_limit admission)
      val ceiling=IntInf.fromInt(#type_work_limit admission)
      val _=pay queue 5
      fun schema_profile root=
        let
          val Queue{types,...}=queue
          val _=pay queue 1
          fun visit current=
            let val _=pay queue 3 val ty=Term.type_of current
                val _=pay queue 2
                val _=types:=ty:: !types
                val own=N.type_weight_using(#pay admission)
                  (#error admission)ceiling ty
                val p:N.profile=if Term.is_comb current then
                    let val _=pay queue 3 val(f,x)=Term.dest_comb current
                        val a=visit f val b=visit x
                    in {raw=1+ #raw a+ #raw b,
                      inc=1+ #inc a+ #inc b,
                      ann=own+ #ann a+ #ann b,ty=own}end
                  else if Term.is_var current orelse
                      Term.is_const current then
                    {raw=1,inc=1,ann=own,ty=own}
                  else raise ERR "circuit_definition" "binder schema"
                val _=if #raw p<=cap andalso #inc p<=cap andalso
                    #ann p<=ceiling then ()else
                  raise ERR "circuit_definition" "schema syntax cap"
            in p end
        in visit root end
      fun forecast(terms,types) law=
        let
          (* The actual selector and match are shared with the native
             worker. Its fixed Bool schemas have no Type substitution. *)
          val _=pay queue 4
          val _=if null types then ()else
            raise ERR "circuit_definition" "non-Boolean schema instance"
          val source=Thm.concl law
          val _=pay queue 2
          val p=schema_profile source
          (* Each substitution is an owned variable of the SAME Type;
             the shared selector/match produced it, not a caller map. *)
          val _=pay queue 1
          fun check []=()
            | check({redex,residue}::rest)=
                (pay queue 3;
                 if Term.is_var redex andalso Term.is_var residue andalso
                     (#member admission)residue andalso
                     type_equal queue(Term.type_of redex)
                       (Term.type_of residue)then check rest else
                   raise ERR "circuit_definition" "invalid named hole")
          val _=check terms
          val _=pay queue(1+weight p)
          val output=Term.subst terms source
          val _=ignore(profile queue output)
          val _=pay queue 5
        in publish queue(Circuit(DefinitionCNF definition,output))
          output[]end
      fun spelling root=
        let val _=pay queue 1
            fun walk current=
              (pay queue 1;if Term.is_var current then
                  let val _=pay queue 1 val(text,_)=Term.dest_var current
                  in IntInf.fromInt(String.size text)end
                else if Term.is_const current then
                  let val _=pay queue 1 val row=Term.dest_thy_const current
                  in IntInf.fromInt(String.size(#Thy row))+
                    IntInf.fromInt(String.size(#Name row))end
                else if Term.is_comb current then
                  let val _=pay queue 3 val(f,x)=Term.dest_comb current
                  in walk f+walk x end
                else raise ERR "circuit_definition" "binder in gate")
        in walk root end
      fun selector actual=
        let val p=profile queue actual val bytes=spelling actual
            (* Eight stock recognizers inspect only this bounded gate;
               their constant/name/Type comparisons are actual metadata. *)
        in pay queue(8*(1+weight p+bytes))end
      fun matching law actual=
        let val _=pay queue 2 val source=Thm.concl law
            val a=schema_profile source val b=profile queue actual
            val left=spelling source val right=spelling actual
            (* Public matching traverses this selected fixed schema and
               the admitted named input, including repeated hole checks. *)
        in pay queue((1+ #raw a)*(1+weight b+left+right))end
    in SmtCircuitSat.definition_cnf_observed selector matching forecast
      definition end
  fun circuit_prove queue(cnf,target)=
    let val _=ignore(profile queue cnf)
        val _=ignore(profile queue target)
        val _=if type_equal queue(Term.type_of cnf)Type.bool andalso
            type_equal queue(Term.type_of target)Type.bool then ()else
          raise ERR "circuit_prove" "non-Boolean SAT port"
        val _=pay queue 5
        val shape=N.boolean_syntax(fn _=>pay queue 3)
          (N.PBImplication(N.PBHeld cnf,N.PBHeld target))
        val output=materialize queue shape
        val _=pay queue 5
    in publish queue(Circuit(ProveCNF(cnf,target),output))output[]end
  structure CircuitNative =
  struct
    type context=queue option
    type proof=proof
    val default_context=NONE
    val concl=conclusion
    val hyp=hypotheses
    val tag=forecast_tag
    fun actual(SOME value)=value
      | actual NONE=raise ERR "circuit" "missing forecast queue"
    fun truth context=circuit_truth(actual context)
    fun definition_cnf context=circuit_definition(actual context)
    fun refl context term=fixed(actual context)(N.ReflexiveName term)[]
    fun balanced_equivalences context proofs=
      let val queue=actual context
          val _=pay queue 2
      in SmtCircuitSat.balanced_equivalences_using
        (fn term=>fixed queue(N.ReflexiveName term)[])
        (fn(a,b)=>fixed queue N.Congruence[a,b])proofs end
    fun prove_cnf context=circuit_prove(actual context)
  end
  structure Boolean=SmtReplayNamedBooleanFn(CircuitNative)
  type 'node boolean_operations =
    {native:SmtReplayNativeContract.limits,
     type_weight:Type.hol_type -> IntInf.int,
     type_of:'node -> Type.hol_type,view:'node -> 'node N.view,
     constant:'node -> Term.term,same:'node * 'node -> bool,
     name:'node -> Term.term,constructor:'node -> proof,
     error:string -> exn}
  fun assemble_boolean queue
      (operations:'node boolean_operations) input=
    let
      (* Seventeen fields+record, one local adapter, eight captured
         partial/read closures and SOME are new scoped-call metadata. *)
      val _=pay queue 27
      fun view node=case (#view operations)node of
          N.Atom=>Boolean.Atom | N.Constant _=>Boolean.Constant
        | N.Application pair=>Boolean.Application pair
      fun same_proof(proof:proof)=proof
      val actual:('node,proof)Boolean.operations=
        {native= #native operations,
         spend=fn n=>pay queue(IntInf.fromInt n),pay=pay queue,
         profile=profile queue,
         type_weight= #type_weight operations,type_of= #type_of operations,
         view=view,constant= #constant operations,same= #same operations,
         name= #name operations,theorem=same_proof,
         constructor= #constructor operations,
         closed=same_proof,equality_mp=fixed queue N.EqualityMP,
         conjunction=boolean queue N.PolicyConjunction,
         implication_mp=boolean queue N.PolicyImplicationMP,
         error= #error operations}
    in Boolean.assemble_with_context(SOME queue)actual input end
  structure Equality=SmtReplayNamedEqualityFn
    (struct type proof=proof val concl=conclusion end)
  type 'node equality_operations =
    {key:'node -> int,same:'node * 'node -> bool,
     name:'node -> Term.term,equality:'node -> ('node * 'node) option,
     application:'node -> ('node * 'node) option,
     constructor:'node -> proof,definition:'node -> proof,
     error:string -> exn}
  fun assemble_equality queue
      (operations:'node equality_operations) input=
    let
      (* Sixteen fields+record, three captured adapters and twelve
         partial applications. No operation grants a Source. *)
      val _=pay queue 31
      val actual:('node,proof)Equality.operations=
        {tick=fn()=>pay queue 1,
         key= #key operations,
         compare_keys=fn(a,b)=>(pay queue 1;Int.compare(a,b)),
         same= #same operations,
         equality= #equality operations,application= #application operations,
         constructor= #constructor operations,
         definition= #definition operations,
         reflexive=fn node=>fixed queue
           (N.ReflexiveName((#name operations)node))[],
         symmetry=fixed queue N.Symmetry,
         transitivity=fixed queue N.Transitivity,
         congruence=fixed queue N.Congruence,
         equality_mp=fixed queue N.EqualityMP,
         conjunction=boolean queue N.PolicyConjunction,
         conjunct_left=boolean queue N.PolicyConjunctLeft,
         error= #error operations}
    in Equality.assemble actual input end
  structure Clause=SmtReplayNamedClauseFn
    (struct
       type input=proof
       val concl=conclusion
       val hyp=hypotheses
       val tag=forecast_tag
       fun read(Proof data)=(#native data)()
     end)
  type ('node,'tree) recorded_operations =
    {metadata_template:SmtReplayResourcePolicy.limit,
     tree_view:'tree -> ('node,'tree) SmtReplayNamedClause.tree_view,
     node_view:'node -> ('node * 'node) option,
     constant_node:'node -> bool,same_node:'node * 'node -> bool,
     named:'node -> Term.term,constant:Term.term -> 'node -> bool,
     constant_term:'node -> Term.term,
     operator:Term.term -> int -> 'node -> 'node list,
     definition:'node -> proof,error:string -> exn}
  fun recorded queue (operations:('node,'tree) recorded_operations)
      {premises,target,target_expanded,fallbacks}=
    let
      val Queue{admission,commands,types,...}=queue
      val _=pay queue 34
      fun hypothesis term=
        let val _=pay queue 1
            fun visit []=false
              | visit((_,Seed(_,held))::rest)=
                  (pay queue 1;Portable.pointer_eq(term,held)orelse
                    visit rest)
              | visit(_::rest)=(pay queue 1;visit rest)
        in visit(!commands)end
      fun tree_view tree=
        (pay queue 1;case (#tree_view operations)tree of
            SmtReplayNamedClause.ClauseFalse node=>Clause.ClauseFalse node
          | SmtReplayNamedClause.ClauseLiteral row=>Clause.ClauseLiteral row
          | SmtReplayNamedClause.ClauseOr row=>Clause.ClauseOr row)
      fun node_view node=(pay queue 1;
        case (#node_view operations)node of SOME pair=>
            Clause.NodeApplication pair
          | NONE=>if (#constant_node operations)node then
              Clause.NodeConstant else Clause.NodeAtom)
      val actual:('node,'tree,proof,unit)Clause.operations=
        {tick=fn()=>pay queue 1,
         pay=pay queue,future=pay queue,profile=profile queue,
         type_weight=N.type_weight admission,
         template=IntInf.fromInt(#template_limit admission),
         metadata_template= #metadata_template operations,
         ceiling=IntInf.fromInt(#type_work_limit admission),
         hypothesis=hypothesis,error= #error operations,
         tree_view=tree_view,node_view=node_view,
         same_node= #same_node operations,named= #named operations,
         constant= #constant operations,
         constant_term= #constant_term operations,
         operator= #operator operations,
         theorem=fn(proof:proof)=>proof,
         definition= #definition operations,dependency=fn _=>()}
      val _=pay queue 5
      val plan as Clause.Plan{programme,final,types=ports,...}=
        Clause.prepare actual {premises=premises,target=target,
          target_expanded=target_expanded,fallbacks=fallbacks}
      val result= #2(Vector.sub(programme,final))
      val _=pay queue 1
      fun remember []=()
        | remember(ty::rest)=(pay queue 2;types:=ty:: !types;remember rest)
      val _=remember ports
      (* This closure can only retain the genuine private Clause plan.
         Its exact Type inventory is checked by the WHOLE queue. *)
      val _=pay queue 8
      fun run()= #theorem(Clause.execute
        {check_type=ignore,error= #error operations}plan)
    in publish queue(Recorded(run,#conclusion result))
      (#conclusion result)(#hypotheses result)end
  fun seal(queue as Queue{commands,...})=
    let
      val _=pay queue 2 (* quote and visit closures *)
      (* Compare the already materialized, binder-free forecast exactly.
         N's held-shape fallback is stdknl-only; native experimental terms
         need not share its pointers. Quote both sides' bounded geometry
         here, never by profiling a result during native execution. *)
      fun quote target=
        let val p=profile queue target val bytes=spelling queue target
            val _=pay queue 2 (* type_names and annotations closures *)
            (* Annotation weight includes Type variables' spelling, but
               Type.compare also reads theory/operator names. *)
            fun type_names ty=
              (pay queue 1;if Type.is_vartype ty then 0 else
                let val _=pay queue 5
                    val {Thy,Tyop,Args}=Type.dest_thy_type ty
                    fun children []=0
                      | children(ty::rest)=
                          (pay queue 1;type_names ty+children rest)
                in IntInf.fromInt(String.size Thy)+
                  IntInf.fromInt(String.size Tyop)+children Args end)
            fun annotations term=
              (pay queue 1;if Term.is_comb term then
                let val _=pay queue 3 val(f,x)=Term.dest_comb term
                in annotations f+annotations x end
              else (pay queue 1;type_names(Term.type_of term)))
            val names=annotations target
        in pay queue(1+2*(weight p+bytes+names))end
      fun visit []=()
        | visit((_,command)::rest)=
            (pay queue 1;
             (case command of Seed _=>()
                | Circuit(_,target)=>quote target
                | Recorded(_,target)=>quote target
                | Fixed(_,_,target)=>quote target
                | Boolean(_,_,target)=>quote target);
             visit rest)
      val _=visit(!commands)
    in pay queue 1 end
  fun type_ports(Queue{types,...})= !types
  fun check_types(queue as Queue{types,...}) check_type=
    let val _=pay queue 4
        fun visit []=()
          | visit(ty::rest)=(pay queue 1;check_type ty;visit rest)
        val _=visit(!types)
    in pay queue 1 end
  fun execute(queue as Queue{commands,results,...}) seed_proof=
    let val _=pay queue 6
        fun reverse [] result=result
          | reverse(x::rest)result=
              (pay queue 2;reverse rest(x::result))
        fun read id=(pay queue 1;case Redblackmap.peek(!results,id)of
            SOME proof=>proof
          | NONE=>raise ERR "execute" "forward native proof reference")
        fun run []=()
          | run((id,command)::rest)=
            let val _=pay queue 3
                val proof=case command of Seed(slot,_)=>seed_proof slot
                  | Circuit(CircuitTruth,_)=>boolTheory.TRUTH
                  | Circuit(DefinitionCNF term,_)=>
                      SmtCircuitSat.definition_cnf term
                  | Circuit(ProveCNF pair,_)=>SmtCircuitSat.prove_cnf pair
                  | Recorded(run,_)=>run()
                  | Fixed(recipe,ids,_)=>
                      N.primitive_using fixed_arity_error same_name
                        recipe(copy queue read ids)
                  | Boolean(opcode,ids,_)=>
                      N.boolean_using boolean_arity_error same_name
                        opcode(copy queue read ids)
                val _=pay queue 2
                val _=results:=Redblackmap.insert(!results,id,proof)
            in run rest end
        val _=run(reverse(!commands)[])
    in pay queue 1 end
  fun theorem(queue as Queue{results,...}) proof=
    (pay queue 2;Redblackmap.find(!results,#index(held proof)))
end
