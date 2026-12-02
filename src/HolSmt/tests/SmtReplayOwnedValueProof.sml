(* Packet ownership and original query correspondence are sealed here. *)
structure SmtReplayOwnedValueProof :> SmtReplayOwnedValueProof =
struct
  structure W = SmtReplayInvocationWork
  structure G = SmtReplayGraph
  structure GP = SmtLib_GraphPreprocess
  structure VP = SmtLib_GraphValueProof
  structure PV = SmtLib_GraphParserValue
  structure NC = SmtReplayNativeContract
  structure N = SmtReplayNamedContext
  structure Boolean = SmtReplayNamedBoolean
  structure Binder = SmtReplayOwnedValueBinder
  structure Specialize = SmtReplayOwnedValueSpecialize
  val ERR = Feedback.mk_HOL_ERR "SmtReplayOwnedValueProof"
  datatype source_lineage = Current of int | Original of int
  type formal_source = {lineage:source_lineage,node:G.node,value:PV.value}
  type original_entry = {index:int,node:G.node,value:PV.value}
  type closed_witness =
    {receipt:Specialize.closed_law,node:G.node,value:PV.value}
  type binder_witness =
    {receipt:Binder.closed_law,node:G.node,value:PV.value}
  datatype block = Block of
    {query:GP.graph_query,native_contract:NC.contract,
     context:PV.context,named:PV.proof_term N.block,
     nodes:PV.proof_term list,
     assertions:(G.node * PV.value) vector,
     originals:original_entry vector option,
     closed_laws:closed_witness vector option,
     binder_laws:binder_witness vector option}
  datatype edge = Edge of N.edge
  datatype source_port = SourcePort of {block:block,index:int}
  datatype original_source_port = OriginalSourcePort of
    {block:block,position:int}
  datatype closed_law_port = ClosedLawPort of {block:block,position:int}
  datatype binder_law_port = BinderLawPort of
    {block:block,position:int}
  datatype preparation = Prepared of block
    | NeedsOpening of (G.scope * G.node) list
  fun protected expected action = action ()
    handle primary => (W.close expected;raise primary)
  fun metadata_map expected action [] = []
    | metadata_map expected action (value::rest) =
        (W.spend_policy expected 1;
         action value :: metadata_map expected action rest)
  fun metadata_filter expected predicate [] = []
    | metadata_filter expected predicate (value::rest) =
        (W.spend_policy expected 1;
         if predicate value then
           value::metadata_filter expected predicate rest
         else metadata_filter expected predicate rest)
  fun compare_pair expected ((a,b),(c,d)) =
    (W.spend_policy expected 1;
     case Int.compare (a,c) of EQUAL=>
       (W.spend_policy expected 1;Int.compare (b,d)) | order=>order)
  fun name expected (Block {named,context,...}) node =
    N.name named (PV.proof_term context node)
  fun edge_for (Edge edge) = edge
  fun compact_theorem_for expected (Block {named,...}) (Edge edge) =
    N.theorem named edge
  fun source_port_for expected
      (block as Block {assertions,...}) index =
    protected expected (fn () =>
      if index>=0 andalso index<Vector.length assertions then
        SourcePort {block=block,index=index}
      else raise ERR "source" "unknown original query occurrence")
  fun source_data_for expected
      (SourcePort {block=Block {query,assertions,...},index}) =
    let val (node,value)=Vector.sub (assertions,index)
    in {query=query,index=index,node=node,value=value} end
  fun source expected (Block {named,...}) (SourcePort {index,...}) =
    Edge (N.source named index)
  (* Position is a PRIVATE reservation slot, not an original occurrence.
     The authoritative original occurrence is retained in its entry. *)
  fun original_entry_for expected (Block {originals,...}) position =
    (case originals of NONE=>raise ERR "original_source" "no reservation"
       | SOME entries=>
           (W.spend_policy expected 1;
            if position>=0 andalso position<Vector.length entries then
              Vector.sub(entries,position)
            else raise ERR "original_source" "unknown reservation"))
  fun original_source_ports_for expected (block as Block {originals,...}) =
    protected expected (fn()=>
      let val count=case originals of NONE=>0 | SOME entries=>
            Vector.length entries
          fun loop position=
            if position=count then [] else
              (W.spend_policy expected 1;
               OriginalSourcePort {block=block,position=position}::
                 loop(position+1))
      in loop 0 end)
  fun original_source_data_for expected
      (OriginalSourcePort {block=block as Block {query,...},position}) =
    protected expected (fn()=>
      let val {index,node,value}=original_entry_for expected block position
      in {query=query,index=index,node=node,value=value} end)
  fun original_source expected (Block {named,assertions,...})
      (OriginalSourcePort {position,...}) =
    protected expected (fn()=>
      let val _=W.spend_policy expected 1
          val slot=Vector.length assertions+position
      in Edge (N.source named slot) end)
  fun constructor expected (Block {named,context,...}) node =
    protected expected (fn () =>
      Edge (N.constructor named (PV.proof_term context node)))
  fun primitive context=N.map_primitive (PV.proof_term context)
  fun derive expected (Block {named,context,...}) recipe edges =
    protected expected (fn () =>
      let val actual=metadata_map expected edge_for edges
      in Edge (N.derive named (primitive context recipe) actual) end)
  fun boolean_primitive _ N.PolicyImplicationMP=N.PolicyImplicationMP
    | boolean_primitive _ N.PolicyConjunction=N.PolicyConjunction
    | boolean_primitive _ N.PolicyConjunctLeft=N.PolicyConjunctLeft
    | boolean_primitive _ N.PolicyConjunctRight=N.PolicyConjunctRight
    | boolean_primitive _ N.PolicyNotIntro=N.PolicyNotIntro
    | boolean_primitive _ N.PolicyNotElim=N.PolicyNotElim
    | boolean_primitive _ N.PolicyEqTrueElim=N.PolicyEqTrueElim
    | boolean_primitive _ N.PolicyEqFalseElim=N.PolicyEqFalseElim
    | boolean_primitive context (N.PolicyContradiction node)=
        N.PolicyContradiction (PV.proof_term context node)
  fun derive_boolean expected (Block {context,named,...})
      recipe edges = protected expected (fn () =>
    let val actual=metadata_map expected edge_for edges
    in Edge (N.derive_boolean named (boolean_primitive context recipe) actual)
    end)
  fun source_dependencies_for expected
      (block as Block {named,assertions,...}) edge =
    protected expected (fn () =>
      let val actual=edge_for edge
          val indices=metadata_filter expected
            (fn index=>index<Vector.length assertions)
            (N.dependencies named actual)
      in metadata_map expected
        (source_port_for expected block) indices end)

  fun assemble_equality_using equations expected
      (Block {context,named,...}) {rule,target,premises} =
    protected expected (fn () =>
    let
      fun syntax value=PV.proof_term context value
      val target=syntax target
      val premises=metadata_map expected (fn (value,edge)=>
        (syntax value,edge_for edge)) premises
      fun view value=case PV.proof_view context value of
          PV.ProofConstant atom=>N.Constant atom
        | PV.ProofApplication pair=>N.Application pair | _=>N.Atom
      fun application value=case PV.proof_view context value of
          PV.ProofApplication pair=>SOME pair | _=>NONE
      val indices=ref (Redblackmap.mkDict (compare_pair expected))
      val next=ref 0
      fun index node=
        let val actual=PV.proof_key context node
            val _=W.spend_policy expected 1
        in case Redblackmap.peek (!indices,actual) of SOME id=>id | NONE=>
          let val id= !next val _=next:=id+1
              val _=indices:=Redblackmap.insert (!indices,actual,id)
          in id end end
      val result=(case equations of []=>SmtReplayNamedEquality.assemble
        | _=>(W.spend_policy expected 1;
            SmtReplayNamedEquality.assemble_with_equations equations))
        {tick=fn()=>W.spend_policy expected 1,key=index,
         compare_keys=fn (a,b)=>
           (W.spend_policy expected 1;Int.compare (a,b)),
         same=fn (a,b)=>PV.proof_key context a=PV.proof_key context b,
         equality=N.equality view,application=application,
         constructor=N.constructor named,definition=N.definition named,
         reflexive=fn value=>N.derive named (N.ReflexiveName value) [],
         symmetry=N.derive named N.Symmetry,
         transitivity=N.derive named N.Transitivity,
         congruence=N.derive named N.Congruence,
         equality_mp=N.derive named N.EqualityMP,
         conjunction=N.derive_boolean named N.PolicyConjunction,
         conjunct_left=N.derive_boolean named N.PolicyConjunctLeft,
         error=ERR "policy_equality"}
        {rule=rule,target=target,premises=premises}
    in Edge result end)

  fun assemble_boolean_using equations clauses expected
      (Block {context,named,native_contract,...}) {target,premises} =
    protected expected (fn () =>
    let
      val native=NC.for_work native_contract
      fun syntax value=PV.proof_term context value
      val target=syntax target
      val premises=metadata_map expected (fn (value,edge)=>
        (syntax value,edge_for edge)) premises
      fun view value=case PV.proof_view context value of
          PV.ProofApplication pair=>Boolean.Application pair
        | PV.ProofConstant _=>Boolean.Constant | _=>Boolean.Atom
      fun constant value=case PV.proof_view context value of
          PV.ProofConstant atom=>atom
        | _=>raise ERR "boolean_rule" "constant head changed"
      val result=(case clauses of []=>
        (case equations of []=>Boolean.assemble
        | _=>(W.spend_policy expected 1;
            Boolean.assemble_with_equations equations))
      | _=>(W.spend_policy expected 1;
          Boolean.assemble_with_equations_and_clauses equations clauses))
        {native=native,
         spend=fn amount=>W.spend_policy expected (IntInf.fromInt amount),
         pay=W.spend_policy expected,
         profile=N.compact_profile named,
         type_weight=N.native_type_weight named,
         type_of=PV.proof_type_of context,view=view,constant=constant,
         same=fn (a,b)=>PV.proof_key context a=PV.proof_key context b,
         name=N.name named,theorem=N.theorem named,
         constructor=N.constructor named,closed=N.closed named,
         equality_mp=N.derive named N.EqualityMP,
         conjunction=N.derive_boolean named N.PolicyConjunction,
         implication_mp=N.derive_boolean named N.PolicyImplicationMP,
         error=ERR "policy_sat"} {root=target,premises=premises}
    in Edge result end)

  fun assemble_equality expected block inputs=
    assemble_equality_using [] expected block inputs
  fun assemble_boolean expected block inputs=
    assemble_boolean_using [] [] expected block inputs

  (* Actual typed constructor equations, produced privately from this
     SAME block. Input cursors confer no theorem or Source authority. *)
  fun prepare_atom_equations expected (Block{context,named,...}) aliases=
    let
      (* Actual semantic policy read, template projection and pair helper.
         A fully applied metadata_map creates no partial application. *)
      val _=W.spend_policy expected 3
      val metadata_template= #template_limit(W.semantic_policy expected)
      fun prepare_pair(pair as(left,right))=
        let
          val _=W.spend_policy expected 6
          val left_type=PV.proof_type_of context left
          val right_type=PV.proof_type_of context right
          val a=N.native_type_weight named left_type
          val b=N.native_type_weight named right_type
          val _=W.spend_policy expected(1+a+b)
          val _=if Type.compare(left_type,right_type)=EQUAL then ()else
            raise ERR "atom_aliases" "actual atom pair Type differs"
          (* Four argument fields/record plus retained pair/plan pair.
             All genuine plans are prepared before their first effect. *)
          val _=W.spend_policy expected 5
          val plan=N.prepare_atom_congruence named
            {left=left,right=right,metadata_template=metadata_template}
        in (pair,plan)end
    in metadata_map expected prepare_pair aliases end
  fun execute_atom_equations expected plans=
    let (* One actual execute callback; the map is fully applied. *)
        val _=W.spend_policy expected 1
        fun execute(pair,plan)=
          let val _=W.spend_policy expected 1
              val proof=N.execute_atom_congruence plan
          in (pair,proof)end
    in metadata_map expected execute plans end
  fun atom_equations expected block aliases=
    execute_atom_equations expected
      (prepare_atom_equations expected block aliases)

  fun assemble_boolean_with_atom_aliases expected block
      {target,premises,aliases}=
    let
      (* One projection callback and the final two fields/record, before
         producing any additional native constructor equations. *)
      val _=W.spend_policy expected 4
      val equations=atom_equations expected block aliases
      val proofs=metadata_map expected #2 equations
    in assemble_boolean_using proofs [] expected block
      {target=target,premises=premises}end
    handle primary=>(W.close expected;raise primary)
  (* Genuine fixed Boolean definitions are separate private equations,
     never caller-provided theorem/edge fields or Source slots. *)
  fun assemble_boolean_with_fixed_xors expected
      (block as Block{context,named,...})
      {target,premises,aliases,xors,clause}=
    let
      (* Policy read/projection2, two helpers, projection selector and
         final target/premises record3. All before added native effects. *)
      val _=W.spend_policy expected 8
      val alias_plans=prepare_atom_equations expected block aliases
      val metadata_template= #template_limit(W.semantic_policy expected)
      fun prepare node=
        let
          val _=W.spend_policy expected 3
          val(partial,right)=case PV.proof_view context node of
              PV.ProofApplication pair=>pair
            | _=>raise ERR "fixed_xor" "actual XOR is not an application"
          val _=W.spend_policy expected 3
          val(_,left)=case PV.proof_view context partial of
              PV.ProofApplication pair=>pair
            | _=>raise ERR "fixed_xor" "actual XOR is not binary"
          val _=W.spend_policy expected 6
        in N.prepare_fixed_xor named
          {node=node,left=left,right=right,clause=clause,
           metadata_template=metadata_template}end
      val xor_plans=metadata_map expected prepare xors
      fun execute plan=N.execute_fixed_xor plan
      val equations=execute_atom_equations expected alias_plans
      val aliases=metadata_map expected #2 equations
      val fixed=metadata_map expected execute xor_plans
    in assemble_boolean_using aliases fixed expected block
      {target=target,premises=premises}end
    handle primary=>(W.close expected;raise primary)
  fun assemble_equality_with_atom_aliases expected block
      {rule,target,premises,aliases}=
    let
      (* Final rule/target/premises fields and record before production. *)
      val _=W.spend_policy expected 4
      val equations=atom_equations expected block aliases
    in assemble_equality_using equations expected block
      {rule=rule,target=target,premises=premises}end
    handle primary=>(W.close expected;raise primary)
  fun prepare_using binder_laws expected query packet
      {assertions,originals,closed_laws,roots,native_contract,check_type} =
    protected expected (fn () =>
    let
      (* This owning getter is deliberately outside the action below. *)
      val nodes=GP.query_nodes_with_policy_for expected query
      val scope= #scope nodes
      val native=NC.for_work native_contract
    in W.with_step expected (fn () =>
      let
        (* No caller node or current-query index is adopted. *)
        val original_backing=case originals of []=>NONE | _=>
          let val sources=W.original_sources expected
              val assumptions=SmtReplaySource.assumption_nodes sources
              (* Prepay the actual indexed copy before any held packet is
                 activated. Original ordinals keep their exact order. *)
              fun snapshot []=W.spend_policy expected 2
                | snapshot (_::rest)=
                    (W.spend_policy expected 4;snapshot rest)
              val _=snapshot assumptions
              val denied=SmtReplaySource.denied_goal_node sources
          in SOME {assumptions=Vector.fromList assumptions,denied=denied} end
        val contents=VP.contents packet
        val context= #context contents
        fun step ()=W.spend_policy expected 1
        fun copy_map action []=[]
          | copy_map action (value::rest)=
              (step ();action value::copy_map action rest)
        fun append [] tail=tail
          | append (value::rest) tail=(step ();value::append rest tail)
        fun reverse values=
          let fun loop [] result=result
                | loop (value::rest) result=
                    (step ();loop rest (value::result))
          in loop values [] end
        fun compare_ids (a,b)=(step ();Int.compare (a,b))
        fun zip [] []=[]
          | zip (left::rest) (right::more)=
              (step ();(left,right)::zip rest more)
          | zip _ _=raise ERR "prepare" "assertion count changed"
        fun vector values=
          let fun quote []=()
                | quote (_::rest)=(step ();quote rest)
              val _=quote values
          in Vector.fromList values end
        fun assertion_nodes []=[#denied nodes]
          | assertion_nodes (node::rest)=
              (step ();node::assertion_nodes rest)
        val actual_assertions=assertion_nodes (#assumptions nodes)
        fun correspond [] [] missing=reverse missing
          | correspond (value::rest) (node::more) missing=
              (step ();case PV.corresponds_to_graph_with_policy context
                  scope {value=value,node=node} of
                  PV.Corresponding => correspond rest more missing
                | PV.NeedsGraphOpening held =>
                    correspond rest more (held::missing)
                | PV.DifferentGraphSyntax => raise ERR "prepare"
                    "Value assertion differs from the actual query")
          | correspond _ _ _=raise ERR "prepare" "assertion count changed"
        val current_missing=correspond assertions actual_assertions []
        fun original_node index=
          if index<0 then raise ERR "prepare" "unknown original occurrence"
          else case original_backing of NONE=>
              raise ERR "prepare" "missing original Source owner"
            | SOME {assumptions,denied}=>
                let val _=step ()
                    val count=Vector.length assumptions
                in if index<count then Vector.sub(assumptions,index)
                   else if index=count then denied
                   else raise ERR "prepare" "unknown original occurrence"
                end
        fun reserve []=[]
          | reserve ((index,value)::rest)=
              let val _=step () val node=original_node index
              in {index=index,node=node,value=value}::reserve rest end
        val reserved=case originals of []=>[] | _=>reserve originals
        fun original_correspond [] missing=reverse missing
          | original_correspond (({node,value,...}:original_entry)::rest)
              missing=
              (step ();case PV.corresponds_to_graph_with_policy context
                  scope {value=value,node=node} of
                  PV.Corresponding=>original_correspond rest missing
                | PV.NeedsGraphOpening held=>
                    original_correspond rest (held::missing)
                | PV.DifferentGraphSyntax=>raise ERR "prepare"
                    "Value differs from the original Source occurrence")
        val missing=case reserved of []=>current_missing | _=>
          append current_missing (original_correspond reserved [])
        val all_assertions=case reserved of []=>assertions | _=>
          append assertions (copy_map (fn {value,...}:original_entry=>value)
            reserved)
        fun retain_closed receipt =
          let val _=step ()
              val data=Specialize.data_for receipt
          in {receipt=receipt,node= #law_node data,value= #statement data}
            :closed_witness end
        val retained_closed=case closed_laws of []=>[]
          | _=>copy_map retain_closed closed_laws
        fun retain_binder receipt=
          let val _=step () val data=Binder.data_for receipt
          in {receipt=receipt,node= #law_node data,value= #statement data}
            :binder_witness end
        val retained_binders=case binder_laws of []=>[]
          | _=>copy_map retain_binder binder_laws
        val ordinary_formals=case retained_closed of []=>all_assertions
          | _=>append all_assertions
              (copy_map (fn {value,...}:closed_witness=>value)
                retained_closed)
        val all_formals=case retained_binders of []=>ordinary_formals
          | _=>append ordinary_formals
              (copy_map(fn {value,...}:binder_witness=>value)
                retained_binders)
      in if not (null missing) then NeedsOpening missing else
        let
          fun compare_key ((a,b),(c,d))=
            (step ();case Int.compare (a,c) of EQUAL=>
               (step ();Int.compare (b,d)) | order=>order)
          val keys=ref (Redblackmap.mkDict compare_key)
          val next_key=ref 0
          fun key value=
            let val actual=PV.proof_key context value
                val _=W.spend_policy expected 1
            in case Redblackmap.peek (!keys,actual) of SOME id=>id
              | NONE=>
                  let val id= !next_key val _=next_key:=id+1
                      val _=keys:=Redblackmap.insert (!keys,actual,id)
                  in id end
            end
          val seen=ref (Redblackset.empty compare_ids)
          fun collect [] result=reverse result
            | collect (value::rest) result=
                let val _=step () val id=key value in
                  if Redblackset.member (!seen,id) then collect rest result
                  else
                    let val _=seen:=Redblackset.add (!seen,id)
                        val children=case PV.proof_view context value of
                            PV.ProofApplication (a,b)=>[a,b] | _=>[]
                    in collect (append children rest) (value::result) end
                end
          val source_values=copy_map (PV.proof_term context) all_formals
          val reachable=collect
            (append source_values (copy_map (PV.proof_term context) roots)) []
          val spend=W.spend_policy expected
          val allocated=SmtReplayValueNames.allocate step spend
            context key native check_type ERR append append copy_map copy_map
            all_formals roots source_values reachable
          fun view value=case PV.proof_view context value of
              PV.ProofConstant atom=>N.Constant atom
            | PV.ProofApplication pair=>N.Application pair
            | _=>N.Atom
          val named=N.freeze
            {spend=spend,
             key=key,type_of=PV.proof_type_of context,view=view,
             name=allocated,
             check_type=check_type,
             native_limits=fn()=>NC.for_work native_contract}
            {nodes=reachable,sources=source_values,
             template_limit= #template_limit (#semantic_limits native)}
          val result=Block {query=query,native_contract=native_contract,
            context=context,named=named,nodes=reachable,
            assertions=vector (zip actual_assertions assertions),
            originals=case reserved of []=>NONE | _=>SOME(vector reserved),
            closed_laws=case retained_closed of []=>NONE
              | _=>SOME(vector retained_closed),
            binder_laws=case retained_binders of []=>NONE
              | _=>(W.spend_policy expected 3;
                  SOME(vector retained_binders))}
        in Prepared result end
      end)
    end)
  fun prepare_with_closed_laws expected query packet options =
    prepare_using [] expected query packet options

  fun prepare_with_binder_laws expected query packet
      {assertions,originals,closed_laws,binder_laws,roots,
       native_contract,check_type} =
    prepare_using binder_laws expected query packet
      {assertions=assertions,originals=originals,closed_laws=closed_laws,
       roots=roots,native_contract=native_contract,check_type=check_type}

  fun binder_law_ports_for expected
      (block as Block {binder_laws,...})=protected expected(fn()=>
    let val count=case binder_laws of NONE=>0 | SOME rows=>Vector.length rows
        fun loop position=if position=count then [] else
            (W.spend_policy expected 1;
             W.spend_policy expected 5;
             BinderLawPort{block=block,position=position}::loop(position+1))
    in loop 0 end)
  fun binder_law_source expected
      (block as Block {named,assertions,originals,closed_laws,...})
      (BinderLawPort{position,...})=
    protected expected(fn()=>
    let val _=W.spend_policy expected 1
        val _=W.spend_policy expected 10
        val original_count=case originals of NONE=>0
          | SOME entries=>Vector.length entries
        val closed_count=case closed_laws of NONE=>0
          | SOME entries=>Vector.length entries
        val _=W.spend_policy expected 1
        val slot=Vector.length assertions+original_count+
          closed_count+position
    in Edge(N.source named slot)end)

  (* Empty closed-law specialization preserves the original programme. *)
  fun prepare_with_originals expected query packet
      {assertions,originals,roots,native_contract,check_type} =
    prepare_with_closed_laws expected query packet
      {assertions=assertions,originals=originals,closed_laws=[],roots=roots,
       native_contract=native_contract,check_type=check_type}

  fun closed_law_ports_for expected
      (block as Block {closed_laws,...}) = protected expected (fn()=>
    let val count=case closed_laws of NONE=>0 | SOME rows=>Vector.length rows
        fun loop position=if position=count then []
            else (W.spend_policy expected 1;
              ClosedLawPort {block=block,position=position}::loop(position+1))
    in loop 0 end)
  fun closed_law_source expected
      (block as Block {named,assertions,originals,...})
      (ClosedLawPort {position,...}) =
    protected expected (fn()=>
      let val _=W.spend_policy expected 1
          val original_count=case originals of NONE=>0
            | SOME rows=>Vector.length rows
          val slot=Vector.length assertions+original_count+position
      in Edge (N.source named slot) end)

  (* Existing callers retain precisely the current-query source programme.
     The empty original branch performs no original-Source lookup. *)
  fun prepare expected query packet
      {assertions,roots,native_contract,check_type} =
    prepare_with_originals expected query packet
      {assertions=assertions,originals=[],roots=roots,
       native_contract=native_contract,check_type=check_type}
  (* A passive typed witness for one ACTUAL private edge. It is not a
     native realization and cannot admit arbitrary theorem input. The
     separate finalizer must still construct original-Source witnesses. *)
  datatype realization_input = RealizationInput of
    {block:block,theorem:Thm.thm,
     dependencies:int list,formal_sources:formal_source vector}
  fun realization_input_for expected
      (block as Block {named,assertions,originals,...}) (Edge actual) =
    protected expected (fn () =>
      let val theorem=N.theorem named actual
          val current_count=Vector.length assertions
          val original_count=case originals of NONE=>0 | SOME entries=>
            Vector.length entries
          fun current position=
            if position=current_count then []
            else
              let val _=W.spend_policy expected 1
                  val (node,value)=Vector.sub(assertions,position)
              in {lineage=Current position,node=node,value=value}::
                current(position+1) end
          fun original position=
            if position=original_count then []
            else
              let val {index,node,value}=
                    original_entry_for expected block position
              in {lineage=Original index,node=node,value=value}::
                original(position+1) end
          fun append [] tail=tail
            | append (head::tail) rest=
                (W.spend_policy expected 1;head::append tail rest)
          val entries=append (current 0) (original 0)
          val _=metadata_map expected (fn _=>()) entries
          val formal_sources=Vector.fromList entries
          val dependencies=metadata_filter expected
            (fn index=>index<current_count+original_count)
            (N.dependencies named actual)
          val _=W.spend_policy expected 1
      in RealizationInput {block=block,theorem=theorem,
        dependencies=dependencies,formal_sources=formal_sources} end)
  fun realization_input_data_for expected
      (RealizationInput {block,theorem,dependencies,formal_sources}) =
    let val Block {query,context,named,nodes,assertions,
          native_contract,closed_laws,binder_laws,...}=block
        val _=W.spend_policy expected 1
    in {query=query,context=context,named=named,nodes=nodes,
      assertions=assertions,native_contract=native_contract,
      theorem=theorem,dependencies=dependencies,
      formal_sources=formal_sources,closed_witnesses=closed_laws,
      binder_witnesses=(case binder_laws of NONE=>NONE
        | SOME _=>(W.spend_policy expected 1;binder_laws))} end
  (* Actual packet/context and private named edges are retained together.
     Recorded syntax is not an original Source or an equality receipt. *)
  datatype unit_resolution_plan=UnitResolutionPlan of
    PV.proof_term N.unit_resolution_plan
  fun prepare_unit_resolution_using aliases fallbacks expected
      (block as Block{named,...}) {premises,target}=
    protected expected(fn()=>
      let
        val data=SmtReplayValueClause.data_for
        val target_data=data target
        val inputs=metadata_map expected(fn(occurrences,Edge edge)=>
          {tree= #tree(data occurrences),edge=edge})premises
        val prepare=case aliases of []=>N.prepare_unit_resolution
          | _=>N.prepare_unit_resolution_with_atom_aliases aliases
        val plan=prepare named
          {premises=inputs,target= #tree target_data,
           target_expanded= #expanded target_data,fallbacks=fallbacks,
           tree_view=SmtReplayValueClause.view,
           metadata_template= #template_limit(W.semantic_policy expected)}
        val _=W.spend_policy expected 1
      in UnitResolutionPlan plan end)
  (* The old recorded specialization retains the SAME empty fallbacks. *)
  fun prepare_unit_resolution expected block options=
    prepare_unit_resolution_using [] [] expected block options
  fun execute_unit_resolution expected (UnitResolutionPlan plan)=
    protected expected(fn()=>Edge(N.execute_unit_resolution plan))

  type raw_unit_resolution_plan=unit_resolution_plan
  fun prepare_raw_unit_resolution expected block {batch,premises}=
    protected expected(fn()=>
    let
      val data=SmtReplayValueClause.raw_data_for batch
      val _=W.spend_policy expected 1
      val sources= #head data:: #units data
      fun pair [] []=[]
        | pair(occurrences::rest)(edge::more)=
            let val _=W.spend_policy expected 1
                val saved=SmtReplayValueClause.data_for occurrences
                val proof=compact_theorem_for expected block edge
                val wanted=name expected block(#root saved)
                val _=W.spend_policy expected 1
                val _=if Portable.pointer_eq(Thm.concl proof,wanted)then()
                  else raise ERR "raw_resolution" "actual premise differs"
                val _=W.spend_policy expected 1
                val _=W.spend_policy expected 1
            in (occurrences,edge)::pair rest more end
        | pair _ _=raise ERR "raw_resolution" "ordered premise arity changed"
      val inputs=pair sources premises
      val plan=prepare_unit_resolution_using(#atom_aliases data)
        (#fallbacks data)expected block
        {premises=inputs,target= #target data}
      val _=W.spend_policy expected 1
    in plan end)
  val execute_raw_unit_resolution=execute_unit_resolution
end
