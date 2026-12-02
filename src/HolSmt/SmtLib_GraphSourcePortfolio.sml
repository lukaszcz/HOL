(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtLib_GraphSourcePortfolio :> SmtLib_GraphSourcePortfolio =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure C = SmtReplayCanonGraph
  structure P = SmtReplayProof
  structure R = SmtReplayRules
  structure W = SmtReplayInvocationWork
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphSourcePortfolio"
  (* Private identifiers index exact opaque objects, never proof authority.
     Poly/ML's portable counter is synchronized; overflow cannot reuse IDs. *)
  val next_identity = Portable.make_counter {init = 0,inc = 1}
  structure RP = SmtReplayResourcePolicy
  datatype fact = Fact of {identity : int,node : G.node,row : row}
  and row = Original of int
    | PolicyOriginal of IntInf.int
    | Closed of C.graph_conversion
    | RecordedClosed of P.closed_fact
    | Transport of C.graph_conversion * fact
    | BinderTransport of P.closed_conversion * fact
    | Apply of {law : fact,premises : fact list}
  datatype validation = Validation of
    {graph : G.graph,sources : S.sources,
     assumptions : fact list,goal : G.node,denied : fact,roots : G.node list,
     template_limit : int,closed_facts : P.closed_fact list,
     conversions : P.closed_conversion list}
    | PolicyValidation of
    {graph:G.graph,sources:S.sources,
     limits:RP.semantic_policy,assumptions:fact list,goal:G.node,
     denied:fact,roots:G.node list,closed_facts:P.closed_fact list,
     conversions:P.closed_conversion list}
  fun nodes sources = S.assumption_nodes sources @ [S.denied_goal_node sources]
  fun endpoint (Fact {node,...}) = node
  fun fact node row = Fact {identity = next_identity (),node = node,row = row}
  (* Read the existing denial application without interning a new node. *)
  fun exact_denial graph goal denied =
    let
      val {Name=negation,Ty=negation_type,...} =
        Term.dest_thy_constid boolSyntax.negation
      val _ = if Type.compare (G.type_of graph goal,Type.bool) = EQUAL then
          () else raise Feedback.mk_HOL_ERR "SmtReplayGraph"
            "application" "application operand type mismatch"
    in
      case G.view graph (endpoint denied) of
         G.Application (head,operand) =>
           operand = goal andalso
           Type.compare (G.type_of graph head,negation_type) = EQUAL andalso
           (case G.view graph head of
              G.Constant actual => actual = negation | _ => false)
       | _ => false
    end
  fun original sources index =
    case S.original_node sources index of
      SOME node => fact node (Original index)
    | NONE => raise ERR "original" "original Source occurrence index"
  (* This finite schema admission does not open a binder. Full binder laws
     require the separately checked binder packet producer, not this path. *)
  fun admit limit term =
    let fun walk [] count = ()
          | walk (current :: rest) count =
              if count >= limit then raise ERR "closed" "law exceeds limit"
              else if Term.is_comb current then
                let val (f,x) = Term.dest_comb current in
                  walk (f :: x :: rest) (count+1) end
              else if Term.is_var current orelse Term.is_const current then
                walk rest (count+1)
              else raise ERR "closed" "law needs recorded binder recipe"
    in if limit > 0 then walk [term] 0 else
      raise ERR "closed" "nonpositive law limit" end
  fun closed_using convert graph scope
      {theorem,holes,operands,template_limit} =
    let
      val _ = admit template_limit (Thm.concl theorem)
      val (tags,_) = Tag.dest_tag (Thm.tag theorem)
      val _ = if null (Thm.hyp theorem) andalso
          null (Tag.axioms_of (Thm.tag theorem)) andalso
          List.all (fn tag => tag = "DISK_THM") tags then () else
        raise ERR "closed" "auxiliary schema is not a clean closed law"
      val schema = C.checked_graph_schema graph scope
        {theorem = Drule.EQT_INTRO theorem,holes = holes,operands = operands,
         template_limit = template_limit}
      val node = C.graph_schema_source schema
    in fact node (Closed (convert graph scope schema node)) end
  fun closed graph scope input = closed_using
    (fn graph => fn scope => fn schema => fn node =>
      C.graph_conversion graph scope false
        (fn current => if current = node then SOME schema else NONE) node)
    graph scope input
  fun recorded_closed plan = fact (P.closed_node plan) (RecordedClosed plan)
  fun specialize_recorded graph scope
      {law,operands,template_limit,check_type} =
    let val {theorem,holes} = P.specialize_closed law
          {operands = operands,check_type = check_type}
    in closed graph scope {theorem = theorem,holes = holes,
      operands = operands,template_limit = template_limit} end
  fun transport conversion source =
    if C.graph_source conversion = endpoint source then
      fact (C.graph_result conversion) (Transport (conversion,source))
    else raise ERR "transport" "conversion changed dependency endpoint"
  fun transport_with_work work conversion source =
    transport conversion source handle primary => (W.close work;raise primary)
  fun binder_transport conversion source =
    if P.conversion_source conversion = endpoint source then
      fact (P.conversion_target conversion)
        (BinderTransport (conversion,source))
    else raise ERR "binder_transport" "original dependency endpoint differs"
  fun apply graph scope {law,premises,target} =
    if endpoint law =
        R.implication graph scope (List.map endpoint premises) target
    then fact target (Apply {law = law,premises = premises})
    else raise ERR "apply" "law does not match ordered dependency endpoints"
  (* Work-owned entrypoints meter the Canon inventory walks. Template
     incidence is counted per actual portfolio occurrence; a shared fact is
     expanded at most once. *)
  fun validate_using work graph sources
      {assumptions,goal,denied,template_limit} =
    let
      val graph_roots = case work of NONE => C.graph_roots
        | SOME owner => C.graph_roots_for owner
      val graph_closed_facts = case work of NONE => C.graph_closed_facts
        | SOME owner => C.graph_closed_facts_for owner
      val graph_conversions = case work of NONE => C.graph_conversions
        | SOME owner => C.graph_conversions_for owner
      val originals = nodes sources
      val used = ref 0
      fun charge count =
        if count < 0 orelse count > template_limit - !used then
          raise ERR "validate" "dependency portfolio exceeds template limit"
        else used := !used + count
      val _ = if template_limit > 0 then () else
        raise ERR "validate" "nonpositive original template contract"
      val _ = charge (List.length originals)
      val _ = charge 2 (* query goal and denial incidence *)
      val _ = List.app (fn _ => charge 1) assumptions
      val visited = ref (Redblackset.empty Int.compare)
      val closed_facts = ref ([] : P.closed_fact list)
      val conversions = ref ([] : P.closed_conversion list)
      fun graph_leaves conversion =
        (List.app (fn plan =>
          (charge 1;closed_facts := plan :: !closed_facts))
          (graph_closed_facts conversion);
         List.app (fn plan =>
          (charge 3;conversions := plan :: !conversions))
          (graph_conversions conversion))
      val _ = if exact_denial graph goal denied then () else
        raise ERR "validate" "query denial is not exact negated query goal"
      fun walk [] roots = roots
        | walk (Fact {identity,node,row} :: rest) roots =
            if Redblackset.member (!visited,identity) then walk rest roots
            else let val _ = charge 1
                val _ = visited := Redblackset.add (!visited,identity)
                val roots = node :: roots
            in case row of
                Original _ => walk rest roots
              | PolicyOriginal _ => raise ERR "validate"
                  "policy original needs policy validation"
              | RecordedClosed plan =>
                  (charge 1;closed_facts := plan :: !closed_facts;
                   walk rest roots)
              | Closed conversion =>
                  let val more = graph_roots conversion
                      val _ = graph_leaves conversion
                      val _ = List.app (fn _ => charge 1) more
                  in walk rest (more @ roots) end
              | Transport (conversion,source) =>
                  let val more = graph_roots conversion
                      val _ = graph_leaves conversion
                      val _ = charge 1 (* source dependency edge *)
                      val _ = List.app (fn _ => charge 1) more
                  in walk (source :: rest) (more @ roots) end
              | BinderTransport (conversion,source) =>
                  let val _ = charge 3 (* leaf and both endpoints *)
                      val _ = charge 1 (* original dependency edge *)
                      val _ = conversions := conversion :: !conversions
                  in walk (source :: rest)
                    (P.conversion_source conversion ::
                     P.conversion_target conversion :: roots) end
              | Apply {law,premises} =>
                  let val _ = charge 1 (* law dependency edge *)
                      val _ = List.app (fn _ => charge 1) premises
                  in walk (law :: premises @ rest) roots end
            end
      val roots = walk (denied :: assumptions) (goal :: originals)
    in Validation {graph = graph,sources = sources,
      assumptions = assumptions,goal = goal,denied = denied,roots = roots,
      template_limit = template_limit,
      closed_facts = List.rev (!closed_facts),
      conversions = List.rev (!conversions)} end
  fun validate graph sources input = validate_using NONE graph sources input
  fun original_sources (Validation {sources,...}) = sources
    | original_sources (PolicyValidation {sources,...}) = sources

  (* Original occurrence numbers are generated by this owned walk, not
     projected from a policy ceiling or supplied as caller authority. *)
  fun originals_with_policy work =
    let
      val sources = W.original_sources work
      fun ordered [] (index:IntInf.int) =
            ([],fact (S.denied_goal_node sources) (PolicyOriginal index))
        | ordered (node::rest) index =
            let val head = fact node (PolicyOriginal index)
                val (tail,denied) = ordered rest (index+1)
            in (head::tail,denied) end
      val (assumptions,denied) = ordered (S.assumption_nodes sources) 0
    in {assumptions=assumptions,denied=denied} end

  fun validate_policy_portfolio work {assumptions,goal,denied} =
    let
      val sources = W.original_sources work
      val graph = S.owning_graph sources
      val limits = W.semantic_policy work
      val template = #template_limit limits
      val originals = nodes sources
      val used = ref (0:IntInf.int)
      fun charge count =
        if count < 0 orelse not (RP.allows template (!used+count)) then
          raise ERR "validate_with_policy"
            "dependency portfolio exceeds template limit"
        else used := !used+count
      val _ = if RP.positive template then () else
        raise ERR "validate_with_policy" "nonpositive template contract"
      val _ = List.app (fn _=>charge 1) originals
      val _ = charge 2
      val _ = List.app (fn _=>charge 1) assumptions
      val visited = ref (Redblackset.empty Int.compare)
      val closed_facts = ref ([]:P.closed_fact list)
      val conversions = ref ([]:P.closed_conversion list)
      fun graph_leaves conversion =
        let val roots = C.graph_roots_for work conversion
            val _ = List.app (fn plan=>
              (charge 1;closed_facts := plan :: !closed_facts))
              (C.graph_closed_facts_for work conversion)
            val _ = List.app (fn plan=>
              (charge 3;conversions := plan :: !conversions))
              (C.graph_conversions_for work conversion)
        in roots end
      val _ = if exact_denial graph goal denied then () else
        raise ERR "validate_with_policy"
          "query denial is not exact negated query goal"
      fun walk [] roots = roots
        | walk (Fact {identity,node,row}::rest) roots =
          if Redblackset.member (!visited,identity) then walk rest roots
          else
            let val _ = charge 1
                val _ = visited := Redblackset.add (!visited,identity)
                val roots = node::roots
            in case row of
                 Original _ => walk rest roots
               | PolicyOriginal _ => walk rest roots
               | RecordedClosed plan =>
                   (charge 1;closed_facts := plan :: !closed_facts;
                    walk rest roots)
               | Closed conversion =>
                   let val more = graph_leaves conversion
                       val _ = List.app (fn _=>charge 1) more
                   in walk rest (more@roots) end
               | Transport (conversion,source) =>
                   let val more = graph_leaves conversion val _ = charge 1
                       val _ = List.app (fn _=>charge 1) more
                   in walk (source::rest) (more@roots) end
               | BinderTransport (conversion,source) =>
                   let val _=charge 3 val _=charge 1
                       val _=conversions:=conversion:: !conversions
                   in walk(source::rest)
                     (P.conversion_source conversion::
                      P.conversion_target conversion::roots)end
               | Apply {law,premises} =>
                   (charge 1;List.app (fn _=>charge 1) premises;
                    walk (law::premises@rest) roots)
            end
      val roots = walk (denied::assumptions) (goal::originals)
    in PolicyValidation {graph=graph,sources=sources,
      limits=limits,assumptions=assumptions,goal=goal,denied=denied,
      roots=roots,closed_facts=List.rev (!closed_facts),
      conversions=List.rev (!conversions)} end

  fun validate_portfolio_with_policy work input =
    (validate_policy_portfolio work input
     handle primary => (W.close work;raise primary))

  fun policy_fields _ (PolicyValidation fields) = fields
    | policy_fields rule (Validation _) =
        raise ERR rule "policy portfolio required"

  fun validate_portfolio_with_work work {assumptions,goal,denied} =
    ((let val sources = W.original_sources work
      in validate_using (SOME work) (S.owning_graph sources) sources
        {assumptions = assumptions,goal = goal,denied = denied,
         template_limit = #template_limit (W.semantic_limits work)} end)
     handle primary => (W.close work;raise primary))
  fun source_nodes v = nodes (original_sources v)
  fun processed_assumptions (Validation {assumptions,...}) =
        List.map endpoint assumptions
    | processed_assumptions (PolicyValidation {assumptions,...}) =
        List.map endpoint assumptions
  fun processed_denied_goal (Validation {denied,...}) = endpoint denied
    | processed_denied_goal (PolicyValidation {denied,...}) = endpoint denied
  fun processed_goal (v as Validation {graph,goal,...}) =
        (List.map (G.representative graph) (processed_assumptions v),
         G.representative graph goal)
    | processed_goal (v as PolicyValidation {graph,goal,...}) =
        (List.map (G.representative graph) (processed_assumptions v),
         G.representative graph goal)
  fun roots (Validation {roots,...}) = roots
    | roots (PolicyValidation {roots,...}) = roots
  fun template_limit (Validation {template_limit,...}) = template_limit
    | template_limit (PolicyValidation _) =
        raise ERR "template_limit" "requires policy template getter"
  fun closed_facts (Validation {closed_facts,...}) = closed_facts
    | closed_facts (PolicyValidation {closed_facts,...}) = closed_facts
  fun conversions (Validation {conversions,...}) = conversions
    | conversions (PolicyValidation {conversions,...}) = conversions
  fun prepend_recorded (Validation {graph,sources,assumptions,goal,denied,
                                    template_limit,...}) plans =
        validate graph sources
          {assumptions = List.rev (List.map recorded_closed plans) @
             assumptions,
           goal = goal,denied = denied,template_limit = template_limit}
    | prepend_recorded (PolicyValidation _) _ =
        raise ERR "prepend_recorded" "requires policy entrypoint"
  fun assembler (Validation {graph,assumptions,denied,...}) block =
    let
      fun equality conversion = P.compose block
        (fn [proof,constructor] => Thm.EQ_MP constructor proof
          | _ => raise Fail "portfolio equality constructor")
        [C.graph_assemble graph block conversion,
         P.constructor block (C.graph_equality conversion)]
      val built = ref (Redblackmap.mkDict Int.compare :
        (int,P.edge) Redblackmap.dict)
      fun build (Fact {identity,node,row}) =
        case Redblackmap.peek (!built,identity) of SOME edge => edge
         | NONE => let val edge = case row of
           Original index => P.source block index
         | PolicyOriginal _ =>
             raise ERR "assembler" "requires policy block Source operands"
         | RecordedClosed plan => P.closed block plan
         | Closed conversion => P.compose block
             (fn [eq,truth] => Drule.EQT_ELIM (Thm.TRANS eq truth)
               | _ => raise Fail "portfolio closed fact")
             [equality conversion,
              P.definition block (C.graph_result conversion)]
         | Transport (conversion,source) => P.compose block
             (fn [eq,proof] => Thm.EQ_MP eq proof
               | _ => raise Fail "portfolio transported fact")
             [equality conversion,build source]
         | BinderTransport (conversion,source) => P.compose block
             (fn [eq,proof] => Thm.EQ_MP eq proof
               | _ => raise Fail "portfolio binder transported fact")
             [P.conversion block conversion,build source]
         | Apply {law,premises} => R.apply_law graph block
             {law = (endpoint law,build law),target = node,
              premises = List.map (fn premise =>
                (endpoint premise,build premise)) premises}
             val _ = built := Redblackmap.insert (!built,identity,edge)
           in edge end
      (* Retain the first query fact for each endpoint, as List.find did.
         Build this bounded index once, including denial after assumptions. *)
      fun index (fact,queries) =
        let val id = G.node_id (endpoint fact)
        in case Redblackmap.peek (queries,id) of SOME _ => queries
          | NONE => Redblackmap.insert (queries,id,fact) end
      val queries = List.foldl index (Redblackmap.mkDict Int.compare)
        (assumptions @ [denied])
      val memo = ref (Redblackmap.mkDict Int.compare)
      fun assemble node =
        case Redblackmap.peek (!memo,G.node_id node) of SOME edge => SOME edge
         | NONE => case Redblackmap.peek (queries,G.node_id node) of
             NONE => NONE
             | SOME fact => let val edge = build fact
                 val _ = memo := Redblackmap.insert (!memo,G.node_id node,edge)
               in SOME edge end
    in assemble end
    | assembler (PolicyValidation _) _ =
        raise ERR "assembler" "requires policy block entrypoint"
  fun template_policy (PolicyValidation {limits,...}) = #template_limit limits
    | template_policy (v as Validation _) = RP.from_int (template_limit v)
  fun binder_transport_with_policy work conversion source =
    binder_transport conversion source
    handle primary => (W.close work;raise primary)
  fun policy_assembly_inputs value =
    let val {graph,sources,assumptions,denied,...} =
          policy_fields "policy_assembler" value
    in {graph=graph,sources=sources,assumptions=assumptions,denied=denied} end

  structure OrdinaryPolicyAssembly=SmtReplaySourcePortfolioAssemblyFn
    (struct
       type block=P.block
       type edge=P.edge
       type inst_plan=P.policy_closed_named_inst_plan
       datatype fact = datatype fact
       datatype row = datatype row
       type validation = validation
       val policy_inputs=policy_assembly_inputs
       val nodes=nodes
       val endpoint=endpoint
       val error=ERR
       fun sources _ block=P.sources block
       fun source _ block index=P.source block index
       fun name _ block node=P.name block node
       fun derive expected block opcode premises=
         P.execute_primitive_with_policy expected
           (P.prepare_primitive_with_policy expected block opcode premises)
       val constructor=P.constructor_with_policy
       fun definition _ block node=P.definition block node
       fun closed _ block fact=P.closed block fact
       fun conversion _ block fact=P.conversion block fact
       val prepare_inst=P.prepare_closed_named_inst_with_policy
       val execute_inst=P.execute_closed_named_inst_with_policy
       val graph_assemble=C.graph_assemble_with_policy
       val apply_law=R.apply_implication_law_with_policy
     end)
  val assembler_with_policy=OrdinaryPolicyAssembly.assembler_with_policy

  structure SparseImplicationLaw=SmtReplayImplicationLawFn
    (struct
       type block=P.policy_sparse_block
       type edge=P.policy_sparse_edge
       val owner_for=P.policy_sparse_owner_for
       val theorem=P.policy_sparse_theorem_for
       val name=P.policy_sparse_name_for
       val constructor=P.policy_sparse_constructor_for
       val derive=P.policy_sparse_primitive_for
       fun implication_mp expected block law premise=
         P.policy_sparse_boolean_for expected block
           P.PolicyImplicationMP [law,premise]
       val error=Feedback.mk_HOL_ERR "SmtReplayRules"
     end)
  structure SparsePolicyAssembly=SmtReplaySourcePortfolioAssemblyFn
    (struct
       type block=P.policy_sparse_block
       type edge=P.policy_sparse_edge
       type inst_plan=P.policy_sparse_named_inst_plan
       datatype fact = datatype fact
       datatype row = datatype row
       type validation = validation
       val policy_inputs=policy_assembly_inputs
       val nodes=nodes
       val endpoint=endpoint
       val error=ERR
       val sources=P.policy_sparse_sources_for
       val source=P.policy_sparse_source_for
       val name=P.policy_sparse_name_for
       val derive=P.policy_sparse_primitive_for
       val constructor=P.policy_sparse_constructor_for
       val definition=P.policy_sparse_definition_for
       val closed=P.policy_sparse_closed_for
       val conversion=P.policy_sparse_conversion_for
       val prepare_inst=P.prepare_policy_sparse_named_inst
       val execute_inst=P.execute_policy_sparse_named_inst
       val graph_assemble=C.graph_assemble_sparse_with_policy
       val apply_law=SparseImplicationLaw.apply_implication_law_with_policy
     end)
  val assembler_sparse_with_policy=SparsePolicyAssembly.assembler_with_policy

  (* The positive Goal and ordered processed assumptions, including duplicate
     occurrences. *)
  fun processed_nodes_with_policy_for expected value=
    ((let val {assumptions,goal,...}=
            policy_fields "processed_nodes_with_policy_for" value
      in {assumptions=List.map endpoint assumptions,goal=goal}end)
     handle primary=>(W.close expected;raise primary))

  fun processed_nodes_in_action_with_policy_for expected value =
    ((let
        val {assumptions,goal,...} = policy_fields
          "processed_nodes_in_action_with_policy_for" value
        val _ = W.spend_policy expected 16
        fun copy [] = (W.spend_policy expected 1; [])
          | copy (fact :: rest) =
              (W.spend_policy expected 3; endpoint fact :: copy rest)
      in {assumptions=copy assumptions,goal=goal} end)
     handle primary => (W.close expected;raise primary))

  (* Actual completion keeps the legacy reverse-prepend order. *)
  fun prepend_recorded_with_policy expected value plans=
    ((let val {assumptions,goal,denied,...}=
            policy_fields "prepend_recorded_with_policy" value
      in validate_portfolio_with_policy expected
        {assumptions=List.rev (List.map recorded_closed plans)@assumptions,
         goal=goal,denied=denied}
      end)
     handle primary=>(W.close expected;raise primary))

  fun transport_query_with_policy expected value
      {assumptions=selection,goal=goal_conversion,denied=denied_conversion} =
    ((let val {graph,assumptions,goal,denied,...} =
            policy_fields "transport_query_with_policy" value
      in
      W.with_step expected (fn () =>
        let
          fun spend amount = W.spend_policy expected amount
          fun checked conversion source =
            let
              val _ = spend 4
              val actual = P.conversion_source conversion
              val target = P.conversion_target conversion
              val _ = if actual=source () then () else
                raise ERR "transport_query_with_policy"
                  "conversion starts at a different current endpoint"
              val _ = if Type.compare
                    (G.type_of graph actual,Type.bool)=EQUAL andalso
                  Type.compare (G.type_of graph target,Type.bool)=EQUAL then
                  () else raise ERR "transport_query_with_policy"
                    "query conversion is not Boolean"
            in target end
          fun occurrence index =
            if index < (0:IntInf.int) then
              raise ERR "transport_query_with_policy"
                "negative current assumption occurrence"
            else
              let fun seek remaining facts =
                    (spend 2;case facts of
                       [] => raise ERR "transport_query_with_policy"
                         "current assumption occurrence absent"
                     | fact::rest => if remaining=0 then fact
                         else seek (remaining-1) rest)
              in seek index assumptions end
          fun transported fact NONE = fact
            | transported fact (SOME conversion) =
                (ignore (checked conversion (fn () => endpoint fact));
                 spend 4;binder_transport conversion fact)
          fun select [] = (spend 1;[])
            | select ({occurrence=index,conversion}::rest) =
                let val _ = spend 3
                    val fact = transported (occurrence index) conversion
                in fact::select rest end
          val selected = select selection
          (* Positive syntax is checked here, not added as a proof premise.
             The retained negative fact supplies all final Source transport;
             ordinary validation requires its exact negation of positive. *)
          val positive = case goal_conversion of NONE => goal
            | SOME conversion => checked conversion (fn () => goal)
          val negative = transported denied denied_conversion
        in validate_policy_portfolio expected
            {assumptions=selected,goal=positive,denied=negative}
        end) end)
     handle primary => (W.close expected;raise primary))

  fun current_facts_with_policy_for _
      (PolicyValidation {assumptions,goal,denied,...}) =
        {assumptions=assumptions,goal=goal,denied=denied}
    | current_facts_with_policy_for expected (Validation _) =
      (W.close expected;raise ERR "current_facts_with_policy_for"
        "policy portfolio required")
  fun apply_with_policy work input =
    ((let val sources = W.original_sources work
      in apply (S.owning_graph sources) (S.owning_scope sources) input end)
     handle primary => (W.close work;raise primary))
  structure Scope = SmtReplayOwnedScopeReceipt
  datatype closed_program = ClosedProgram of
    {graph:G.graph,facts:fact list,roots:G.node list,
     closed_facts:P.closed_fact list,conversions:P.closed_conversion list}
  (* Source-bearing rows are rejected recursively: closure does not follow
     from having no currently selected query premises. Every dependency is
     charged to the frame's template. *)
  fun closed_inventory expected graph template inputs =
    let
      val used = ref (0:IntInf.int)
      fun charge amount =
        (W.spend_policy expected amount;used := !used+amount;
         if RP.allows template (!used) then () else
           raise ERR "closed_program" "closed dependency template exceeded")
      val seen = ref (Redblackset.empty Int.compare)
      val roots = ref ([]:G.node list)
      val closed_facts = ref ([]:P.closed_fact list)
      val conversions = ref ([]:P.closed_conversion list)
      fun node current = (charge 1;roots := current :: !roots)
      fun recorded plan = (charge 1;closed_facts := plan :: !closed_facts)
      fun conversion plan = (charge 1;conversions := plan :: !conversions)
      fun visit (Fact {identity,node=current,row}) =
        (charge 1;
         if Redblackset.member (!seen,identity) then () else
           ((case row of
               Closed recipe =>
                 (List.app node
                    (C.graph_roots_with_policy expected graph recipe);
                  List.app recorded (C.graph_closed_facts_for expected recipe);
                  List.app conversion
                    (C.graph_conversions_for expected recipe))
             | RecordedClosed plan => recorded plan
             | Apply {law,premises} => (visit law;List.app visit premises)
             | _ => raise ERR "closed_program"
                 "Source-bearing dependency in closed programme");
            node current;charge 1;
            seen := Redblackset.add (!seen,identity)))
      val _ = List.app visit inputs
    in {roots=List.rev (!roots),closed_facts=List.rev (!closed_facts),
        conversions=List.rev (!conversions)} end
  fun scoped_closed_with_policy expected frame input =
    ((let val {graph,scope,...} =
            Scope.description_with_policy_for expected frame
      in closed_using
          (fn graph => fn scope => fn schema => fn _ =>
            C.graph_schema_leaf graph scope
              {schema=schema,observe=fn () => W.spend_policy expected 1})
          graph scope input end)
     handle primary => (W.close expected;raise primary))
  fun scoped_closed_at_with_policy expected frame
      {theorem,holes,operands,statement,template_limit,type_work_limit} =
    ((let val {graph,scope,...} =
            Scope.description_with_policy_for expected frame
          fun observe () = W.spend_policy expected 1
          val schema=C.checked_closed_graph_schema_at graph scope
            {theorem=theorem,holes=holes,operands=operands,source=statement,
             template_limit=template_limit,type_work_limit=type_work_limit,
             observe=observe,pay=W.spend_policy expected}
          val node=C.graph_schema_source schema
          val conversion=C.graph_schema_leaf graph scope
            {schema=schema,observe=observe}
          val _=observe ()
      in fact node (Closed conversion) end)
     handle primary=>(W.close expected;raise primary))
  fun scoped_apply_with_policy expected frame input =
    ((let val {graph,scope,...} =
            Scope.description_with_policy_for expected frame
      in apply graph scope input end)
     handle primary => (W.close expected;raise primary))
  fun closed_program_with_policy expected frame facts =
    ((let val {graph,limits,...} =
            Scope.description_with_policy_for expected frame
          val data = closed_inventory expected graph
            (#template_limit limits) facts
      in ClosedProgram {graph=graph,facts=facts,roots= #roots data,
        closed_facts= #closed_facts data,conversions= #conversions data} end)
     handle primary => (W.close expected;raise primary))
  fun closed_program_data_with_policy_for
      (ClosedProgram {roots,closed_facts,conversions,...}) =
    {roots=roots,closed_facts=closed_facts,conversions=conversions}
  fun closed_assembler_with_policy expected (ClosedProgram {graph,facts,...})
      block =
    ((W.with_step expected (fn () =>
      let
        val built = ref ([]:(fact * P.edge) list)
        fun saved _ [] = NONE
          | saved fact ((held,edge)::rest) =
              (W.spend_policy expected 1;
               if Portable.pointer_eq (fact,held) then SOME edge else
                 saved fact rest)
        fun rule opcode premises = P.execute_primitive_with_policy expected
          (P.prepare_primitive_with_policy expected block opcode premises)
        fun equality recipe =
          let val converted = C.graph_assemble_with_policy
                expected graph block recipe
          in rule P.EqualityMP [P.constructor_with_policy expected block
            (C.graph_equality recipe),converted] end
        fun truth () = P.execute_closed_named_inst_with_policy expected
          (P.prepare_closed_named_inst_with_policy expected block
            {substitution=[],theorem=boolTheory.TRUTH})
        fun build (fact as Fact {node,row,...}) =
          (W.spend_policy expected 2;
           case saved fact (!built) of SOME edge => edge
           | NONE =>
             let val edge = case row of
                   RecordedClosed plan => P.closed block plan
                 | Closed recipe =>
                     let val equation = rule P.Transitivity
                           [equality recipe,
                            P.definition block (C.graph_result recipe)]
                     in rule P.EqualityMP
                       [rule P.Symmetry [equation],truth ()] end
                 | Apply {law,premises} =>
                     R.apply_implication_law_with_policy expected graph block
                       {law=(endpoint law,build law),target=node,
                        premises=List.map (fn premise =>
                          (endpoint premise,build premise)) premises}
                 | _ => raise ERR "closed_assembler"
                     "Source-bearing dependency in closed programme"
                 val _ = W.spend_policy expected 1
                 val _ = built := (fact,edge):: !built
             in edge end)
        fun query _ [] = NONE
          | query node (fact::rest) =
              (W.spend_policy expected 2;
               if endpoint fact=node then SOME fact else query node rest)
        fun assemble node = W.with_step expected (fn () =>
          (W.spend_policy expected 1;Option.map build (query node facts)))
      in assemble end))
     handle primary => (W.close expected;raise primary))
end
