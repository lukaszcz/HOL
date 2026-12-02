(* Separate context matcher: actual Hyp variables/types are rigid.
   Scalar and explicit quantified routes only; HO need is never no-match. *)
(* Pure graph/type preparation for the local-context rule catalogue.
   Matching is not Cond_rewr orientation, a condition proof or an INST plan. *)
structure SmtLib_LocalContextRuleMatch :> SmtLib_LocalContextRuleMatch =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure P = SmtReplayProof
  structure Ctx = SmtLib_OwnedLocalContextRules
  structure Scope = SmtReplayOwnedScopeReceipt
  val _ = SmtLib_OwnedLocalContextRules.describe_for
  fun catalogue_rows work c = Ctx.rules_for work c
  fun catalogue_facts work c = List.map
    (fn row => #conditional (Ctx.describe_for work row))
    (catalogue_rows work c)
  fun catalogue_originals work c = List.map P.closed_original
    (catalogue_facts work c)
  val _ = SmtReplayGraph.closure_root
  val _ = SmtReplayInvocationWork.with_step
  val _ = SmtReplayProof.record_closed_from_import
  val ERR = Feedback.mk_HOL_ERR "SmtLib_LocalContextRuleMatch"
  datatype terminal = Equality | Positive | Negative
  datatype owner = Owner of
    {work : W.portfolio,graph : G.graph,scope : G.scope,
     catalogue : Ctx.catalogue,rulescope:G.scope,compiled : bool ref}
  fun protected (Owner {work,...}) action = action () handle primary =>
    (W.close work;raise primary)
  fun tick (Owner {work,...}) = W.spend work 1
  fun begin work catalogue =
    let val sources = W.original_sources work
        val scope = S.owning_scope sources
        val rulescope = case catalogue_rows work catalogue of [] => scope
          | row::_ => #scope (Scope.description_for
              (#frame (Ctx.describe_for work row)))
    in Owner {work = work,graph = S.owning_graph sources,scope = scope,
      catalogue = catalogue,rulescope=rulescope,compiled = ref false}
    end handle primary => (W.close work;raise primary)
  structure Shared = SmtLib_RuleMatchSharedFn (struct
    type owner = owner
    datatype terminal = datatype terminal
    fun graph (Owner {graph,...}) = graph
    fun scope (Owner {scope,...}) = scope
    val tick = tick
    fun spend (Owner {work,...}) n = W.spend work n
    val err = ERR
  end)
  structure Walk = Shared.Walk
  open Walk
  datatype operation = datatype Shared.operation
  datatype schema = Schema of
    {owner : owner,index : int,rule : Thm.thm,whole : tree,
     binders : G.node list,free : G.node list,
     rigid_types:Type.hol_type list,conditions : tree list,
     left : tree,
     right : tree option,terminal : terminal,operations : operation list}
  datatype matched = Match of
    {owner : owner,schema : schema,caller : G.scope,traversal : G.scope,
     target : tree,types : (Type.hol_type * Type.hol_type) list,
     arguments : (G.node * tree) list,output : profile option,used : bool ref}
  datatype instance = Instance of
    {matched : matched,theorem : Thm.thm,proof : P.closed_fact}
  datatype result = NoMatch | NeedsHigherOrder | Matched of matched
  fun compile (owner as Owner {work,graph,rulescope,catalogue,compiled,
      ...}) =
    protected owner (fn () => W.with_step work (fn () =>
      let val _ = if !compiled then
            raise ERR "compile" "catalogue compilation already consumed"
            else compiled := true
          val originals = catalogue_originals work catalogue
          val facts = catalogue_facts work catalogue
          val rows = Vector.fromList (catalogue_rows work catalogue)
          fun schemas index rule whole =
            let val metadata = Ctx.describe_for work (Vector.sub (rows,index))
                val fixed = #fixed_variables metadata
                val free = List.filter (fn node =>
                  not (List.exists (fn variable =>
                    Term.term_eq variable (G.representative graph node))
                    fixed)) (free_nodes owner whole)
                (* Hyp types, including types of bound-only variables in
                   the antecedent, are rigid just as in PART_MATCH. *)
                val assumption = G.representative graph
                  (#assumption metadata)
                val rigid = Term.type_vars_in_term assumption
            in List.map (fn {binders,conditions,left,right,terminal,
                  operations} =>
                Schema {owner = owner,index = index,rule = rule,
                  whole = whole,binders = binders,free = free,
                  rigid_types = rigid,conditions = conditions,left = left,
                  right = right,terminal = terminal,operations = operations})
              (Shared.leaves owner "compile" whole) end
      in Shared.compile_rules owner {caller = "compile",scope = rulescope,
        length_mismatch = "fixed catalogue length",originals = originals,
        facts = facts,per_rule = schemas} end))
  fun original (Schema {rule,...}) = rule
  fun context_for expected (Schema {owner=Owner {work,catalogue,...},
      index,...}) =
    Ctx.describe_for work (List.nth (catalogue_rows work catalogue,index))
    handle primary => (W.close expected;raise primary)

  fun prepare (owner as Owner {work,...})
      {schema = schema as Schema
        {binders,free,rigid_types,left,right,...},
       caller,traversal,target} =
    protected owner (fn () =>
       W.with_step work (fn () =>
         case Shared.search owner {binders = binders,free = free,
             rigid_types = rigid_types,left = left,right = right,
             caller = caller,traversal = traversal,target = target,
             admit_target = fn _ => ()} of
           Shared.Missed => NoMatch
         | Shared.HigherOrder => NeedsHigherOrder
         | Shared.Found {target = actual,types,arguments,output} =>
             Matched (Match {owner = owner,schema = schema,
               caller = caller,traversal = traversal,target = actual,
               types = types,arguments = arguments,output = output,
               used = ref false})))
  fun describe_for (Match
      {schema = Schema {index,rule,binders,free,conditions,terminal,...},
       types,arguments,target,output,...}) =
    Shared.describe {rule = rule,index = index,binders = binders,
      free = free,conditions = conditions,terminal = terminal,types = types,
      arguments = arguments,target = target,output = output}
  (* This derives a closed CONDITIONAL instance. The literal first-order
     route does not claim Cond_rewr's orientation/condition solver policy. *)
  fun instantiate (value as Match {owner = owner as Owner {work,...},
      schema = Schema {whole,rule,free,operations,terminal,left,right,...},
      types,arguments,traversal,target,used,...}) {check_type} =
    protected owner (fn () => W.with_step work (fn () =>
      let val {theorem,proof} = Shared.instantiate owner (Shared.Plain work)
            {words = Shared.plain_words,used = used,
             check_type = check_type,whole = whole,rule = rule,free = free,
             operations = operations,terminal = terminal,left = left,
             right = right,target = target,traversal = traversal,
             types = types,arguments = arguments,
             canonical = Shared.Provenance}
      in Instance {matched = value,theorem = theorem,proof = proof} end))
  fun instance_context_for expected
      (Instance {matched=Match {schema,...},...}) =
    context_for expected schema
  fun instance_condition_for expected
      (Instance {matched = Match {owner,traversal,...},proof,...}) index =
    Shared.condition_of owner (Shared.Plain expected) "instance_condition_for"
      {traversal = traversal,proof = proof,index = index}
  fun instance_target_for
      (Instance {matched = Match {target,caller,traversal,...},...}) =
    Shared.target_of target caller traversal
  fun instance_fact_for (Instance {proof,...}) = proof
  fun pattern_for expected (Schema {owner,left,right,...}) =
    Shared.pattern owner "pattern_for" {left = left,right = right}
    handle primary => (W.close expected;raise primary)

end
