(* Copyright (c) 2026 The HOL4 contributors. *)

(* Discovery and compact checked normalization of typed replay graphs. *)
structure SmtReplayCanonGraph :> SmtReplayCanonGraph =
struct
  val _ = SmtReplayProof.prepare_primitive
  open SmtReplayGraph SmtReplayProof SmtLib_GraphBackend
  structure G = SmtReplayGraph
  structure P = SmtReplayProof
  structure W = SmtReplayInvocationWork
  val ERR = Feedback.mk_HOL_ERR "SmtReplayCanonGraph"

  (* Graph canonicalization discovers syntax and checked small operator
     schemas before freezing. Callers supply their existing admitted
     small-term conversions to obtain those schemas. *)
  datatype graph_template = Operand of G.node
    | Literal of G.node * Term.term
    | Constructor of G.node * graph_template * graph_template
  fun template_node (Operand node) = node
    | template_node (Literal (node,_)) = node
    | template_node (Constructor (node,_,_)) = node
  datatype graph_schema = GraphSchema of
    {left : graph_template, right : graph_template,
     holes : Term.term list, operands : G.node list, theorem : Thm.thm,
     admitted_size : int}
  datatype graph_step = GraphStep of
    {source : G.node, current : G.node, result : G.node,
     children : (G.node * G.node) option,
     schema : graph_schema option, closed : P.closed_fact option,
     conversion : P.closed_conversion option,continuation : G.node option}
  datatype graph_conversion = GraphConversion of
    {source : G.node, result : G.node, equality : G.node,
     steps : (int,graph_step) Redblackmap.dict}
    | SequenceGraphConversion of
      {source : G.node,result : G.node,equality : G.node,
       first : graph_conversion,second : graph_conversion}
    | ApplicationGraphConversion of
      {source : G.node,result : G.node,equality : G.node,
       left : graph_conversion,right : graph_conversion}

  fun clean_schema theorem =
    let val (oracles,_) = Tag.dest_tag (Thm.tag theorem) in
      List.all (fn oracle => oracle = "DISK_THM") oracles andalso
      List.null (Tag.axioms_of (Thm.tag theorem)) end

  fun checked_graph_schema graph scope
      {theorem,holes,operands,template_limit} =
    let
      (* This grammar has no binders. Reject them on the syntax frontier,
         before a count-only opener can execute native range-Type work. *)
      fun size [] count = count
        | size (term :: rest) count =
            if count >= template_limit then
              raise ERR "checked_graph_schema" "expanded operator schema"
            else if Term.is_comb term then
              let val (operator,operand) = Term.dest_comb term
              in size (operator :: operand :: rest) (count + 1) end
            else if Term.is_abs term then
              raise ERR "checked_graph_schema"
                "binder schema requires a bounded local proof block"
            else size rest (count + 1)
      val admitted_size = size [Thm.concl theorem] 0
      val _ = if List.null (Thm.hyp theorem) andalso clean_schema theorem then
          () else raise ERR "checked_graph_schema"
            "operator schema has assumptions or unexpected tags"
      val (left,right) = Term.dest_eq (Thm.concl theorem)
      val _ = if List.length holes = List.length operands then () else
        raise ERR "checked_graph_schema" "operator schema arity mismatch"
      (* Schema variables are declarations, not lexical references. Two
         distinct holes may intentionally denote the same scoped operand. *)
      val declaration = G.declaration_variable_key graph scope
      val hole_operands = ListPair.zip (holes,operands)
      fun duplicate_hole _ =
        raise ERR "checked_graph_schema" "duplicate typed schema hole"
      val hole_index = List.foldl (fn ((hole,node),index) =>
        let
          val _ = if Term.is_var hole then () else
            raise ERR "checked_graph_schema" "non-variable schema hole"
          val identity = declaration hole
        in
          Redblackmap.insertWith duplicate_hole (index,identity,node)
        end) (Redblackmap.mkDict
          (Lib.pair_compare (String.compare,Int.compare))) hole_operands
      val _ = G.reserve_schema_holes graph hole_operands
      fun tree term =
        if Term.is_var term then
          (case Redblackmap.peek (hole_index,declaration term) of
             SOME node => Operand node
           | NONE => raise ERR "checked_graph_schema"
               "unowned schema variable")
        else if Term.is_const term then
          Literal (G.constant graph scope term,term)
        else if Term.is_comb term then
          let
            val (operator,operand) = Term.dest_comb term
            val left = tree operator and right = tree operand
            val node = G.application graph scope
              (template_node left,template_node right)
          in Constructor (node,left,right) end
        else raise ERR "checked_graph_schema"
          "binder schema requires a bounded local proof block"
      val left_tree = tree left
      val right_tree = tree right
      val _ = ListPair.appEq (fn (hole,node) =>
        ignore (G.resolve_reference graph scope hole node)) (holes,operands)
      (* The typed graph constructors check every application and hole.
         Do not reconstruct the same recipe through the ordinary backend:
         its native Type.compare can unfold a huge annotation on a tiny
         schema. Owned IDs validate syntax, never prove the schema law. *)
    in GraphSchema {left = left_tree,right = right_tree,
      holes = holes,operands = operands,theorem = theorem,
      admitted_size = admitted_size} end

  (* This fast realization is intentionally restricted to fixed Boolean
     annotations. Hard Types and multi-step recipes keep the existing
     compact assembly and annotation-sharing boundary. The checked closed
     declaration itself is the complete compact proof: no definition for
     an unchanged hole's interior is a premise of that proof. *)
  fun realize_boolean_root_schema graph scope
      (GraphConversion {source,result,steps,...}) =
    let
      fun key ty = #2 (G.declaration_variable_key graph scope
        (Term.genvar ty))
      val boolean = key Type.bool
      fun arrows 0 = Type.bool
        | arrows n = Type.--> (Type.bool,arrows (n-1))
      val grammar = List.tabulate (4,key o arrows)
      fun bounded (Operand node) = G.type_id graph node = boolean
        | bounded (Literal (node,_)) =
            List.exists (fn id => id = G.type_id graph node) grammar
        | bounded (Constructor (node,left,right)) =
            List.exists (fn id => id = G.type_id graph node)
              grammar andalso bounded left andalso bounded right
    in case Redblackmap.peek (steps,G.node_id source) of
      SOME (GraphStep {current,continuation = NONE,
        schema = SOME (GraphSchema {left,right,holes,operands,theorem,
                                   admitted_size}),...}) =>
        if current = source andalso template_node left = source andalso
            template_node right = result andalso
            List.length holes <= admitted_size andalso
            List.all (fn node => G.type_id graph node = boolean)
              operands andalso
            bounded left andalso bounded right then
          let
            val substitution = ListPair.mapEq (fn (hole,node) =>
              {redex = hole,residue = G.representative graph node})
              (holes,operands)
            (* Every redex/residue has Boolean Type and every declaration
               annotation is in the fixed grammar above. INST needs no
               hard-Type sharing/preparation of expanded operand interiors. *)
          in SOME (SmtReplayRuleObservation.INST substitution theorem) end
        else NONE
    | _ => NONE end
    | realize_boolean_root_schema _ _ _ = NONE

  fun realize_typed_root_schema graph type_limit
      (GraphConversion {source,result,steps,...}) =
    let
      val remaining = ref type_limit
      exception LargeType
      fun visit_type ty =
        if !remaining <= 0 then raise LargeType
        else (remaining := !remaining-1;
          if Type.is_vartype ty then ()
          else List.app visit_type (#2 (Type.dest_type ty)))
      fun term tm =
        (visit_type (Term.type_of tm);
         if Term.is_comb tm then
           let val (f,x) = Term.dest_comb tm in term f; term x end
         else ())
    in (case Redblackmap.peek (steps,G.node_id source) of
        SOME (GraphStep {current,continuation=NONE,
          schema=SOME (GraphSchema {left,right,holes,operands,theorem,
                                    admitted_size}),...}) =>
          if current=source andalso template_node left=source andalso
              template_node right=result then
            let
              val _ = List.app (fn node => visit_type (G.type_of graph node))
                operands
              val _ = term (Thm.concl theorem)
              val substitution = ListPair.mapEq (fn (hole,node) =>
                {redex=hole,residue=G.representative graph node})
                (holes,operands)
            in SOME (SmtReplayRuleObservation.INST substitution theorem) end
          else NONE
      | _ => NONE) handle LargeType => NONE
    end
    | realize_typed_root_schema _ _ _ = NONE

  fun graph_schema_source (GraphSchema {left,...}) = template_node left
  fun graph_schema_result (GraphSchema {right,...}) = template_node right

  fun closed_endpoints graph fact =
    let
      val equality = P.closed_node fact
      val (partial,right) = case G.view graph equality of
          G.Application pair => pair
        | _ => raise ERR "graph_conversion" "closed leaf is not equality"
      val (head,left) = case G.view graph partial of
          G.Application pair => pair
        | _ => raise ERR "graph_conversion" "closed leaf is not equality"
      (* Inspect only the cached typed operator, never either expanded
         operand. Matching graph application shape alone is insufficient. *)
      val constant = G.representative graph head
      val _ = if Term.is_const constant andalso
          Term.same_const constant boolSyntax.equality andalso
          G.type_id graph left = G.type_id graph right then () else
        raise ERR "graph_conversion" "closed leaf is not typed equality"
    in (left,right) end

  fun graph_conversion_internal graph scope revisit propose
      propose_closed propose_conversion observe pre_propose source =
    let
      val steps = ref (Redblackmap.mkDict Int.compare)
      val active = ref (Redblackset.empty Int.compare)
      fun normalize node =
        (observe ();case Redblackmap.peek (!steps,G.node_id node) of
          SOME (GraphStep {result,...}) => result
        | NONE =>
          let
            val _ = if Redblackset.member (!active,G.node_id node) then
                raise ERR "graph_conversion" "cyclic checked rewrite expansion"
              else active := Redblackset.add (!active,G.node_id node)
            val early = pre_propose node
            val (current,children) = if Option.isSome early then (node,NONE)
              else case G.view graph node of
                G.Application (operator,operand) =>
                  let val left = normalize operator
                      val right = normalize operand
                  in (observe (); (G.application graph scope (left,right),
                      SOME (operator,operand))) end
              | _ => (node,NONE)
            val closed = if Option.isSome early then NONE
              else propose_closed current
            val conversion = if Option.isSome early then NONE else
              case closed of NONE => propose_conversion current
                | SOME _ => NONE
            val schema = case early of SOME schema => SOME schema
              | NONE => (case (closed,conversion) of
                  (NONE,NONE) => propose current | _ => NONE)
            val next = case conversion of SOME plan =>
                if P.conversion_source plan = current then
                  P.conversion_target plan else
                  raise ERR "graph_conversion" "wrong typed leaf endpoint"
              | NONE => (case closed of SOME fact =>
                let val (left,right) = closed_endpoints graph fact
                in if left = current then right else
                  raise ERR "graph_conversion" "wrong closed leaf endpoint"
                end
              | NONE => (case schema of NONE => current
              | SOME schema =>
                if graph_schema_source schema = current then
                  graph_schema_result schema
                else raise ERR "graph_conversion"
                  "wrong checked schema endpoint"))
            val continuation = if revisit andalso next <> current then
                SOME next else NONE
            val result = case continuation of NONE => next
              | SOME next => normalize next
            val step = GraphStep {source = node,current = current,
              result = result,children = children,schema = schema,
              closed = closed,conversion = conversion,
              continuation = continuation}
            val _ = steps := Redblackmap.insert (!steps,G.node_id node,step)
            val _ = active := Redblackset.delete (!active,G.node_id node)
          in result end)
      val result = normalize source
      (* Discover the Boolean endpoint needed by the single realization too.
         Only small typed operator syntax enters the graph here. *)
      val marker = Term.genvar (G.type_of graph source)
      val equality_operator = Term.rator (Term.rator
        (boolSyntax.mk_eq (marker,marker)))
      val _ = observe ()
      val operator = G.constant graph scope equality_operator
      val _ = observe ()
      val partial = G.application graph scope (operator,source)
      val _ = observe ()
      val equality = G.application graph scope (partial,result)
    in GraphConversion
      {source = source,result = result,equality = equality,steps = !steps}
    end

  fun graph_conversion graph scope revisit propose source =
    graph_conversion_internal graph scope revisit propose (fn _ => NONE)
      (fn _ => NONE) (fn () => ()) (fn _ => NONE) source

  fun graph_conversion_with_schema_leaves graph scope
      {revisit,template_limit,propose,pre_propose,local_conversion,observe} =
    if template_limit <= 0 then
      raise ERR "graph_conversion" "nonpositive original template cap"
    else graph_conversion_internal graph scope revisit propose (fn _ => NONE)
      local_conversion observe pre_propose

  fun graph_conversion_with_closed graph scope
      {template_limit,revisit,propose,observe} source =
    if template_limit <= 0 then
      raise ERR "graph_conversion" "nonpositive original template cap"
    else graph_conversion_internal graph scope revisit (fn _ => NONE)
      propose (fn _ => NONE) observe (fn _ => NONE) source

  (* The ordinary step-map conversion behind every legacy operation. *)
  fun legacy_fields _ (GraphConversion fields) = fields
    | legacy_fields rule _ = raise ERR rule "legacy graph conversion required"

  fun legacy_graph_conversions conversion =
    Redblackmap.foldl
      (fn (_,GraphStep {conversion,...},rest) => case conversion of
          NONE => rest | SOME plan => plan :: rest) []
      (#steps (legacy_fields "legacy_graph_conversions" conversion))

  fun legacy_graph_closed_facts conversion =
    Redblackmap.foldl
      (fn (_,GraphStep {closed,...},rest) => case closed of NONE => rest
        | SOME fact => fact :: rest) []
      (#steps (legacy_fields "legacy_graph_closed_facts" conversion))

  fun graph_source (GraphConversion {source,...}) = source
    | graph_source (SequenceGraphConversion {source,...}) = source
    | graph_source (ApplicationGraphConversion {source,...}) = source
  fun graph_result (GraphConversion {result,...}) = result
    | graph_result (SequenceGraphConversion {result,...}) = result
    | graph_result (ApplicationGraphConversion {result,...}) = result
  fun graph_equality (GraphConversion {equality,...}) = equality
    | graph_equality (SequenceGraphConversion {equality,...}) = equality
    | graph_equality (ApplicationGraphConversion {equality,...}) = equality
  fun legacy_graph_roots conversion =
    let val {source,result,equality,steps,...} =
          legacy_fields "legacy_graph_roots" conversion
    in
      equality :: source :: result :: Redblackmap.foldl
        (fn (_,GraphStep {current,schema,closed,conversion,...},roots) =>
          current :: (case closed of NONE => []
            | SOME fact => [P.closed_node fact]) @
          (case conversion of NONE => [] | SOME plan =>
            [P.conversion_source plan,P.conversion_target plan]) @
          (case schema of NONE => roots
            | SOME schema => graph_schema_source schema ::
                graph_schema_result schema :: roots)) [] steps
    end

  (* Inventory traversal also copies lists and probes physical memos.
     Pay before every link/terminal dispatch, not merely emitted witnesses.
     Map size is retained O(1) metadata; this quote covers the complete
     tree walk, empty branches and bounded per-row projection/list copies. *)
  fun inventory_step_map pay steps =
    pay (4+16*IntInf.fromInt (Redblackmap.numItems steps))
  fun inventory_legacy pay project current =
    (inventory_step_map pay
       (#steps (legacy_fields "inventory_legacy" current));
     project current)
  fun inventory_append (pay : IntInf.int -> unit) [] right =
        (pay 1;right)
    | inventory_append pay (item::rest) right =
        (pay 1;item::inventory_append pay rest right)
  fun inventory_map (pay : IntInf.int -> unit) project [] = (pay 1;[])
    | inventory_map pay project (item::rest) =
        (pay 1;project item::inventory_map pay project rest)
  fun inventory_concat pay [] = (pay 1;[])
    | inventory_concat pay (items::rest) =
        (pay 1;inventory_append pay items (inventory_concat pay rest))

  (* Identity memoization concerns proof recipes, not semantic Work credit.
     Every new call builds its own cache; legacy projection order is intact. *)
  fun recipe_nodes_using pay roots conversion =
    let val seen = ref ([] : graph_conversion list)
        fun member _ []=(pay 1;false)
          | member current (old::rest)=
              (pay 1;Portable.pointer_eq(current,old) orelse
                member current rest)
        fun visit current =
          (pay 8;
           if member current (!seen) then []
           else (pay 1;seen := current :: !seen;
             current :: (case current of GraphConversion _ => []
               | SequenceGraphConversion {first,second,...} =>
                   children first second
               | ApplicationGraphConversion {left,right,...} =>
                   children left right)))
        and children first second =
          inventory_append pay (visit first) (visit second)
    in visit conversion end
  fun graph_conversions_using pay conversion =
    inventory_concat pay (inventory_map pay
      (fn current as GraphConversion _ =>
            inventory_legacy pay legacy_graph_conversions current
        | _ => []) (recipe_nodes_using pay false conversion))
  fun graph_conversions conversion =
    graph_conversions_using (fn _ => ()) conversion

  fun graph_closed_facts_using pay conversion =
    inventory_concat pay (inventory_map pay
      (fn current as GraphConversion {steps,...} =>
          (inventory_step_map pay steps;legacy_graph_closed_facts current)
        | _ => []) (recipe_nodes_using pay false conversion))
  fun graph_closed_facts conversion =
    graph_closed_facts_using (fn _ => ()) conversion
  fun graph_roots_using pay conversion =
    inventory_concat pay (inventory_map pay
    (fn current as GraphConversion {steps,...} =>
          (inventory_step_map pay steps;legacy_graph_roots current)
      | current => [graph_equality current,graph_source current,
                    graph_result current])
      (recipe_nodes_using pay true conversion))
  fun graph_roots conversion =
    graph_roots_using (fn _ => ()) conversion

  (* Selected replay owners pass their original Work, which pays for these
     callback-free DATA walks. They are legal in Idle as well as Busy. *)
  fun inventory_for inventory expected conversion =
    (inventory (W.spend_guard_policy expected) conversion
     handle primary => (W.close expected;raise primary))
  val graph_conversions_for = inventory_for graph_conversions_using
  val graph_closed_facts_for = inventory_for graph_closed_facts_using
  val graph_roots_for = inventory_for graph_roots_using

  fun legacy_assemble graph block
      (conversion as GraphConversion {source,equality,steps,...}) =
    let
      val memo = ref (Redblackmap.mkDict Int.compare)
      fun reflexive node = P.checked block (SmtReplayRuleObservation.REFL
        (P.name block node))
      fun trans left right = P.compose block
        (fn [left,right] =>
          SmtReplayRuleObservation.TRANS left
            (SmtReplayTermBridge.exact_left
              (boolSyntax.rhs (Thm.concl left)) right)
          | _ => raise Fail "graph trans premises") [left,right]
      fun expansion (Operand node) = reflexive node
        | expansion (Literal (node,_)) = P.definition block node
        | expansion (Constructor (node,left,right)) =
            let val combined = P.compose block
              (fn [left,right] => SmtReplayRuleObservation.MK_COMB (left,right)
                | _ => raise Fail "graph constructor premises")
              [expansion left,expansion right]
            in trans (P.definition block node) combined end
      fun schema_proof
          (GraphSchema {left,right,holes,operands,theorem,admitted_size}) =
        let
          val substitution = ListPair.mapEq
            (fn (hole,node) => {redex = hole,residue = P.name block node})
            (holes,operands)
          (* The theorem is still a bounded schema; residues are compact
             names. This is not an INST of a realized graph theorem. *)
          val _ = SmtReplayTermBridge.prepare_schema_substitution
            admitted_size theorem substitution
          val instantiated = P.checked block
            (SmtReplayRuleObservation.INST substitution theorem)
          val backwards = P.compose block
            (fn [proof] => SmtReplayRuleObservation.SYM proof
              | _ => raise Fail "graph schema symmetry") [expansion right]
        in trans (expansion left) (trans instantiated backwards) end
      fun assemble node =
        case Redblackmap.peek (!memo,G.node_id node) of SOME edge => edge
        | NONE =>
          let
            val GraphStep
              {current,children,schema,closed,conversion,continuation,...} =
              Redblackmap.find (steps,G.node_id node)
            val initial = case children of NONE => reflexive node
              | SOME (operator,operand) =>
                if current = node then reflexive node else
                let
                  val combined = P.compose block
                    (fn [left,right] => SmtReplayRuleObservation.MK_COMB
                      (left,right)
                      | _ => raise Fail "graph child congruence")
                    [assemble operator,assemble operand]
                  val backwards = P.compose block
                    (fn [proof] => SmtReplayRuleObservation.SYM proof
                      | _ => raise Fail "graph parent symmetry")
                    [P.definition block current]
                in trans (P.definition block node)
                  (trans combined backwards) end
            val oriented = case conversion of SOME plan =>
                trans initial (P.conversion block plan)
              | NONE => (case closed of SOME fact =>
                let val equality = P.closed_node fact
                    val named = P.compose block
                      (fn [proof,constructor] => SmtReplayRuleObservation.EQ_MP
                        constructor proof
                        | _ => raise Fail "graph closed leaf premises")
                      [P.closed block fact,P.constructor block equality]
                in trans initial named end
              | NONE => (case schema of NONE => initial
                | SOME schema => trans initial (schema_proof schema)))
            val result = case continuation of NONE => oriented
              | SOME next => trans oriented (assemble next)
            val _ = memo := Redblackmap.insert (!memo,G.node_id node,result)
          in result end
      val proof = assemble source
      val (operator,right) = case G.view graph equality of
          G.Application pair => pair | _ => raise Fail "graph equality root"
      val (head,left) = case G.view graph operator of
          G.Application pair => pair | _ => raise Fail "graph equality head"
      val actual = P.compose block
        (fn [head,inner,outer] =>
          let
            val inner = SmtReplayRuleObservation.TRANS inner
              (SmtReplayRuleObservation.AP_THM head (P.name block left))
          in SmtReplayRuleObservation.TRANS outer
            (SmtReplayRuleObservation.AP_THM inner (P.name block right)) end
          | _ => raise Fail "graph equality expansion")
        [P.definition block head,P.definition block operator,
         P.definition block equality]
    in P.compose block
      (fn [expansion,proof] => SmtReplayRuleObservation.EQ_MP
        (SmtReplayRuleObservation.SYM expansion) proof
        | _ => raise Fail "graph equality naming") [actual,proof] end
    | legacy_assemble _ _ _ =
        raise ERR "legacy_assemble" "legacy graph conversion required"

  fun assemble_finite_named graph block
      (converted as GraphConversion {source,equality,steps,...}) =
    let
      (* Reject owned blocks before ANY native rule. This is the existing
         unowned checked-edge gate, not a second Work/native permission. *)
      val _ = P.checked block boolTheory.TRUTH
      val memo = ref (Redblackmap.mkDict Int.compare)
      val definitions = ref (Redblackmap.mkDict Int.compare)
      val premises = ref []
      fun theorem edge =
        (premises := edge :: !premises;P.theorem block edge)
      fun definition node =
        case Redblackmap.peek (!definitions,G.node_id node) of
          SOME theorem => theorem
        | NONE =>
            let val theorem = theorem (P.definition block node)
            in definitions := Redblackmap.insert
              (!definitions,G.node_id node,theorem); theorem end
      fun refl node = SmtReplayRuleObservation.REFL (P.name block node)
      val trans = SmtReplayRuleObservation.TRANS
      val sym = SmtReplayRuleObservation.SYM
      val comb = SmtReplayRuleObservation.MK_COMB
      fun expansion (Operand node) = refl node
        | expansion (Literal (node,_)) = definition node
        | expansion (Constructor (node,left,right)) =
            trans (definition node) (comb (expansion left,expansion right))
      fun schema_proof (GraphSchema
          {left,right,holes,operands,theorem,admitted_size}) =
        let
          val substitution = ListPair.mapEq (fn (hole,node) =>
            {redex=hole,residue=P.name block node}) (holes,operands)
          val _ = SmtReplayTermBridge.prepare_schema_substitution
            admitted_size theorem substitution
          val law = SmtReplayRuleObservation.INST substitution theorem
        in trans (expansion left) (trans law (sym (expansion right))) end
      fun assemble node =
        case Redblackmap.peek (!memo,G.node_id node) of SOME theorem => theorem
        | NONE =>
          let
            val GraphStep
              {current,children,schema,closed,conversion,continuation,...} =
              Redblackmap.find (steps,G.node_id node)
            val initial = case children of NONE => refl node
              | SOME (operator,operand) => if current=node then refl node else
                  trans (definition node)
                    (trans (comb (assemble operator,assemble operand))
                      (sym (definition current)))
            val oriented = case conversion of SOME plan =>
                trans initial (theorem (P.conversion block plan))
              | NONE => (case closed of SOME fact =>
                  trans initial (SmtReplayRuleObservation.EQ_MP
                    (theorem
                      (P.constructor block (P.closed_node fact)))
                    (theorem (P.closed block fact)))
                | NONE => (case schema of NONE => initial
                  | SOME schema => trans initial (schema_proof schema)))
            val result = case continuation of NONE => oriented
              | SOME next => trans oriented (assemble next)
            val _ = memo := Redblackmap.insert (!memo,G.node_id node,result)
          in result end
      val proof = assemble source
      val (operator,right) = case G.view graph equality of
          G.Application pair => pair | _ => raise Fail "word equality root"
      val (head,left) = case G.view graph operator of
          G.Application pair => pair | _ => raise Fail "word equality head"
      val inner = trans (definition operator)
        (SmtReplayRuleObservation.AP_THM (definition head) (P.name block left))
      val actual = trans (definition equality)
        (SmtReplayRuleObservation.AP_THM inner (P.name block right))
      val proof = SmtReplayRuleObservation.EQ_MP (sym actual) proof
      (* These are the actual same-block inputs used above, not external
         leaf assumptions. Compose checks the final named Hyp directly and
         records their edges; lifting each Hyp through its own projection
         would repeat a proof already held by this block. *)
    in P.compose block (fn _ => proof) (!premises) end
    | assemble_finite_named _ _ _ =
        raise ERR "graph_assemble_named" "not a finite named conversion"

  fun equality_node graph scope observe source target =
    let val _ = observe ()
        val _ = if G.type_id graph source = G.type_id graph target then () else
          raise ERR "recipe" "different typed endpoints"
        val marker = Term.genvar (G.type_of graph source)
        val head = Term.rator (Term.rator (boolSyntax.mk_eq (marker,marker)))
        val _ = observe () val operator = G.constant graph scope head
        val _ = observe () val partial = G.application graph scope
          (operator,source)
        val _ = observe ()
    in G.application graph scope (partial,target) end
  fun graph_schema_leaf graph scope
      {schema=schema as GraphSchema {left,right,...},observe} =
    let
      val source = template_node left val target = template_node right
      val equality = equality_node graph scope observe source target
      (* Exact checked schema metadata; no ordinary child normalization.
         The existing assembler still prepares/executes its named INST. *)
      val _ = observe ()
      val item = GraphStep {source=source,current=source,result=target,
        children=NONE,schema=SOME schema,closed=NONE,conversion=NONE,
        continuation=NONE}
    in GraphConversion {source=source,result=target,equality=equality,
      steps=Redblackmap.insert
        (Redblackmap.mkDict Int.compare,G.node_id source,item)} end

  fun graph_identity graph scope {observe} node =
    graph_conversion_internal graph scope false (fn _ => NONE)
      (fn _ => NONE) (fn _ => NONE) observe (fn _ => NONE) node
  fun graph_application graph scope {source,left,right,observe} =
    let val _ = observe ()
        val (f,x) = case G.view graph source of G.Application pair => pair
          | _ => raise ERR "graph_application" "source is not application"
        val _ = if graph_source left = f andalso graph_source right = x
          then () else raise ERR "graph_application" "wrong child recipes"
        val _ = observe ()
        val target = G.application graph scope
          (graph_result left,graph_result right)
        val equality = equality_node graph scope observe source target
    in ApplicationGraphConversion {source = source,result = target,
      equality = equality,left = left,right = right} end

  fun graph_sequence graph scope {first,second,observe} =
    let val _ = observe ()
        val _ = if graph_result first = graph_source second then () else
          raise ERR "graph_sequence" "nonmatching recipe endpoints"
        val source = graph_source first val target = graph_result second
        val equality = equality_node graph scope observe source target
    in SequenceGraphConversion {source = source,result = target,
      equality = equality,first = first,second = second} end

  datatype recipe_kind = LegacyStep | ApplicationRecipe | SequenceRecipe
  type recipe_step =
    {id : int,kind : recipe_kind,source : G.node,current : G.node,result :
      G.node,
     children : (int * int) option,prefix : int option,equality : G.node
       option,
     closed : P.closed_fact option,conversion : P.closed_conversion option,
     continuation : int option}
  (* Endpoints narrow the search. Distinct recipes with the same endpoints
     still require exact object identity. *)
  fun recipe_key current = SOME (G.node_id (graph_equality current))

  fun recipe_memo observe =
    let
      val memo = ref (Redblackmap.mkDict
        (fn (a,b) => (observe ();Int.compare (a,b))))
      fun cached current [] = NONE
        | cached current ((old,value)::rest) =
            (observe ();if Portable.pointer_eq (current,old) then SOME value
             else cached current rest)
      fun apply current fresh = (observe ();case recipe_key current of
          NONE => fresh current
        | SOME key =>
            let val entries = Option.getOpt (Redblackmap.peek (!memo,key),[])
            in case cached current entries of
                SOME value => value
              | NONE =>
                  let val value = fresh current
                      val _ = observe ()
                      val _ = memo := Redblackmap.update (!memo,key,fn saved =>
                        (current,value) :: Option.getOpt (saved,[]))
                  in value end
            end)
    in apply end

  fun graph_recipe_steps {observe} conversion =
    let val next = ref 0 val rows = ref ([] : recipe_step list)
        fun fresh () = (observe ();let val id = !next
          in next := id+1;id end)
        fun save (row : recipe_step) =
          (observe ();rows := row :: !rows;#id row)
        val objects = recipe_memo observe
        fun collect current = objects current collect_fresh
        and collect_fresh (GraphConversion {source =
          root_source,equality,steps,...}) =
              let val memo = ref (Redblackmap.mkDict Int.compare)
                  val pending = ref (Redblackset.empty Int.compare)
                  fun visit node =
                    (observe ();case Redblackmap.peek (!memo,G.node_id node) of
                      SOME id => id | NONE =>
                      let val _ = if Redblackset.member
                            (!pending,G.node_id node) then
                              raise ERR "recipe" "cyclic conversion recipe"
                            else pending := Redblackset.add
                              (!pending,G.node_id node)
                          val GraphStep {source,current,result,children,
                            schema,closed,conversion,continuation} =
                            Redblackmap.find (steps,G.node_id node)
                          val _ = case schema of NONE => () | SOME _ =>
                            raise ERR "recipe" "schema quote unavailable"
                          val children = Option.map
                            (fn (a,b) => (visit a,visit b)) children
                          val continuation = Option.map visit continuation
                          val id = fresh ()
                          val _ = save {id = id,kind = LegacyStep,source =
                            source,
                            current = current,result = result,
                            children = children,prefix = NONE,equality = if
                              source = root_source then
                              SOME equality else NONE,closed = closed,
                            conversion = conversion,continuation =
                              continuation}
                          val _ = memo := Redblackmap.insert
                            (!memo,G.node_id node,id)
                          val _ = pending := Redblackset.delete
                            (!pending,G.node_id node)
                      in id end)
              in visit root_source end
          | collect_fresh (SequenceGraphConversion
              {source,result,equality,first,second,...}) =
              let val a = collect first val b = collect second
              in save {id = fresh (),kind = SequenceRecipe,source = source,
                current = graph_result first,result = result,children = NONE,
                prefix = SOME a,equality = SOME equality,closed =
                  NONE,conversion = NONE,
                continuation = SOME b} end
          | collect_fresh (ApplicationGraphConversion
              {source,result,equality,left,right,...}) =
              let val a = collect left val b = collect right
              in save {id = fresh (),kind = ApplicationRecipe,source =
                source,current = result,
                result = result,children = SOME (a,b),prefix = NONE,
                equality = SOME equality,
                closed = NONE,conversion = NONE,continuation = NONE} end
        val root = collect conversion
        (* Each fresh ID is saved immediately. Consumers index by position. *)
    in {root = root,steps = List.rev (!rows)} end

  fun graph_assemble graph block (conversion as GraphConversion _) =
        legacy_assemble graph block conversion
    | graph_assemble graph block conversion =
    let val memo = recipe_memo (fn () => ())
        fun trans a b = P.compose block
              (fn [a,b] => SmtReplayRuleObservation.TRANS a b
                | _ => raise Fail "recipe TRANS premises") [a,b]
        fun named_equality converted proof =
          let val equality = graph_equality converted
              val (partial,right) = case G.view graph equality of
                  G.Application pair => pair
                | _ => raise Fail "recipe equality application"
              val (head,left) = case G.view graph partial of
                  G.Application pair => pair
                | _ => raise Fail "recipe equality head"
              val expansion = P.compose block
                (fn [head,inner,outer] =>
                  let val inner = SmtReplayRuleObservation.TRANS inner
                        (SmtReplayRuleObservation.AP_THM head (P.name block
                          left))
                  in SmtReplayRuleObservation.TRANS outer
                    (SmtReplayRuleObservation.AP_THM inner (P.name block
                      right)) end
                  | _ => raise Fail "recipe equality expansion")
                [P.definition block head,P.definition block partial,
                 P.definition block equality]
          in P.compose block
            (fn [expansion,proof] =>
              SmtReplayRuleObservation.EQ_MP (SmtReplayRuleObservation.SYM
                expansion) proof
              | _ => raise Fail "recipe equality naming") [expansion,proof] end
        fun opened converted =
          P.compose block
            (fn [proof,constructor] => SmtReplayRuleObservation.EQ_MP
              constructor proof
              | _ => raise Fail "recipe named equality")
            [assemble converted,P.constructor block (graph_equality converted)]
        and assemble converted = memo converted assemble_fresh
        and assemble_fresh (converted as GraphConversion _) =
              legacy_assemble graph block converted
          | assemble_fresh (converted as SequenceGraphConversion
            {first,second,...}) =
              named_equality converted (trans (opened first) (opened second))
          | assemble_fresh (converted as ApplicationGraphConversion
              {source,result,equality,left,right,...}) =
              let val combined = P.compose block
                    (fn [a,b] => SmtReplayRuleObservation.MK_COMB (a,b)
                      | _ => raise Fail "recipe application premises")
                    [opened left,opened right]
                  val backwards = P.compose block
                    (fn [proof] => SmtReplayRuleObservation.SYM proof
                      | _ => raise Fail "recipe parent symmetry")
                    [P.definition block result]
              in named_equality converted (trans (P.definition block source)
                (trans combined backwards)) end
    in assemble conversion end

  fun graph_assemble_named graph block (converted as GraphConversion _) =
        assemble_finite_named graph block converted
    | graph_assemble_named graph block converted =
    let
      val memo = recipe_memo (fn () => ())
      fun inspect current = memo current inspect_fresh
      and inspect_fresh (GraphConversion _) = ()
        | inspect_fresh (ApplicationGraphConversion {left,right,...}) =
            (inspect left;inspect right)
        | inspect_fresh (SequenceGraphConversion {first,second,...}) =
            (inspect first;inspect second)
      val _ = inspect converted
    in ignore (P.checked block boolTheory.TRUTH);
       graph_assemble graph block converted
    end

  (* The owned entry consumes only the SAME private recipe descriptor. The
     default graph_assemble and schema route above remain unchanged. *)
  fun graph_assemble_for expected graph block conversion =
    let
      fun spend amount = SmtReplayInvocationWork.spend expected amount
      val {root,steps} = graph_recipe_steps
        {observe = fn () => spend 1} conversion
      (* Recipe IDs start at zero and rows are returned in ID order.
         Count with a debit per cell before allocating the indexed tables. *)
      val count = List.foldl (fn (_,n) => (spend 1;n+1)) 0 steps
      val _ = spend count
      val rows = Vector.fromList steps
      val _ = spend count
      val memo = Array.array (count,NONE : P.edge option)
      fun primitive recipe edges = P.execute_primitive expected
        (P.prepare_primitive expected block recipe edges)
      fun reflexive node = primitive (P.ReflexiveName node) []
      fun trans a b = primitive P.Transitivity [a,b]
      fun symmetry edge = primitive P.Symmetry [edge]
      fun equality_mp equation proof = primitive P.EqualityMP [equation,proof]
      fun step id = (spend 1;Vector.sub (rows,id))
      fun constructor node = case G.view graph node of
          G.Constant _ => P.definition block node
        | G.Application (operator,operand) =>
            trans (P.definition block node)
              (primitive (P.ApplyNamedArgument operand) [constructor operator])
        | _ => reflexive node
      fun named equality proof =
        let val (partial,right) = case G.view graph equality of
                G.Application pair => pair
              | _ => raise ERR "graph_assemble_for" "equality application"
            val (head,left) = case G.view graph partial of
                G.Application pair => pair
              | _ => raise ERR "graph_assemble_for" "equality head"
            val inner = trans (P.definition block partial)
              (primitive (P.ApplyNamedArgument left) [P.definition block head])
            val outer = trans (P.definition block equality)
              (primitive (P.ApplyNamedArgument right) [inner])
        in equality_mp (symmetry outer) proof end
      fun opened id =
        let val edge = assemble id val row = step id
        in case #equality row of NONE => edge
          | SOME equality => equality_mp (constructor equality) edge end
      and assemble id = case (spend 1;Array.sub (memo,id)) of SOME edge => edge
        | NONE =>
          let val row = step id
              val source = #source row val current = #current row
              val initial = case #prefix row of SOME prefix => opened prefix
                | NONE => (case #children row of NONE => reflexive source
                  | SOME (left,right) =>
                    if #kind row = LegacyStep andalso current = source then
                      reflexive source else
                    let val a = if #kind row = ApplicationRecipe then
                                opened left else assemble left
                        val b = if #kind row = ApplicationRecipe then
                                opened right else assemble right
                        val combined = primitive P.Congruence [a,b]
                    in trans (P.definition block source)
                      (trans combined (symmetry (P.definition block current)))
                    end)
              val oriented = case (#closed row,#conversion row) of
                  (NONE,NONE) => initial
                | (SOME fact,NONE) =>
                    trans initial (equality_mp
                      (constructor (P.closed_node fact)) (P.closed block fact))
                | (NONE,SOME leaf) =>
                    trans initial (P.conversion block leaf)
                | _ => raise ERR "graph_assemble_for" "two witness slots"
              val equation = case #continuation row of NONE => oriented
                | SOME next => trans oriented
                    (if #kind row = SequenceRecipe then opened next
                     else assemble next)
              val result = case #equality row of NONE => equation
                | SOME equality => named equality equation
              val _ = spend 2
              val _ = Array.update (memo,id,SOME result)
          in result end
    in assemble root end

  (* Separate authentic legacy-schema grammar. Existing application-only
     descriptors and owned assembler keep their explicit schema refusal. *)
  fun graph_assemble_with_schemas_for expected graph block conversion =
    ((let
      val (source,equality,steps) = case conversion of
          GraphConversion {source,equality,steps,...} =>
            (source,equality,steps)
        | _ => raise ERR "graph_assemble_with_schemas_for"
            "schema producer requires authentic legacy graph recipe"
      val cap = IntInf.fromInt (P.template_limit block)
      val ceiling = IntInf.fromInt
        (SmtReplayInvocationWork.work_limit expected)
      fun spend n = SmtReplayInvocationWork.spend expected n
      fun plus a b = IntInf.min (ceiling+1,a+b)
      fun times a b = IntInf.min (ceiling+1,a*b)
      fun admit amount = if amount > ceiling then
          raise ERR "graph_assemble_with_schemas_for" "schema work ceiling"
        else spend (IntInf.toInt amount)
      fun type_weight ty =
        let val _ = spend 1
        in if Type.is_vartype ty then
            let val name = Type.dest_vartype ty
                val _ = spend (String.size name)
            in plus 1 (IntInf.fromInt (String.size name)) end
           else let val {Thy,Tyop,Args} = Type.dest_thy_type ty
                val _ = spend (String.size Thy + String.size Tyop)
            in List.foldl (fn (arg,total) =>
                 (spend 1;plus total (type_weight arg))) 1 Args end
        end
      fun profile term =
        let val _ = spend 1 val own = type_weight (Term.type_of term)
        in if Term.is_comb term then
            let val _ = spend 1 val (a,b) = Term.dest_comb term
                val (ar,ai,aa) = profile a val (br,bi,ba) = profile b
            in (plus 1 (plus ar br),plus 1 (plus ai bi),
                plus own (plus aa ba)) end
           else if Term.is_abs term then
            let val _ = spend 1 val (binder,body) = Term.dest_abs term
                val domain = type_weight (Term.type_of binder)
                val (raw,inc,ann) = profile body
            in (plus 1 raw,plus 2 inc,plus own (plus domain ann)) end
           else (1,1,own)
        end
      fun amount (raw,inc,ann) = plus raw (plus inc ann)
      fun bound (raw,inc,_) = if raw <= cap andalso inc <= cap then ()
        else raise ERR "graph_assemble_with_schemas_for"
          "instantiated compact schema exceeds original template cap"
      fun template (Operand node) = (spend 1;profile (P.name block node))
        | template (Literal (node,term)) = (spend 1;profile term)
        | template (Constructor (node,left,right)) =
            let val _ = spend 1
                val own = type_weight (G.type_of graph node)
                val (ar,ai,aa) = template left
                val (br,bi,ba) = template right
            in (plus 1 (plus ar br),plus 1 (plus ai bi),
                plus own (plus aa ba)) end
      val plans = ref ([] :
        (graph_schema * P.closed_named_inst_plan) list)
      fun find schema [] = NONE
        | find schema ((held,data)::rest) =
            (spend 1;if Portable.pointer_eq (schema,held) then SOME data
             else find schema rest)
      fun prepare (schema as GraphSchema
          {left,right,holes,operands,theorem,...}) =
        let val _ = spend 1
        in case find schema (!plans) of SOME _ => () | NONE =>
          let
            val input = profile (Thm.concl theorem)
            val hypotheses = Thm.hyp theorem
            val _ = List.app (fn term =>
              let val value = profile term
              in bound value;admit (amount value) end) hypotheses
            val _ = if null hypotheses andalso clean_schema theorem then ()
              else raise ERR "graph_assemble_with_schemas_for"
                "schema is not a clean closed original law"
            val substitution = ListPair.mapEq
              (fn (hole,node) =>
                (spend 1;{redex = hole,residue = P.name block node}))
              (holes,operands)
            val _ = List.app (fn {redex,residue} =>
              (admit (amount (profile redex));
               admit (amount (profile residue)))) substitution
            val (ar,ai,aa) = template left
            val (br,bi,ba) = template right
            val ty = type_weight (G.type_of graph (template_node left))
            (* Equality constant + two applications; every repeated type
               annotation occurs in this authentic virtual output spine. *)
            val output = (plus 3 (plus ar br),plus 3 (plus ai bi),
              plus (plus 6 (times 3 ty)) (plus aa ba))
            val _ = bound input val _ = bound output
            val _ = admit (plus (amount input) (amount output))
            val plan = P.prepare_closed_named_inst expected block
              {substitution=substitution,theorem=theorem}
            val _ = spend 3
            val _ = plans := (schema,plan) :: !plans
          in () end
        end
      (* Every real INST portfolio is admitted before ANY assembly rule. *)
      val _ = Redblackmap.app (fn (_,GraphStep {schema,...}) =>
        (spend 1;Option.app prepare schema)) steps
      fun primitive recipe edges = P.execute_primitive expected
        (P.prepare_primitive expected block recipe edges)
      fun reflexive node = primitive (P.ReflexiveName node) []
      fun trans a b = primitive P.Transitivity [a,b]
      fun symmetry edge = primitive P.Symmetry [edge]
      fun equality_mp equation proof = primitive P.EqualityMP [equation,proof]
      fun expansion (Operand node) = reflexive node
        | expansion (Literal (node,_)) = P.definition block node
        | expansion (Constructor (node,left,right)) =
            trans (P.definition block node)
              (primitive P.Congruence [expansion left,expansion right])
      val schema_proofs = ref ([] : (graph_schema * P.edge) list)
      fun schema_proof (schema as GraphSchema
          {left,right,theorem,admitted_size,...}) =
        case find schema (!schema_proofs) of SOME proof => proof | NONE =>
          let val plan = case find schema (!plans) of
                  SOME actual => actual | NONE =>
                    raise ERR "graph_assemble_with_schemas_for"
                      "unprepared private schema"
              val instantiated = P.execute_closed_named_inst expected plan
              val proof = trans (expansion left)
                (trans instantiated (symmetry (expansion right)))
              val _ = spend 3
              val _ = schema_proofs := (schema,proof) :: !schema_proofs
          in proof end
      val memo = ref ([] : (G.node * P.edge) list)
      fun lookup node [] = NONE
        | lookup node ((saved,edge)::rest) =
            (spend 1;if node = saved then SOME edge else lookup node rest)
      fun constructor node = case G.view graph node of
          G.Constant _ => P.definition block node
        | G.Application (operator,operand) =>
            trans (P.definition block node)
              (primitive (P.ApplyNamedArgument operand) [constructor operator])
        | _ => reflexive node
      fun assemble node =
        (case lookup node (!memo) of
          SOME edge => edge | NONE =>
          let val _ = spend 1
              val GraphStep {current,children,schema,closed,conversion,
                continuation,...} = Redblackmap.find (steps,G.node_id node)
              val initial = case children of NONE => reflexive node
                | SOME (a,b) => if current = node then reflexive node else
                    trans (P.definition block node)
                      (trans (primitive P.Congruence [assemble a,assemble b])
                        (symmetry (P.definition block current)))
              val oriented = case (schema,closed,conversion) of
                  (NONE,NONE,NONE) => initial
                | (SOME actual,NONE,NONE) => trans initial (schema_proof
                  actual)
                | (NONE,SOME fact,NONE) => trans initial
                    (equality_mp (constructor (P.closed_node fact))
                      (P.closed block fact))
                | (NONE,NONE,SOME leaf) =>
                    trans initial (P.conversion block leaf)
                | _ => raise ERR "graph_assemble_with_schemas_for"
                    "multiple semantic witness slots"
              val result = case continuation of NONE => oriented
                | SOME next => trans oriented (assemble next)
              val _ = spend 3 val _ = memo := (node,result) :: !memo
          in result end)
      val proof = assemble source
      val (partial,right) = case G.view graph equality of
          G.Application pair => pair | _ =>
            raise ERR "graph_assemble_with_schemas_for" "equality application"
      val (head,left) = case G.view graph partial of
          G.Application pair => pair | _ =>
            raise ERR "graph_assemble_with_schemas_for" "equality head"
      val inner = trans (P.definition block partial)
        (primitive (P.ApplyNamedArgument left) [P.definition block head])
      val outer = trans (P.definition block equality)
        (primitive (P.ApplyNamedArgument right) [inner])
    in equality_mp (symmetry outer) proof end)
      handle primary =>
        (SmtReplayInvocationWork.close expected;raise primary))

  (* Called inside the caller's SAME Work action. All proof effects use
     fixed policy recipes and the actual contract retained by this block. *)
  structure OrdinaryPolicyAssembly=SmtReplayCanonAssemblyFn
    (struct
       type block=P.block
       type edge=P.edge
       type inst_plan=P.policy_closed_named_inst_plan
       datatype graph_template = datatype graph_template
       datatype graph_schema = datatype graph_schema
       datatype graph_step = datatype graph_step
       datatype graph_conversion = datatype graph_conversion
       val graph_equality=graph_equality
       val error=ERR
       fun name _ block node=P.name block node
       fun definition _ block node=P.definition block node
       val constructor=P.constructor_with_policy
       fun closed _ block fact=P.closed block fact
       fun conversion _ block fact=P.conversion block fact
       fun derive expected block recipe edges=
         P.execute_primitive_with_policy expected
           (P.prepare_primitive_with_policy expected block recipe edges)
       val prepare_inst=P.prepare_closed_named_inst_with_policy
       val execute_inst=P.execute_closed_named_inst_with_policy
     end)
  val graph_assemble_with_policy=
    OrdinaryPolicyAssembly.graph_assemble_with_policy

end
