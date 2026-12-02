(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtReplayClause :> SmtReplayClause =
struct
  open SmtReplayGraph SmtReplayProof SmtClause
  structure G = SmtReplayGraph
  structure P = SmtReplayProof
  structure C = SmtClause
  val ERR = Feedback.mk_HOL_ERR "SmtReplayClause"
  type literal = {atom : G.node, negative : bool}
  datatype tree = Empty of G.node
                | Literal of G.node * literal
                | Disjunction of G.node * tree * tree
  datatype occurrences = Occurrences of
    {graph : G.graph, scope : G.scope, root : G.node,
     literals : literal list, tree : tree}
  datatype clause = Clause of
    {block : P.block, graph : G.graph, scope : G.scope,
     literals : literal list, compact : C.clause, proof : P.edge,
     layout : occurrences option}

  fun root (Occurrences {root,...}) = root
  fun recorded (Occurrences {literals,...}) = literals
  fun tree_root (Empty node) = node
    | tree_root (Literal (node,_)) = node
    | tree_root (Disjunction (node,_,_)) = node

  fun discover graph scope literals =
    let
      val negation = G.constant graph scope boolSyntax.negation
      val disjunction = G.constant graph scope boolSyntax.disjunction
      fun literal (entry as {atom,negative} : literal) =
        let
          val _ = if Type.compare (G.type_of graph atom,Type.bool) = EQUAL
            then () else raise ERR "discover" "non-Boolean clause atom"
          val node = if negative then
            G.application graph scope (negation,atom) else atom
        in Literal (node,entry) end
      fun join [] = Empty (G.constant graph scope boolSyntax.F)
        | join [entry] = literal entry
        | join (entry::rest) =
            let
              val left = literal entry
              val right = join rest
              val node = G.application graph scope
                (G.application graph scope
                  (disjunction,tree_root left),tree_root right)
            in Disjunction (node,left,right) end
      val tree = join literals
    in Occurrences {graph = graph,scope = scope,root = tree_root tree,
      literals = literals,tree = tree} end

  fun constant graph atom =
    case G.view graph atom of
      G.Constant _ =>
        let val term = G.representative graph atom in
          if Term.same_const term boolSyntax.T orelse
              Term.same_const term boolSyntax.F then SOME term else NONE
        end
    | _ => NONE
  fun compact_atom graph block atom =
    case constant graph atom of SOME term => term
    | NONE => P.name block atom
  fun compact_literal graph block ({atom,negative} : literal) =
    let val term = compact_atom graph block atom in
      if negative then boolSyntax.mk_neg term else term
    end
  fun compact_literals graph block =
    List.map (compact_literal graph block)

  (* Each step exposes just the recorded constructor. Literal atoms stop
     here; their internal disjunctions and conjunctions are never opened. *)
  fun bridge block (Occurrences {graph,tree,...}) =
    let
      fun atom node = case constant graph node of
          SOME _ => P.definition block node
        | NONE => P.checked block (Thm.REFL (P.name block node))
      fun walk (Empty node) = P.definition block node
        | walk (Literal (node,{atom = operand,negative = false})) =
            atom operand
        | walk (Literal (node,{atom = operand,negative = true})) =
            P.compose block
              (fn [constructor,child] => Thm.TRANS constructor
                  (Thm.AP_TERM boolSyntax.negation child)
                | _ => raise ERR "bridge" "incorrect negation premises")
              [P.constructor block node,atom operand]
        | walk (Disjunction (node,left,right)) =
            P.compose block
              (fn [constructor,left,right] => Thm.TRANS constructor
                  (Thm.MK_COMB
                    (Thm.AP_TERM boolSyntax.disjunction left,right))
                | _ => raise ERR "bridge" "incorrect disjunction premises")
              [P.constructor block node,walk left,walk right]
    in walk tree end

  fun from_source block (layout as Occurrences
      {graph,scope,literals,...}) fact =
    let
      val edge = P.compose block
        (fn [equation,fact] => Thm.EQ_MP equation fact
          | _ => raise ERR "from_source" "incorrect source premises")
        [bridge block layout,fact]
      val compact = C.from_literals (compact_literals graph block literals)
        (P.theorem block edge)
    in Clause {block = block,graph = graph,scope = scope,literals = literals,
      compact = compact,proof = edge,layout = SOME layout} end

  fun literals (Clause {literals,...}) = literals
  fun proof (Clause {proof,...}) = proof
  fun contains literal (Clause {block,graph,compact,...}) =
    C.contains (compact_literal graph block literal) compact

  fun same_literal ({atom = left,negative = l} : literal)
      ({atom = right,negative = r} : literal) = left = right andalso l = r
  fun same_literals left right =
    List.length left = List.length right andalso
    ListPair.allEq (fn (left,right) => same_literal left right) (left,right)

  (* The old clause procedure returns only recorded compact literals.
     Recover identities from that bounded vocabulary, never from residues. *)
  fun finish (Clause {block,graph,scope,...}) vocabulary premises layout
      compact =
    let
      val compact_name = compact_literal graph block
      fun missing () = raise ERR "finish" "unrecorded compact literal"
      fun recover [] = []
        | recover [term] =
            (case List.find (fn literal => Term.aconv term
                (compact_name literal)) vocabulary of
              SOME literal => [literal]
            | NONE => missing ())
        | recover terms =
            let
              (* Index the visited prefix only. Keep its first occurrence
                 for each name and check new nodes in vocabulary order. *)
              val remaining = ref vocabulary
              val seen = ref (Redblackmap.mkDict Term.compare)
              fun scan term =
                case !remaining of
                  [] => missing ()
                | literal :: rest =>
                    let
                      val name = compact_name literal
                      val _ = seen := Redblackmap.insertWith Lib.fst
                        (!seen, name, literal)
                      val _ = remaining := rest
                    in
                      if Term.aconv term name then literal else scan term
                    end
              fun occurrence term =
                case Redblackmap.peek (!seen, term) of
                  SOME literal => literal
                | NONE => scan term
            in List.map occurrence terms end
      val literals = recover (C.literals compact)
      val edge = P.compose block (fn _ => C.theorem compact)
        (List.map proof premises)
    in Clause {block = block,graph = graph,scope = scope,literals = literals,
      compact = compact,proof = edge,layout = layout} end

  fun resolve pivot (first as Clause {block,graph,compact,...})
      (second as Clause {compact = next,...}) =
    Option.map (finish first (literals first @ literals second)
      [first,second] NONE)
      (C.resolve (compact_literal graph block pivot) compact next)
  fun resolve_or_weaken pivot
      (first as Clause {block,graph,compact,...})
      (second as Clause {compact = next,...}) =
    finish first (literals first @ literals second) [first,second] NONE
      (C.resolve_or_weaken (compact_literal graph block pivot) compact next)

  fun to_target (target as Occurrences {literals,...})
      (clause as Clause {block,literals = source_literals,...}) =
    let
      val _ = if same_literals literals source_literals
        then () else raise ERR "to_target" "different recorded literals"
    in P.compose block
      (fn [equation,fact] => Thm.EQ_MP (Thm.SYM equation) fact
        | _ => raise ERR "to_target" "incorrect target premises")
      [bridge block target,proof clause] end

  fun align (target as Occurrences {graph,literals = destination,...})
      (source as Clause {block,compact,layout,...}) =
    let
      val small = C.align (compact_literals graph block destination) compact
    in case small of
        SOME result => SOME (finish source destination [source]
          (SOME target) result)
      | NONE => case layout of
          SOME original => if root original = root target then
            (* Two recorded outer boundaries for the same semantic root.
               Reframe through its compact name and checked constructors. *)
            SOME (from_source block target (to_target original source))
            else NONE
        | NONE => NONE
    end

  fun factor (source as Clause {compact,...}) =
    finish source (literals source) [source] NONE (C.factor compact)

  fun resolve_chain {pivots,premises,target} =
    case premises of
      [] => raise ERR "resolve_chain" "empty premise list"
    | (first as Clause {block,graph,scope,...})::_ =>
        let
          val vocabulary = List.concat (List.map literals premises) @
            (case target of NONE => [] | SOME layout => recorded layout)
          val result = C.resolve_chain
            {pivots = compact_literals graph block pivots,
             premises = List.map (fn Clause {compact,...} => compact) premises,
             target = Option.map
               (compact_literals graph block o recorded) target}
        in case result of
            SOME compact =>
              SOME (finish first vocabulary premises target compact)
          | NONE => case target of
              NONE => NONE
            | SOME wanted =>
                (* Compact names hide compound atoms. Retry only the same
                   ordered chain, without target alignment, then compare
                   its recorded semantic root. No atom syntax is opened. *)
                case C.resolve_chain
                  {pivots = compact_literals graph block pivots,
                   premises = List.map
                     (fn Clause {compact,...} => compact) premises,
                   target = NONE} of
                    NONE => NONE
                  | SOME compact =>
                      let
                        val clause = finish first vocabulary premises
                          NONE compact
                        val original = discover graph scope (literals clause)
                      in if root original = root wanted then
                        SOME (from_source block wanted
                          (to_target original clause))
                        else NONE
                      end
        end
  structure W=SmtReplayInvocationWork
  structure Scope=SmtReplayOwnedScopeReceipt
  structure F=SmtLib_GraphFrontend
  structure Parser=SmtLib_Parser
  val _=SmtReplayOwnedScopeReceipt.description_with_policy_for
  val _=SmtLib_GraphFrontend.clause_occurrences
  val _=SmtLib_Parser.construction_value
  datatype policy_occurrences=PolicyOccurrences of
    {root:G.node,tree:P.policy_clause_tree,
     expanded:P.policy_clause_tree option,literals:literal list,
     roots:G.node list,names:G.node list}
  fun policy_tree_root(P.PolicyClauseFalse node)=node
    | policy_tree_root(P.PolicyClauseLiteral{node,...})=node
    | policy_tree_root(P.PolicyClauseOr{node,...})=node
  fun po_data(PolicyOccurrences data)=data

  (* Keep the ordered payload, including any initial duplicate entries.
     Small inventories use the original list scan. *)
  fun node_inventory tick (nodes : G.node list ref) =
    let
      val index = ref NONE
      fun compare pair = (tick ();Int.compare pair)
      fun insert (node,table) =
        (tick ();Redblackset.add (table,G.node_id node))
      fun indexed table node =
        (tick ();
         if Redblackset.member (table,G.node_id node) then ()
         else
           let val next = insert (node,table)
           in index := SOME next;nodes := node :: !nodes end)
      fun remember node =
        let
          fun scan _ [] = nodes := node :: !nodes
            | scan 0 _ =
                let val table = List.foldl insert (Redblackset.empty compare)
                      (!nodes)
                in index := SOME table;indexed table node end
            | scan left (saved::rest) =
                (tick ();if saved = node then () else scan (left-1) rest)
        in case !index of SOME table => indexed table node
           | NONE => scan 16 (!nodes)
        end
    in remember end

  (* Factory owns one action. An alias remains one literal in tree;
     expanded is separate actual target-only constructor evidence. *)
  fun po_discover_role unit_atom expand_target expected frame
      (term:F.term)=
    ((let
        val graph= #graph(Scope.description_with_policy_for expected frame)
        val target= #node term
        val nodes=ref([]:G.node list)
        val definitions=ref([]:G.node list)
        fun tick()=W.spend_policy expected 1
        val remember_node=node_inventory tick nodes
        val remember_definition=node_inventory tick definitions
        fun own current=(tick();remember_node current)
        fun node current=
          (own current;
           if Type.compare(G.type_of graph current,Type.bool)=EQUAL then ()
           else raise ERR "policy_occurrences" "non-Boolean clause node")
        fun need_constructor current=
          let val _=own current
              val _=remember_definition current
          in case G.view graph current of
              G.Application(operator,_)=>need_constructor operator
            | G.Constant _=>()
            | _=>raise ERR "policy_occurrences"
                "requested constructor has no fixed rator spine"end
        fun is_constant constant current=
          (tick();case G.view graph current of G.Constant _=>
            Term.same_const(G.representative graph current)constant
           | _=>false)
        fun operands constant arity current=
          let fun walk current arguments=
                (tick();case G.view graph current of
                    G.Application(operator,operand)=>
                      walk operator(operand::arguments)
                  | G.Constant _=>
                      if Term.same_const(G.representative graph current)
                          constant andalso List.length arguments=arity
                        then SOME arguments else NONE
                  | _=>NONE)
          in walk current []end
        val semantic_memo=ref
          (Redblackmap.mkDict Int.compare:
            (int,P.policy_clause_tree)Redblackmap.dict)
        fun memo_semantic current compute=
          let val key=G.node_id current
          in case Redblackmap.peek(!semantic_memo,key)of SOME tree=>tree
            | NONE=>
              let val tree=compute()
                  val _=tick()
                  val _=semantic_memo:=Redblackmap.insert
                    (!semantic_memo,key,tree)
              in tree end
          end
        val {literal_node,recorded,semantic}=SmtReplayNamedClause.discover
          {node=node,is_constant=is_constant,operands=operands,
           need_constructor=need_constructor,same_node=op =,
           occurrence_node=Parser.construction_value,root=policy_tree_root,
           clause_false=P.PolicyClauseFalse,
           clause_literal=P.PolicyClauseLiteral,clause_or=P.PolicyClauseOr,
           memo_semantic=memo_semantic,error=ERR "policy_occurrences"}
        fun build()=
          let val _=node target
              val entries=F.clause_occurrences term
              val entries=case entries of [_]=>
                    if is_constant boolSyntax.F target then []else entries
                | _=>entries
              val(tree,literals)=if unit_atom then
                  let val(tree,value)=literal_node target
                  in(tree,[value])end
                else recorded entries target
              val expanded=if expand_target then SOME(semantic target)
                else NONE
          in PolicyOccurrences{root=target,tree=tree,expanded=expanded,
            literals=literals,roots=List.rev(!definitions),
            names=List.rev(!nodes)}end
    in W.with_step expected build end)
     handle primary=>(W.close expected;raise primary))

  fun po_discover expand_target expected frame term=
    po_discover_role false expand_target expected frame term

  fun discover_recorded_with_policy expected frame term=
    po_discover false expected frame term
  fun discover_target_with_policy expected frame term=
    po_discover true expected frame term

  fun roots_with_policy_for saved= #roots(po_data saved)
  fun recorded_with_policy_for saved= #literals(po_data saved)

  datatype policy_clause=PolicyClause of
    {block:P.block,occurrences:policy_occurrences,edge:P.edge}
  datatype policy_resolution=
    PolicyResolution of P.policy_unit_resolution_plan
  val _=SmtReplayProof.prepare_unit_resolution_with_policy
  val _=SmtReplayProof.execute_unit_resolution_with_policy
  fun pc_input(PolicyClause{occurrences,edge,...})=
    {tree= #tree(po_data occurrences),edge=edge}
  fun from_source_with_policy block occurrences edge=
    PolicyClause{block=block,occurrences=occurrences,edge=edge}
  (* Both native phases own their Work action. They never call GP
     factories/queries or another action-owning clause operation. *)
  fun prepare_resolution_with_policy expected
      {premises,target,check_type}=
    ((let val PolicyClause{block,...}=case premises of
              []=>raise ERR "policy_clause" "empty ordered resolution"
            | held::_=>held
      in W.with_step expected(fn()=>
        let val target_data=po_data target
        in PolicyResolution(P.prepare_unit_resolution_with_policy expected
             block{premises=List.map pc_input premises,
                   target= #tree target_data,
                   target_expanded= #expanded target_data,
                   check_type=check_type})end)end)
     handle primary=>(W.close expected;raise primary))
  fun execute_resolution_with_policy expected(PolicyResolution plan)=
    ((W.with_step expected(fn()=>
        P.execute_unit_resolution_with_policy expected plan))
     handle primary=>(W.close expected;raise primary))

  (* Distinct Boolean tags model compact named syntax, not equality of
     original semantic Terms. Node keys denote authentic typed names only. *)
  datatype policy_raw_occurrences=PolicyRawOccurrences of
    {head:policy_occurrences,units:policy_occurrences list,
     target:policy_occurrences,fallbacks:P.policy_clause_tree list,
     roots:G.node list,names:G.node list}
  fun raw_data(PolicyRawOccurrences data)=data

  fun discover_raw_resolution_with_policy expected frame
      {head,units,target}=
    ((let
        val graph= #graph(Scope.description_with_policy_for expected frame)
        (* These factories own separate actions. No caller action encloses
           them; the following metadata phase has no external callback. *)
        val first=discover_recorded_with_policy expected frame head
        val rest=List.map(po_discover_role true false expected frame)units
        val wanted=discover_target_with_policy expected frame target
        val tokens=first::wanted::rest
        fun tick()=W.spend_policy expected 1
        fun fail text=raise ERR "raw_resolution" text
        fun metadata()=
          let
            val roots=ref(List.concat(List.map
              (fn saved=> #roots(po_data saved))tokens))
            val names=ref(List.concat(List.map
              (fn saved=> #names(po_data saved))tokens))
            val remember_name=node_inventory tick names
            val remember_root=node_inventory tick roots
            fun own node=(tick();remember_name node)
            fun boolean node=
              (own node;if Type.compare(G.type_of graph node,Type.bool)=EQUAL
                then ()else fail "non-Boolean dictionary key")
            fun constructor node=
              (own node;
               remember_root node;
               case G.view graph node of G.Constant _=>()
                 | G.Application(operator,operand)=>
                     (own operand;constructor operator)
                 | _=>fail "fallback lacks actual constructor spine")
            fun constant wanted node=
              (boolean node;case G.view graph node of G.Constant _=>
                 Term.same_const(G.representative graph node)wanted
               | _=>false)
            fun operands wanted arity node=
              let fun walk current arguments=
                    (own current;case G.view graph current of
                        G.Application(operator,operand)=>
                          (own operand;walk operator(operand::arguments))
                      | G.Constant _=>
                          if Term.same_const(G.representative graph current)
                              wanted andalso List.length arguments=arity
                            then SOME arguments else NONE
                      | _=>NONE)
              in walk node []end
            val reversed_fallbacks=SmtReplayRawClause.discover
              {tick=tick,error=ERR "raw_resolution",
               boolean=boolean,constructor=constructor,constant=constant,
               operands=operands,node_key=G.node_id,
               compare_node=fn(x,y)=>Int.compare(G.node_id x,G.node_id y),
               compare_key=Int.compare,compare_ordinal=IntInf.compare,
               root=policy_tree_root,
               view=fn tree=>case tree of
                   P.PolicyClauseFalse node=>
                     SmtReplayNamedClause.ClauseFalse node
                 | P.PolicyClauseLiteral data=>
                     SmtReplayNamedClause.ClauseLiteral data
                 | P.PolicyClauseOr data=>SmtReplayNamedClause.ClauseOr data,
               literal=P.PolicyClauseLiteral,
               disjunction=P.PolicyClauseOr,
               copy=fn()=>(),write=fn()=>()}
              {head=fn()=> #tree(po_data first),units=rest,
               unit_tree=fn saved=> #tree(po_data saved),
               target=fn()=>
                 case #expanded(po_data wanted)of SOME tree=>tree
                   | NONE=>fail "actual target expansion missing"}
          in PolicyRawOccurrences{head=first,units=rest,target=wanted,
            fallbacks=List.rev reversed_fallbacks,roots= !roots,names= !names}
          end
    in W.with_step expected metadata end)
     handle primary=>(W.close expected;raise primary))

  fun raw_roots_with_policy_for saved= #roots(raw_data saved)

  fun prepare_raw_resolution_with_policy expected block saved
      {premises,check_type}=
    ((W.with_step expected(fn()=>
        let val data=raw_data saved
            fun source(occurrences,edge)=
              PolicyClause{block=block,occurrences=occurrences,edge=edge}
            val clauses=ListPair.mapEq source(#head data:: #units data,
              premises)
            val wanted=po_data(#target data)
        in PolicyResolution(P.prepare_raw_unit_resolution_with_policy
             expected block
             {premises=List.map pc_input clauses,target= #tree wanted,
              target_expanded= #expanded wanted,fallbacks= #fallbacks data,
              check_type=check_type})end))
     handle primary=>(W.close expected;raise primary))

end
