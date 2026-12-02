(* SAME SourcePortfolio assembler, statically specialized to an owner.
   Original private fact/validation datatypes stay inside the sealed owner. *)
functor SmtReplaySourcePortfolioAssemblyFn
  (Input:sig
     type block
     type edge
     type inst_plan
     datatype fact = Fact of
       {identity : int,node : SmtReplayGraph.node,row : row}
     and row = Original of int
       | PolicyOriginal of IntInf.int
       | Closed of SmtReplayCanonGraph.graph_conversion
       | RecordedClosed of SmtReplayProof.closed_fact
       | Transport of SmtReplayCanonGraph.graph_conversion * fact
       | BinderTransport of SmtReplayProof.closed_conversion * fact
       | Apply of {law : fact,premises : fact list}
     type validation
     val policy_inputs : validation ->
       {graph:SmtReplayGraph.graph,sources:SmtReplaySource.sources,
        assumptions:fact list,denied:fact}
     val source:SmtReplayInvocationWork.portfolio -> block -> int -> edge
     val derive:SmtReplayInvocationWork.portfolio -> block ->
       SmtReplayProof.compact_primitive -> edge list -> edge
     val constructor:SmtReplayInvocationWork.portfolio -> block ->
       SmtReplayGraph.node -> edge
     val definition:SmtReplayInvocationWork.portfolio -> block ->
       SmtReplayGraph.node -> edge
     val closed:SmtReplayInvocationWork.portfolio -> block ->
       SmtReplayProof.closed_fact -> edge
     val conversion:SmtReplayInvocationWork.portfolio -> block ->
       SmtReplayProof.closed_conversion -> edge
     val prepare_inst:SmtReplayInvocationWork.portfolio -> block ->
       {substitution:(Term.term,Term.term)Lib.subst,theorem:Thm.thm} ->
       inst_plan
     val execute_inst:SmtReplayInvocationWork.portfolio -> inst_plan -> edge
     val graph_assemble:SmtReplayInvocationWork.portfolio ->
       SmtReplayGraph.graph -> block -> SmtReplayCanonGraph.graph_conversion ->
       edge
     val apply_law:SmtReplayInvocationWork.portfolio -> SmtReplayGraph.graph ->
       block -> {law:SmtReplayGraph.node * edge,target:SmtReplayGraph.node,
         premises:(SmtReplayGraph.node * edge) list} -> edge
     val endpoint:fact -> SmtReplayGraph.node
   end) =
struct
  structure C=SmtReplayCanonGraph
  structure P=SmtReplayProof
  structure W=SmtReplayInvocationWork
  open Input
  fun assembler_with_policy expected value block =
    ((W.with_step expected (fn () =>
      let
        val {graph,assumptions,denied,...} = policy_inputs value
        (* The original Source occurrences are the block's Source prefix. *)
        fun original index = Input.source expected block index
        val built = ref ([]:(fact * Input.edge) list)
        fun saved _ [] = NONE
          | saved fact ((held,edge)::rest) =
              (W.spend_policy expected 1;
               if Portable.pointer_eq (fact,held) then SOME edge else
                 saved fact rest)
        fun rule opcode premises =
          Input.derive expected block opcode premises
        fun equality conversion =
          let val converted=Input.graph_assemble
                expected graph block conversion
          in rule P.EqualityMP
            [Input.constructor expected block
               (C.graph_equality conversion),converted] end
        fun truth () = Input.execute_inst expected
          (Input.prepare_inst expected block
            {substitution=[],theorem=boolTheory.TRUTH})
        fun build (fact as Fact {node,row,...}) =
          (W.spend_policy expected 2;
           case saved fact (!built) of SOME edge => edge
           | NONE =>
             let val edge = case row of
                   Original index => original index
                 | PolicyOriginal index => original (IntInf.toInt index)
                 | RecordedClosed plan => Input.closed expected block plan
                 | BinderTransport (conversion,source) =>
                     let val proof = build source
                         val equality = Input.conversion expected block
                           conversion
                     in rule P.EqualityMP [equality,proof] end
                 | Closed conversion =>
                     let val equation = rule P.Transitivity
                           [equality conversion,
                            Input.definition expected block
                              (C.graph_result conversion)]
                     in rule P.EqualityMP
                       [rule P.Symmetry [equation],truth ()] end
                 | Transport (conversion,source) => rule P.EqualityMP
                     [equality conversion,build source]
                 | Apply {law,premises} =>
                     Input.apply_law expected graph block
                       {law=(endpoint law,build law),target=node,
                        premises=List.map (fn premise =>
                          (endpoint premise,build premise)) premises}
                 val _ = W.spend_policy expected 1
                 val _ = built := (fact,edge):: !built
             in edge end)
        fun query _ [] = NONE
          | query node (fact::rest) =
              (W.spend_policy expected 2;
               if endpoint fact=node then SOME fact else query node rest)
        val queries = assumptions @ [denied]
        fun assemble node =
          W.with_step expected (fn () =>
            (W.spend_policy expected 1;
             Option.map build (query node queries)))
      in assemble end))
     handle primary => (W.close expected;raise primary))

end
