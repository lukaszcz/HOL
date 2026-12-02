(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtLib_GraphDeclarationMetadata :> SmtLib_GraphDeclarationMetadata =
struct
  structure Q = SmtLib_GraphQueryAnalysis
  structure M = SmtLib_GraphParserMapping
  structure S = SmtLib_GraphCarrierStore
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphDeclarationMetadata"
  type term_declaration =
    {symbol:M.declaration,domain_sorts:string list,range_sort:string,
     declaration:string}
  type encoding =
    {input:M.node_id,head:M.node_id,atomic_head:Term.term option,
     smt_symbol:string,arity:int}
  type definition =
    {encoding:encoding,replay_head:Term.term,unfolding:Thm.thm}
  type assertion = {scope:SmtReplayGraph.scope,node:SmtReplayGraph.node,
    syntax:M.node_id}
  datatype metadata = Metadata of
    {mapping:M.mapping,type_records:SmtLib.translation_record list,
     term_declarations:term_declaration list,encodings:encoding list,
     definitions:definition list,assertions:assertion list option}
  fun mapping (Metadata {mapping,...}) = mapping
  fun type_records (Metadata {type_records,...}) = type_records
  fun term_declarations (Metadata {term_declarations,...}) =
    term_declarations
  fun encodings (Metadata {encodings,...}) = encodings
  fun definitions (Metadata {definitions,...}) = definitions
  fun assertions (Metadata {assertions,...}) = assertions

  fun freeze_using retain (context:Q.outbound_context)
      {graph,scope,regime,backend,operations,emission} =
    let
      val backend : SmtLib.outbound_backend_context = backend
      val operations : Q.carrier
          SmtLib.outbound_term_translation_operations = operations
      val {types,symbols,encodings=events,...} :
          SmtLib_GraphDispatcher.result = emission
      fun inputs ({input,head,...}:S.encoding) =
        ((#step context) ();[input,head])
      val additional = List.concat (List.map inputs events)
      val tick = #step context
      fun append [] tail=(tick();tail)
        | append(value::rest)tail=(tick();tick();value::append rest tail)
      val assertion_inputs=if retain then
          (tick();tick();tick();tick();
           SOME(append(#assumptions context)[#denied context]))else NONE
      val additional=case assertion_inputs of NONE=>additional
        | SOME roots=>append additional roots
      val {mapping,inputs=ids} = M.freeze_with_inputs context
        {graph=graph,scope=scope,regime=regime,types=types,symbols=symbols,
         inputs=additional}
      fun attach ([],[]) = []
        | attach (({atomic_head,smt_symbol,arity,...}:S.encoding)::rest,
            input::head::ids) =
            ({input=input,head=head,atomic_head=atomic_head,
              smt_symbol=smt_symbol,arity=arity}:encoding) :: attach (rest,ids)
        | attach _ = raise ERR "freeze" "encoding input count changed"
      fun split [] remaining=(tick();tick();([],remaining))
        | split(_::rest)(input::head::remaining)=
            let val _=tick()val _=tick()
                val(encoded_tail,after)=split rest remaining
                val _=tick()val _=tick()val _=tick()
            in(input::head::encoded_tail,after)end
        | split _ _=raise ERR "freeze" "encoding input count changed"
      val(encodings,assertion_ids)=case assertion_inputs of
          NONE=>(attach(events,ids),NONE)
        | SOME roots=>let val(encoded,remaining)=split events ids
          in tick();tick();tick();
            (attach(events,encoded),SOME(roots,remaining))end
      fun hold([],[])=(tick();[])
        | hold(current::rest,id::more)=
            let val _=tick()
                val{scope,node}=case(#graph_node context)current of
                    SOME actual=>actual|NONE=>raise ERR "freeze"
                      "assertion is not authentic graph syntax"
            in({scope=scope,node=node,syntax=id}:assertion)
              ::hold(rest,more)end
        | hold _=raise ERR "freeze" "assertion input count changed"
      val assertions=case assertion_ids of NONE=>NONE
        | SOME roots=>(tick();SOME(hold roots))
      fun declaration ((symbol:S.symbol),(value:M.declaration)) =
        let
          val description = SmtLib.outbound_term_declaration_metadata
            {type_of= #type_of context,
             is_injected_string= #is_injected_string operations,
             is_injected_float= #is_injected_float operations,
             recorded_sorts=fn _ => #sorts symbol,
             sort_of_type=(#sort_of_type backend) regime types}
            regime ((#syntax symbol,#arity symbol),#name symbol)
          val _ = (#step context) ()
        in {symbol=value,domain_sorts= #domain_sorts description,
          range_sort= #range_sort description,
          declaration= #declaration description}:term_declaration end
      val declarations = ListPair.mapEq declaration
        (symbols,M.declarations mapping)
      fun declaration_text document =
        let val chunks = ref []
            fun keep chunk = ((#step context) ();chunks := chunk :: !chunks)
            val _ = SmtLib_OutputFragments.render keep document
        in String.concat (List.rev (!chunks)) end
      val type_records = (#type_declaration_records backend) types
        (List.concat (List.map
          (fn ({declarations,...}:SmtLib_GraphDispatcher.root) =>
            List.map declaration_text declarations) (#roots emission)))
      fun definition (encoding:encoding) =
        case #atomic_head encoding of NONE => NONE | SOME atom =>
          if not (Term.is_const atom) then NONE else Option.map
            (fn SmtLib.EmittedDefinition {replay_head,unfolding,...} =>
              {encoding=encoding,replay_head=replay_head,
               unfolding=unfolding}:definition)
            (SmtLib.definition_for_record (SmtLib.EncodedSymbol
              {hol_term=atom,smt_symbol= #smt_symbol encoding,
               arity= #arity encoding}))
      val definitions = List.mapPartial definition encodings
    in Metadata {mapping=mapping,type_records=type_records,
        term_declarations=declarations,encodings=encodings,
        definitions=definitions,assertions=assertions} end
  fun freeze context options=freeze_using false context options
  fun freeze_with_assertions context options=freeze_using true context options
end
