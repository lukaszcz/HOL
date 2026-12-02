(* Typed parser syntax over the actual durable emitted declaration DAG. *)
structure SmtLib_GraphValueTranslation :> SmtLib_GraphValueTranslation =
struct
  structure W = SmtReplayInvocationWork
  structure F = SmtLib_GraphFrontend
  structure PV = SmtLib_GraphParserValue
  structure M = SmtLib_GraphParserMapping
  structure MB = SmtLib_GraphParserMappingBackend
  structure MD = SmtLib_GraphDeclarationMetadata
  structure D = SmtLib_GraphDatatypeParser
  structure B = SmtLib_GraphBackend
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphValueTranslation"
  type session =
    {session:F.value_session,context:PV.context,close:unit -> unit,
     assertions:PV.value list option,admitted_branch:PV.value -> bool}

  fun create_session_with_policy expected (base:F.value_options)
      metadata description tokens =
    ((let
      val graph = #graph base val scope = #scope base
      val assertion_rows = MD.assertions metadata
      val mapping = MD.mapping metadata
      val types = M.types mapping
      val factory = MB.create expected
        {graph=graph,scope=scope,mapping=mapping,
         import_limit= #import_limit base,literal_limit= #literal_limit base,
         binder_limit= #binder_limit base}
      val context = #context factory
      fun initialise () =
        let
          val configured:F.value_options =
            {graph=graph,scope=scope,logic= #logic base,
             sources= #sources base,sorts=D.sort_dictionary_from_types types,
             binder_lists= #binder_lists base,
             import_limit= #import_limit base,
             literal_limit= #literal_limit base,
             binder_limit= #binder_limit base,
             recipe_limits= #recipe_limits base,special= #special base,
             ascribed= #ascribed base}
          val session = F.create_mapping_session_with_policy factory
            configured description tokens
          val branches = ref (Redblackset.empty Int.compare)
          fun record values = List.app (fn value =>
            (PV.spend context 1;
             branches := Redblackset.add (!branches,PV.key context value)))
            values
          val _ = D.install_with_policy
            {limits= #recipe_limits base,error=ERR} types
            (fn () => SmtLib.parser_datatype_declarations_from_types types)
            session record
          fun admitted_branch value = PV.protect context (fn () =>
            Redblackset.member (!branches,PV.key context value))
          val assertions=case assertion_rows of NONE=>NONE|SOME rows=>
            let val _=PV.spend context 3
                val frame=B.root(#backend factory)
                fun value ({syntax,...}:MD.assertion)=
                  (PV.spend context 2;(#mapping_value factory)frame syntax)
            in SOME(List.map value rows)end
          val _=case assertions of NONE=>()|SOME _=>PV.spend context 1
        in {session=session,context=context,close= #close factory,
          assertions=assertions,admitted_branch=admitted_branch}:session end
      val outcome = Exn.capture (fn () => W.with_step expected
        (fn () => PV.protect context initialise)) ()
    in case outcome of
        Exn.Res result => result
      | Exn.Exn primary =>
          (ignore (Exn.capture (#close factory) ());raise primary)
    end) handle primary => (W.close expected;raise primary))
end
