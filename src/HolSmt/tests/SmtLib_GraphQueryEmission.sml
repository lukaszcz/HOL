(* The shared dispatcher, actual committed metadata and streamed commands. *)
structure SmtLib_GraphQueryEmission :> SmtLib_GraphQueryEmission =
struct
  structure W = SmtReplayInvocationWork
  structure GP = SmtLib_GraphPreprocess
  structure Q = SmtLib_GraphQueryAnalysis
  structure B = SmtLib_GraphBackendSelection
  structure R = SmtLib_GraphQueryRegime
  structure T = SmtLib_GraphTranslation
  structure Features = SmtLib_GraphQueryFeatures
  structure Availability = SmtLib_GraphQueryAvailability
  structure Dispatcher = SmtLib_GraphDispatcher
  structure Metadata = SmtLib_GraphDeclarationMetadata
  structure Fragments = SmtLib_OutputFragments
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphQueryEmission"
  type description =
    {logic:string,logic_reason:string,regime:SmtLib.regime,
     regime_reason:string,features:SmtLib.logic_features,
     has_hol_strings:bool,metadata:Metadata.metadata,
     assertion_nodes:Q.scoped_node list}
  datatype receipt = Receipt of
    {work:W.portfolio,description:description,document:Fragments.doc}

  fun describe_for (Receipt {description,...}) = description

  fun write_for (Receipt {work,document,...}) sink =
    Fragments.render sink document
    handle primary => (W.close work;raise primary)

  fun operations (context:Q.outbound_context) sequence_emission =
    let
      (* Diagnostic heads stay atomic; never force a compound native tree. *)
      fun diagnostic current = case (#view context) current of
          Q.ConstantView atom => Hol_pp.term_to_string atom
        | Q.VariableView (_,atom) => Hol_pp.term_to_string atom
        | _ => "<compound HOL term>"
    in SmtLib_GraphCarrierOperations.make_with_datatypes context
      {sequence_emission=sequence_emission}
      {term_to_string=diagnostic} end

  fun check_reglan (context:Q.outbound_context)
      (operations:Q.carrier SmtLib.outbound_term_translation_operations) =
    let
    val seen = ref (Redblackset.empty
      (Lib.pair_compare (Int.compare,Int.compare)))
    fun preflight [] = ()
      | preflight (current::pending) =
        let val key = (#key context) current in
          if Redblackset.member (!seen,key) then preflight pending
          else
            let val _ = (#step context) ()
                val children = case (#view context) current of
                    Q.ApplicationView (left,right) =>
                      (SmtLib.outbound_check_reglan_application
                         {known_const_matches= #known_const_matches operations,
                          type_of= #type_of context} (left,right);
                       [left,right])
                  | Q.AbstractionView (_,body) => [body]
                  | _ => []
                val _ = seen := Redblackset.add (!seen,key)
            in preflight (children @ pending) end
        end
    in preflight (#goal context :: #assumptions context) end

  fun original_preflight context sequence_emission target =
    (case target of NONE => () | SOME target =>
       ignore (Availability.check context
         {sequence_emission=sequence_emission,target=target});
     check_reglan context (operations context sequence_emission))

  fun prepare_backend work {query,options,open_opaque} =
    ((let val options:SmtLib_TranslationEmissions.options = options
      in T.with_outbound_query_analysis_with_policy work query open_opaque
        (fn context =>
          let val sequence_emission = Features.native_sequence_goal context
              val _ = original_preflight context sequence_emission
                (#target options)
              val selected = B.select context
                {operations=operations context sequence_emission,
                 target= #target options,emit_sequences=true}
          in B.capture_transport work query context selected end)
      end) handle primary => (W.close work;raise primary))

  fun with_finite_input work
      {query,validation,options,open_opaque,native_contract,ordinal,
       check_type} finish =
    ((let
      val options:SmtLib_TranslationEmissions.options = options
    in T.with_outbound_query_analysis_with_policy work query open_opaque
      (fn context =>
        let val sequence_emission = Features.native_sequence_goal context
            val _ = original_preflight context sequence_emission
              (#target options)
        in finish query context
          {validation=validation,
           operations=operations context sequence_emission,
           target= #target options,emit_sequences=true,
           native_contract=native_contract,ordinal=ordinal,
           check_type=check_type}
        end)
    end) handle primary => (W.close work;raise primary))

  fun prepare_finite work request =
    with_finite_input work request (fn query => fn context => fn input =>
      SmtLib_GraphFiniteQueryTransport.prepare_with_selection work
        context input (fn selection => fn preparation =>
          {preparation=preparation,
           backend=B.capture_transport work query context selection}))

  fun prepare_finite_body_query work request =
    with_finite_input work request (fn query => fn context => fn input =>
      SmtLib_GraphFiniteQueryTransport.prepare_with_body_query work
        context input (fn selection => fn preparation => fn bodies =>
          fn plan =>
            {preparation=preparation,bodies=bodies,plan=plan,
             backend=B.capture_transport work query context selection}))

  fun emit_using retain work {query,backend,options,prefix,open_opaque} =
    ((let
      val options:SmtLib_TranslationEmissions.options = options
      fun checkpoint label =
        if OS.Process.getEnv "HOL4_HOLSMT_REPLAY_DIAGNOSTICS" <>
            SOME "1" then () else
          let val audit = W.audit_policy work
          in TextIO.output (TextIO.stdErr,
            "QUERY_EMISSION_WORK phase=" ^ label ^ " charged=" ^
            IntInf.toString (#charged audit) ^ " retired=" ^
            Bool.toString (#retired audit) ^ "\n");
            TextIO.flushOut TextIO.stdErr end
      val _ = checkpoint "query.before"
      val input = GP.query_nodes_with_policy_for work query
      val _ = checkpoint "query.after"
      val graph = #graph input val scope = #scope input
      val original_target = B.target_for_transport backend
      val _ = if #target options=original_target then () else
        raise ERR "emit" "different original solver target"
      val _ = checkpoint "original.before"
      val _ = B.with_original_context_with_policy work backend open_opaque
        (fn {context,sequence_emission,target} =>
          original_preflight context sequence_emission target)
      val _ = checkpoint "original.after"
      val output:Fragments.doc SmtLib.outbound_output_operations =
        {text=Fragments.text,concat=Fragments.concat,join=Fragments.join}
      val _ = checkpoint "transport.before"
      val (description,document) =
        B.with_transported_context_with_policy work backend query open_opaque
          (fn (context,installed) =>
          let
            val state = #state installed
            val sequence_emission = (#sequence_emission state) ()
            val operations = operations context sequence_emission
            val roots = #assumptions context @ [#denied context]
            (* Original boundary checks have already run above. *)
            val selected = R.select context
              {operations=operations,
               request=SmtLib.AutomaticRegime (#dialect options)}
            val regime = #regime selected
            val _ = checkpoint "dispatcher.before"
            val numbered = Lib.mapi (fn index => fn current =>
              (index,current)) roots
            val emission = Dispatcher.emit context
              {operations=operations,regime=regime,
               apply_operator= #apply_operator options,prefix=prefix,
               roots=numbered}
            val _ = checkpoint "dispatcher.after"
            val freeze=if retain then Metadata.freeze_with_assertions
              else Metadata.freeze
            val metadata = freeze context
              {graph=graph,scope=scope,regime=regime,backend=installed,
               operations=operations,emission=emission}
            val _ = checkpoint "metadata.after"
            val declaration_inputs = List.map
              (fn (symbol:SmtLib_GraphCarrierStore.symbol) =>
                (#syntax symbol,#arity symbol)) (#symbols emission)
            val features = #features (Features.infer_features context
              {operations=operations,state=state,regime=regime,roots=roots,
               types= #types emission,declarations=declaration_inputs})
            val _ = checkpoint "features.after"
            val has_nonnullary_uf = List.exists
              (fn (_,arity) => arity > 0) declaration_inputs
            val logic = SmtLib.outbound_select_logic_with_uf regime
              has_nonnullary_uf (#policy options) features
            val presence = Features.string_presence context roots
            fun node_of current = case (#graph_node context) current of
                NONE => raise ERR "emit"
                  "assertion root is not authentic graph syntax"
              | SOME node => ((#step context) ();node)
            val description:description =
              {logic= #logic logic,logic_reason= #reason logic,
               regime=regime,regime_reason= #reason selected,
               features=features,has_hol_strings= #has_hol_strings presence,
               metadata=metadata,assertion_nodes=List.map node_of roots}
            val assertions = List.map
              (fn (root:Dispatcher.root) =>
                (#declarations root,#expression root)) (#roots emission)
            val commands = SmtLib.outbound_query_script output
              {logic= #logic logic,assertions=assertions} @
              SmtLib.outbound_query_tail output (#get_proof options)
          in (description,Fragments.concat commands) end)
      val _ = checkpoint "transport.after"
    in Receipt {work=work,description=description,document=document} end)
     handle primary => (W.close work;raise primary))
  fun emit work options=emit_using false work options
  fun emit_with_assertions work options=emit_using true work options
end
