(* Typed syntax ownership, separate from checked inference. *)
structure SmtLib_GraphValueProof :> SmtLib_GraphValueProof =
struct
  structure G = SmtReplayGraph
  structure W = SmtReplayInvocationWork
  structure S = SmtReplaySource
  structure F = SmtLib_GraphFrontend
  structure B = SmtLib_GraphBackend
  structure PV = SmtLib_GraphParserValue
  structure MD = SmtLib_GraphDeclarationMetadata
  structure BinderScope = SmtReplayOwnedScopeReceipt
  type private_binding =
    {lexical_scope:G.scope,scope:G.scope,marker:PV.value,kind:string,
     source:PV.value option}
  type 'proof contents =
    {proof:'proof,context:PV.context,metadata:MD.metadata,
     graph:G.graph,scope:G.scope,solver:string,
     versions:{requested:string,resolved:string},
     variables:F.value_solver_variable list,
     private_bindings:private_binding list}
  type 'proof parsed = {proof:'proof,close:unit -> unit}
  datatype 'proof packet = Packet of
    {contents:'proof contents,assertions:PV.value list option,
     closed:bool ref,close:unit -> unit}

  fun new expected
      {factory:SmtLib_GraphValueTranslation.session,metadata,proof:'proof,
       requested_version,close} =
    ((let
      val sources = W.original_sources expected
      val {graph,scope} = S.owner_for_scope_guard sources
      val context = #context factory
      val reader = #reader (#session factory)
      val variables = (#solver_variables reader) ()
      (* Temporary lexical LET/abstraction frames may already be closed.
         Their labels are historical DATA. The retained construction scope
         and the actual flexible value carry all usable lifetime identity. *)
      fun private ({scope,marker,kind,source}:F.value_private_binding) =
        (PV.spend context 1;
         {lexical_scope=scope,scope=PV.scope_of context marker,
          marker=marker,kind=kind,source=source}:private_binding)
      val private_bindings = List.map private ((#private_bindings reader) ())
      val contents:'proof contents =
        {proof=proof,context=context,metadata=metadata,graph=graph,scope=scope,
         solver= #solver reader,
         versions={requested=requested_version,resolved= #version reader},
         variables=variables,private_bindings=private_bindings}
      val assertion_values= #assertions factory
      val _=case assertion_values of NONE=>()|SOME _=>PV.spend context 2
    in Packet
        {contents=contents,assertions=assertion_values,closed=ref false,
         close=close}
    end) handle primary => (W.close expected;raise primary))

  fun create expected
      {options,metadata,description,requested_version,tokens} parse =
    ((let
      val factory = SmtLib_GraphValueTranslation.create_session_with_policy
        expected options metadata description tokens
      val pending = ref NONE
      fun finish close =
        let val parsed = Exn.capture close ()
            val released = Exn.capture (#close factory) ()
        in case parsed of Exn.Exn primary => raise primary
          | Exn.Res () => Exn.release released end
      fun run () =
        let val {proof,close} = parse factory
            val _ = pending:=SOME close
            val packet = new expected
              {factory=factory,metadata=metadata,proof=proof,
               requested_version=requested_version,
               close=fn () => finish close}
            val _ = pending:=NONE
        in packet end
      val outcome = Exn.capture (fn () => W.with_step expected run) ()
    in case outcome of Exn.Res packet => packet
      | Exn.Exn primary =>
          (ignore (Exn.capture (fn () =>
             Option.app (fn close => close ()) (!pending)) ());
           ignore (Exn.capture (#close factory) ());raise primary)
    end) handle primary => (W.close expected;raise primary))

  fun contents (Packet {contents,...}) = contents
  fun assertions (Packet {assertions,...}) = assertions
  fun binding_scope_with_policy expected parent binding =
    BinderScope.binding_with_policy expected parent
      (F.scoped_session_binding_origin binding)

  type binding_data =
    {context:PV.context,graph:G.graph,root:G.scope,scope:G.scope,
     parent:BinderScope.receipt,frame:BinderScope.receipt,
     variables:PV.value list,
     descriptors:(string * string * Type.hol_type) list,binders:bool}
  datatype binding_frame = BindingFrame of binding_data

  fun prepare_root_binding_frame_with_policy expected
      (Packet {contents,...}) saved =
    let
      val parent = BinderScope.root_with_policy expected
      val frame = binding_scope_with_policy expected parent saved
      val {scope,variables,descriptors,binders} =
        B.binding_origin_data (F.scoped_session_binding_origin saved)
    in BindingFrame
        {context= #context contents,graph= #graph contents,
         root= #scope contents,scope=scope,parent=parent,frame=frame,
         variables=variables,descriptors=descriptors,binders=binders}
    end

  fun binding_frame_data (BindingFrame data) = data

  fun close (Packet {closed,close,...}) =
    if !closed then () else (closed:=true;close ())
end
