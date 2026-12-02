(* A parser-owned Value packet certifies no inference or Source fact. *)
signature SmtLib_GraphValueProof =
sig
  type 'proof packet
  type private_binding =
    {lexical_scope:SmtReplayGraph.scope,scope:SmtReplayGraph.scope,
     marker:SmtLib_GraphParserValue.value,kind:string,
     source:SmtLib_GraphParserValue.value option}
  type 'proof contents =
    {proof:'proof,context:SmtLib_GraphParserValue.context,
     metadata:SmtLib_GraphDeclarationMetadata.metadata,
     graph:SmtReplayGraph.graph,scope:SmtReplayGraph.scope,solver:string,
     versions:{requested:string,resolved:string},
     variables:SmtLib_GraphFrontend.value_solver_variable list,
     private_bindings:private_binding list}
  type 'proof parsed = {proof:'proof,close:unit -> unit}
  (* Call create outside an action. It creates the genuine Value factory,
     then owns one action for the actual shared parser and publication.
     The actual Z3 entry supplies its typed proof walker. Returned proof
     syntax still requires checked inference on every use.
     No Value is reified, cast to a graph node or accepted as a proof. *)
  val create : SmtReplayInvocationWork.portfolio ->
    {options:SmtLib_GraphFrontend.value_options,
     metadata:SmtLib_GraphDeclarationMetadata.metadata,
     description:{solver:string,version:string,
       policy:SmtLib_GraphFrontend.lexical_policy,reserved_names:string list},
     requested_version:string,tokens:unit -> string} ->
    (SmtLib_GraphValueTranslation.session -> 'proof parsed) -> 'proof packet
  val contents : 'proof packet -> 'proof contents
  (* SOME is the exact ordered syntax vector interpreted from emitted
     Mapping assertions in this packet context. NONE preserves old
     metadata. This is DATA, never proof or Source. *)
  val assertions : 'proof packet -> SmtLib_GraphParserValue.value list option
  (* Outside an action. The Scope receipt of an actual retained typed
     Bind, obtained from its Value origin. *)
  val binding_scope_with_policy : SmtReplayInvocationWork.portfolio ->
    SmtReplayOwnedScopeReceipt.receipt ->
    SmtLib_GraphFrontend.value_scoped_session ->
    SmtReplayOwnedScopeReceipt.receipt
  type binding_frame
  (* Outside an action. Mints the private root receipt and the binding's
     frame receipt, and records the binding's geometry. *)
  val prepare_root_binding_frame_with_policy :
    SmtReplayInvocationWork.portfolio -> 'proof packet ->
    SmtLib_GraphFrontend.value_scoped_session -> binding_frame
  val binding_frame_data : binding_frame ->
    {context:SmtLib_GraphParserValue.context,
     graph:SmtReplayGraph.graph,root:SmtReplayGraph.scope,
     scope:SmtReplayGraph.scope,
     parent:SmtReplayOwnedScopeReceipt.receipt,
     frame:SmtReplayOwnedScopeReceipt.receipt,
     variables:SmtLib_GraphParserValue.value list,
     descriptors:(string * string * Type.hol_type) list,binders:bool}
  (* Idempotent, outside an action too. Closes parser-owned scopes only. *)
  val close : 'proof packet -> unit
end
