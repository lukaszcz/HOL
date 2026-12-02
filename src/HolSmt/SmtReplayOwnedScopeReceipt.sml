structure SmtReplayOwnedScopeReceipt :> SmtReplayOwnedScopeReceipt =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure B = SmtLib_GraphBackend
  datatype receipt = Receipt of
    {graph:G.graph,root:G.scope,scope:G.scope,sources:S.sources}
  fun protected work action = action ()
    handle primary => (W.close work;raise primary)

  fun description_for (Receipt data) = data
  fun description_with_policy_for work (Receipt {graph,root,scope,sources}) =
    {graph=graph,root=root,scope=scope,sources=sources,
     limits=W.semantic_policy work}

  (* Each creation debits the SAME Work through its route's spend. *)
  fun new_root pay work = protected work (fn () => W.with_step work (fn () =>
    let val sources = W.original_sources work
        val graph = S.owning_graph sources val scope = S.owning_scope sources
        val _ = pay work
    in Receipt {graph=graph,root=scope,scope=scope,sources=sources} end))
  fun new_body pay work (Receipt parent) child =
    protected work (fn () => W.with_step work (fn () =>
      let val graph = #graph parent val caller = #scope parent
          val _ = pay work
          val closure = G.closure_child_binder graph caller child
          val frame = #body_frame (G.binder_closure_data graph caller closure)
      in Receipt {graph=graph,root= #root parent,scope=frame,
        sources= #sources parent} end))
  fun new_binding pay work (Receipt parent) origin =
    protected work (fn () => W.with_step work (fn () =>
      (pay work;
       Receipt {graph= #graph parent,root= #root parent,
         scope= #scope (B.binding_origin_data origin),
         sources= #sources parent})))

  fun pay work = W.spend work 1
  fun pay_policy work = W.spend_policy work 1
  fun root work = new_root pay work
  fun body work parent child = new_body pay work parent child
  fun binding work parent origin = new_binding pay work parent origin
  fun root_with_policy work = new_root pay_policy work
  fun body_with_policy work parent child =
    new_body pay_policy work parent child
  fun binding_with_policy work parent origin =
    new_binding pay_policy work parent origin
end
