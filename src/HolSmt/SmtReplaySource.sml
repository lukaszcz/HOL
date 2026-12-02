(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtReplaySource :> SmtReplaySource =
struct
  open SmtReplayGraph
  structure G = SmtReplayGraph
  structure A = SmtReplayOriginalAcquisition
  val ERR = Feedback.mk_HOL_ERR "SmtReplaySource"

  datatype sources = Sources of
    {graph : G.graph, scope : G.scope,
     goal : G.source, assumptions : G.source list,
     assumption_nodes : G.node list Portable.HOLSusp.susp,
     assumption_index : G.node vector Portable.HOLSusp.susp,
     denied : G.source, denied_representative : Term.term,
     ordinary : Term.term list Array.array}
    | OriginalSources of A.source_binding


  fun hint table term =
    SmtReplayImport.pointer_bucket 4 (Array.length table) term

  fun member table term =
    List.exists (fn saved => Portable.pointer_eq (term, saved))
      (Array.sub (table, hint table term))

  fun clean theorem =
    let val (oracles, _) = Tag.dest_tag (Thm.tag theorem) in
      List.all (fn oracle => oracle = "DISK_THM") oracles andalso
      List.null (Tag.axioms_of (Thm.tag theorem))
    end

  fun assumption_views (sources : G.source list) =
    let
      val nodes = Portable.HOLSusp.delay (fn () => List.map #node sources)
      val index = Portable.HOLSusp.delay (fn () =>
        Vector.fromList (Portable.HOLSusp.force nodes))
    in (nodes,index) end

  fun retain_sources graph scope count (imported : G.source list) =
    let
      val goal = List.hd imported
      val assumptions = List.take (List.tl imported,count)
      val denied = List.last imported
      (* An odd bucket count avoids collisions from the common low bits
         of variable routing hints. *)
      val ordinary = Array.array (2 * Int.min (count,2046) + 1, [])
      val _ = List.app (fn source =>
        let
          val term = G.representative graph (#node source)
          val index = hint ordinary term
        in
          Array.update (ordinary,index,term :: Array.sub (ordinary,index))
        end)
        assumptions
      val denied_representative = G.representative graph (#node denied)
      val _ = List.app (fn source =>
        if clean (#bridge source) then () else
          raise ERR "new" "unexpected source bridge tags")
        (goal :: denied :: assumptions)
      val (nodes,index) = assumption_views assumptions
    in Sources {graph = graph, scope = scope, goal = goal,
      assumptions = assumptions, denied = denied,
      assumption_nodes = nodes, assumption_index = index,
      denied_representative = denied_representative, ordinary = ordinary}
  end

  fun new graph scope maximum {goal, assumptions} =
    let
      fun boolean term =
        if Type.compare (Term.type_of term, Type.bool) = EQUAL then ()
        else raise ERR "new" "non-Boolean source goal or assumption"
      val _ = List.app boolean (goal :: assumptions)
      val denied_term = boolSyntax.mk_neg goal
      val plans = G.plan_imports graph scope maximum
        (goal :: assumptions @ [denied_term])
      (* Per-source miss counts share one prospective memo, preserving
         the original sequential import's cross-source sharing credit. *)
      val imported = List.map G.execute_import plans
    in retain_sources graph scope (length assumptions) imported end

  fun owning_graph (Sources {graph,...}) = graph
    | owning_graph (OriginalSources binding) =
        #graph (A.source_binding_header binding)

  fun owning_scope (Sources {scope,...}) = scope
    | owning_scope (OriginalSources binding) =
        #root (A.source_binding_header binding)


  fun claim_invocation_work (Sources _) = ()
    | claim_invocation_work (OriginalSources binding) =
        A.source_binding_refuse_legacy binding

  (* Pure immutable ownership DATA. No view/proof/lifetime grant. *)
  fun owner_for_scope_guard (Sources {graph,scope,...}) =
    {graph=graph,scope=scope}
    | owner_for_scope_guard (OriginalSources binding) =
        let val {graph,root}=A.source_binding_header binding
        in {graph=graph,scope=root} end


  fun original_goal (Sources {goal,assumptions,...}) =
    (List.map #original assumptions,#original goal)
    | original_goal (OriginalSources binding) =
        A.source_binding_original binding


  fun reconciliation_sources (Sources {denied,assumptions,...}) =
    denied :: assumptions
    | reconciliation_sources (OriginalSources binding) =
        A.source_binding_reconciliation binding


  fun goal_source (Sources {goal,...}) = goal
    | goal_source (OriginalSources binding) =
        #goal (A.source_binding_sources binding)


  fun canonical_goal (Sources {graph, goal, ...}) =
    G.representative graph (#node goal)
    | canonical_goal (OriginalSources binding) =
        A.source_binding_canonical_goal binding

  fun assumption_nodes (Sources {assumption_nodes, ...}) =
    Portable.HOLSusp.force assumption_nodes
    | assumption_nodes (OriginalSources binding) =
        A.source_binding_assumption_nodes binding

  fun denied_goal_node (Sources {denied, ...}) = #node denied
    | denied_goal_node (OriginalSources binding) =
        #node (#denied (A.source_binding_sources binding))

  fun original_node (Sources {assumption_index,denied,...}) index =
    let val indexed = Portable.HOLSusp.force assumption_index
        val count = Vector.length indexed
    in
      if index < 0 orelse index > count then NONE
      else if index = count then SOME (#node denied)
      else SOME (Vector.sub (indexed,index))
    end
    | original_node (sources as OriginalSources _) index =
        let
          (* Keep both paid Ready projections even for an out-of-range index. *)
          val assumptions = assumption_nodes sources
          val denied = denied_goal_node sources
          val count = List.length assumptions
        in
          if index < 0 orelse index > count then NONE
          else if index = count then SOME denied
          else SOME (List.nth (assumptions,index))
        end

  fun goal_bridge (Sources {goal, ...}) = #bridge goal
    | goal_bridge (OriginalSources binding) =
        #bridge (#goal (A.source_binding_sources binding))


  fun check_hypotheses operation permitted theorem =
    if List.all permitted (Thm.hyp theorem) then () else
      raise ERR operation "hypothesis is not a retained permitted source"

  fun check_contradiction
      (Sources {denied_representative,ordinary,...}) theorem =
    (if Portable.pointer_eq (Thm.concl theorem, boolSyntax.F) orelse
        (Term.is_const (Thm.concl theorem) andalso
         Term.same_const (Thm.concl theorem) boolSyntax.F) then ()
     else raise ERR "check_contradiction" "replay did not prove F";
     check_hypotheses "check_contradiction"
       (fn term => Portable.pointer_eq (term,denied_representative) orelse
          member ordinary term) theorem;
     if clean theorem then () else
       raise ERR "check_contradiction" "unexpected replay tags")
    | check_contradiction (OriginalSources binding) theorem =
        A.source_binding_check_contradiction binding theorem


  fun check_goal (Sources {goal, ordinary, ...}) theorem =
    (if Portable.pointer_eq (Thm.concl theorem, #original goal) then () else
       raise ERR "check_goal" "source conclusion was not retained exactly";
     check_hypotheses "check_goal" (member ordinary) theorem;
     if clean theorem then () else
       raise ERR "check_goal" "unexpected replay tags")
    | check_goal (OriginalSources binding) theorem =
        A.source_binding_check_goal binding theorem


  fun close_contradiction (sources as Sources _) theorem =
    let
      val _ = check_contradiction sources theorem
      (* Delete the canonical denied goal from its canonical hypothesis set.
         Only then transport the conclusion to the exact original object. *)
      val canonical = Thm.CCONTR (canonical_goal sources) theorem
      val result = Thm.EQ_MP (Thm.SYM (goal_bridge sources)) canonical
      val _ = check_goal sources result
    in result end
    | close_contradiction (OriginalSources binding) theorem =
        A.source_binding_close_contradiction binding theorem
  fun new_with_policy graph scope maximum {goal, assumptions} =
    let
      fun boolean term =
        if Type.compare (Term.type_of term, Type.bool) = EQUAL then ()
        else raise ERR "new" "non-Boolean source goal or assumption"
      val _ = List.app boolean (goal :: assumptions)
      val denied_term = boolSyntax.mk_neg goal
      val plans = G.plan_imports_with_policy graph scope maximum
        (goal :: assumptions @ [denied_term])
      (* Per-source miss counts share one prospective memo, preserving
         the original sequential import's cross-source sharing credit. *)
      val imported = List.map G.execute_import_with_policy plans
    in retain_sources graph scope (length assumptions) imported end


  (* This Source object exists before acquisition and remains the SAME
     object after the private A publication. No Ready wrapper is adopted. *)
  fun new_pending seed =
    let val work = A.claim_work seed
    in
      (A.with_action work
        (fn () => OriginalSources (A.bind_pending_sources work)))
      handle primary => (A.retire_work work;raise primary)
    end
  fun claim_original_work (OriginalSources binding) =
        A.source_binding_claim_work binding
    | claim_original_work (Sources _) =
        raise ERR "claim_original_work" "not an original acquisition Source"
end
