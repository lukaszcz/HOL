(* Copyright (c) 2026 The HOL4 contributors. *)
structure SmtLib_GraphBackendSelection :> SmtLib_GraphBackendSelection =
struct
  structure Q = SmtLib_GraphQueryAnalysis
  structure Features = SmtLib_GraphQueryFeatures
  type carrier = Q.carrier
  type selection =
    {goal:carrier,assumptions:carrier list,
     sets:carrier list,bags:carrier list,raw_numbers:carrier list,
     finite_sets:carrier list,finite_bags:carrier list,
     sequence_emission:bool,set_backend:SmtLib.outbound_set_backend,
     bag_backend:SmtLib.outbound_bag_backend,
     target:{solver:string,version:string option} option}
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphBackendSelection"
  fun compare_key ((ls,ln),(rs,rn)) =
    case Int.compare (ls,rs) of
      EQUAL => Int.compare (ln,rn) | result => result
  fun compare_memo ((lt,lc,lk),(rt,rc,rk)) =
    case String.compare (lt,rt) of
      EQUAL => (case List.collate (List.collate compare_key) (lc,rc) of
          EQUAL => compare_key (lk,rk) | result => result)
    | result => result

  fun with_finite_trace (context:Q.outbound_context) report
      {operations,target,emit_sequences} action =
    let
      val operations : carrier SmtLib.outbound_term_translation_operations =
        operations
      val sequence_emission = emit_sequences andalso
        #eligible (Features.sequence_eligibility context)
      val {sets,bags,raw_numbers,shadow_same} =
        (#collection_terms context) ()
      val analysis = #analysis context
      val set_analysis = #set_analysis analysis
      val bag_analysis = #bag_analysis analysis
      val cache = ref (Redblackmap.mkDict compare_memo)
      fun memoize tag contexts current compute =
        let
          val identity = (tag,List.map (List.map (#key context)) contexts,
            (#key context) current)
        in case Redblackmap.peek (!cache,identity) of
            SOME result => result
          | NONE =>
              let val _ = (#step context) () val result = compute ()
                  val _ = cache := Redblackmap.insert (!cache,identity,result)
              in result end
        end
      fun view current = case (#view context) current of
          Q.VariableView _ => SmtLib.BackendVariable
        | Q.ConstantView _ => SmtLib.BackendConstant
        | Q.ApplicationView pair => SmtLib.BackendApplication pair
        | Q.AbstractionView pair => SmtLib.BackendAbstraction pair
      val policy = SmtLib.outbound_backend_selection_with_finite_trace
        {view=view,type_of= #type_of context,
         strip_comb= #strip_comb context,same= #same context,
         shadow_same=shadow_same,free_variables= #free_variables context,
         same_const= #same_const operations,
         is_empty_set= #is_empty_set operations,
         is_univ_set= #is_univ_set operations,
         is_empty_bag= #is_empty_bag operations,
         is_parsed_bag_literal= #is_parsed_bag_literal operations,
         set_element_type= #set_element_type operations,
         bag_element_type= #bag_element_type operations,memoize=memoize}
        report
      val goal = (#assumptions context,#goal context)
      val {set_backend,bag_backend} = (#select policy) target
        {goal=goal,sets=sets,bags=bags,
         computed_set=not (null (#computed_applications set_analysis)),
         computed_bag=not (null (#computed_applications bag_analysis)),
         bound_set=fn () => #bound_application set_analysis,
         bound_bag=fn () => #bound_application bag_analysis,
         mixed_set=fn () => #mixed_argument set_analysis,
         mixed_bag=fn () => #mixed_argument bag_analysis}
      val finite_sets = (#finite_sets policy) (#assumptions context)
      val finite_bags = (#finite_bags policy) (#assumptions context)
      val selection : selection =
        {goal= #goal context,assumptions= #assumptions context,
       sets=sets,bags=bags,raw_numbers=raw_numbers,
       finite_sets=finite_sets,finite_bags=finite_bags,
       sequence_emission=sequence_emission,
       set_backend=set_backend,bag_backend=bag_backend,target=target}
      fun hypothesis operands current = case operands [current] of
          [operand] => SOME operand
        | _ => NONE
    in action
        {selection=selection,
         finite_set_term=(#finite_set_term policy) finite_sets,
         finite_bag_term=(#finite_bag_term policy) finite_bags,
         finite_set_hypothesis=hypothesis (#finite_sets policy),
         finite_bag_hypothesis=hypothesis (#finite_bags policy)}
    end

  fun select_with_finite_trace context report options =
    with_finite_trace context report options (fn {selection,...} => selection)

  fun select context options =
    select_with_finite_trace context (fn _ => ()) options

  fun with_context (selection:selection) =
    SmtLib.outbound_with_backend_context
      {sequence_emission= #sequence_emission selection,
       set_backend= #set_backend selection,bag_backend= #bag_backend selection,
       has_set_terms=not (null (#sets selection)),
       has_bag_terms=not (null (#bags selection))}

  structure W = SmtReplayInvocationWork
  structure GP = SmtLib_GraphPreprocess
  datatype transport = Transport of
    {original:GP.graph_query,seeds:Q.marker_seeds,sequence_emission:bool,
     set_backend:SmtLib.outbound_set_backend,
     bag_backend:SmtLib.outbound_bag_backend,
     target:{solver:string,version:string option} option}

  fun capture_transport work original (context:Q.outbound_context)
      (selection:selection) =
    ((let
      val markers = (#collection_terms context) ()
      fun scoped current = case (#graph_node context) current of
          SOME result => result
        | NONE => raise ERR "capture_transport"
            "original collection marker is an outbound recipe"
      val seeds : Q.marker_seeds =
        {sets=List.map scoped (#sets markers),
         bags=List.map scoped (#bags markers),
         raw_numbers=List.map scoped (#raw_numbers markers)}
    in Transport {original=original,seeds=seeds,
      sequence_emission= #sequence_emission selection,
      set_backend= #set_backend selection,bag_backend= #bag_backend selection,
      target= #target selection}
    end) handle primary => (W.close work;raise primary))

  fun target_for_transport (Transport {target,...}) = target

  fun with_original_context_with_policy work
      (Transport {original,seeds,sequence_emission,target,...})
      open_opaque action =
    SmtLib_GraphTranslation.with_outbound_seeded_query_analysis_with_policy
      work original open_opaque seeds (fn context => action
        {context=context,sequence_emission=sequence_emission,
         target=target})
    handle primary => (W.close work;raise primary)

  fun with_transported_context_with_policy work
      (Transport {seeds,sequence_emission,set_backend,bag_backend,...})
      query open_opaque action =
    SmtLib_GraphTranslation.with_outbound_seeded_query_analysis_with_policy
      work query open_opaque seeds (fn context =>
        let val {sets,bags,...} = (#collection_terms context) ()
        in SmtLib.outbound_with_backend_context
          {sequence_emission=sequence_emission,set_backend=set_backend,
           bag_backend=bag_backend,has_set_terms=not (null sets),
           has_bag_terms=not (null bags)}
          (fn installed => action (context,installed)) end)
    handle primary => (W.close work;raise primary)
end
