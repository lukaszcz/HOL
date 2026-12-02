(* Structural compatibility is DATA; only the existing executor proves it. *)
structure SmtLib_GraphScopedCongruence :> SmtLib_GraphScopedCongruence =
struct
  structure G = SmtReplayGraph
  structure W = SmtReplayInvocationWork
  structure Scope = SmtReplayOwnedScopeReceipt
  structure NC = SmtReplayNativeContract
  structure P = SmtReplayProof
  structure C = SmtReplayCanonGraph
  structure Core = SmtReplayOwnedLargeProofCore
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphScopedCongruence"
  type pair = G.node * G.node
  datatype row = Identity | Application of pair * pair
  type item = {pair:pair,row:row}
  datatype plan = Plan of
    {work:W.portfolio,frame:Scope.receipt,native_contract:NC.contract,
     profiles:G.policy_opaque_profile list,ordinal:int,
     check_type:Type.hol_type -> unit,source:G.node,target:G.node,
     items:item list}
  datatype preparation = DifferentShape | Prepared of plan
  datatype task = Visit of pair | Join of item
  fun compare_pair pay ((a,b),(c,d)) =
    (pay ();case Int.compare (a,c) of
       EQUAL => (pay ();Int.compare (b,d)) | order => order)
  fun pair_key (left,right) = (G.node_id left,G.node_id right)

  fun prepare_with_policy work
      {frame,source,target,native_contract,profiles,ordinal,check_type} =
    ((let
      val owner = Scope.description_with_policy_for work frame
      val graph = #graph owner val scope = #scope owner
      val result = W.with_step work (fn () =>
        let
          fun tick () = W.spend_policy work 1
          val seen = ref (Redblackset.empty (compare_pair tick))
          val ordered = ref ([]:item list)
          fun add (item:item) =
            (tick ();seen := Redblackset.add (!seen,pair_key (#pair item));
             tick ();
             ordered := item:: !ordered)
          fun scan [] = (tick ();true)
            | scan (Join item::rest) = (add item;scan rest)
            | scan (Visit (pair as (left,right))::rest) =
              let
                val _ = tick ()
              in if Redblackset.member (!seen,pair_key pair) then scan rest
                else if left=right then
                  (add {pair=pair,row=Identity};scan rest)
                else if G.type_id graph left<>G.type_id graph right then false
                else case (G.view graph left,G.view graph right) of
                    (G.Application (f,x),G.Application (g,y)) =>
                      if G.node_scope graph right<>scope then false else
                      (tick ();tick ();tick ();
                       scan (Visit (f,g)::Visit (x,y)::
                        Join {pair=pair,
                          row=Application ((f,g),(x,y))}::rest))
                  | _ => false
              end
          val _ = tick ()
          val compatible = scan [Visit (source,target)]
          fun reverse [] result = (tick ();result)
            | reverse (item::rest) result =
                (tick ();tick ();reverse rest (item::result))
        in if compatible then SOME (reverse (!ordered) []) else NONE end)
    in case result of NONE => DifferentShape
      | SOME items => Prepared (Plan
          {work=work,frame=frame,native_contract=native_contract,
           profiles=profiles,ordinal=ordinal,check_type=check_type,
           source=source,target=target,items=items})
    end) handle primary => (W.close work;raise primary))

  fun execute_with_policy expected
      (Plan {work,frame,native_contract,profiles,ordinal,check_type,
             source,target,items}) =
    ((let
      val owner = Scope.description_with_policy_for work frame
      val graph = #graph owner val scope = #scope owner
      fun action compute = W.with_step work (fn () =>
        compute (fn () => W.spend_policy work 1))
      fun close recipe =
        let
          val actual = action (fn observe =>
            (observe ();
             W.unused_policy_ordinal work
               {role=W.FinalFreeze,minimum=ordinal}))
          val result = Core.execute_with_policy work
            (Core.prepare_in_scope_with_policy work
              {frame=frame,conversion=recipe,ordinal=actual,
               native_contract=native_contract,profiles=profiles,
               check_type=check_type})
        in P.completed_policy_source_realization_closed_fact_for work
          (Core.realization_with_policy_for result) end
      fun cut fact =
        let val saved = P.closed_fact_cut_with_policy_for work
              {frame=frame,fact=fact}
        in action (fn observe =>
          C.graph_closed_fact_cut_with_policy work
            {cut=saved,observe=observe}) end
      val memo = ref (Redblackmap.mkDict
        (compare_pair (fn () => W.spend_policy work 1)) :
        (int * int,C.graph_conversion * P.closed_fact option) Redblackmap.dict)
      fun saved pair = action (fn observe =>
        (observe ();
         case Redblackmap.peek (!memo,pair_key pair) of
           NONE => raise ERR "execute" "missing completed child proof"
         | SOME result => result))
      fun build ({pair=(left,right),row}:item) =
        let
          val (recipe,fact) = case row of Identity =>
              (action (fn observe => C.graph_identity graph scope
                {observe=observe} left),NONE)
            | Application (operator,operand) =>
                let val (a,_) = saved operator val (b,_) = saved operand
                    val fact = close (action (fn observe =>
                      C.graph_application graph scope
                        {source=left,left=a,right=b,observe=observe}))
                in (cut fact,SOME fact) end
        in action (fn observe =>
            (observe ();
             memo := Redblackmap.insert (!memo,pair_key (left,right),
               (recipe,fact))))
        end
      val _ = List.app build items
      val (recipe,finished) = saved (source,target)
    in case finished of SOME result => result | NONE => close recipe end)
    handle primary => (W.close expected;raise primary))
end
