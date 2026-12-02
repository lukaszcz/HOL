(* Structural decline BEFORE one-attempt Carrier/Beta preparation. *)
structure SmtLib_TraversalRootRecognition :>
    SmtLib_TraversalRootRecognition =
struct
  structure G = SmtReplayGraph
  structure S = SmtReplaySource
  structure W = SmtReplayInvocationWork
  structure F = SmtReplayFocusAdmission
  val _ = SmtReplayFocusAdmission.describe_for
  (* Qualified loader hints retain functions, never invoke providers. *)
  val _ = SmtReplayGraph.closure_child_node
  val _ = SmtReplaySource.owning_scope
  val _ = SmtReplayInvocationWork.spend
  val ERR = Feedback.mk_HOL_ERR "SmtLib_TraversalRootRecognition"
  datatype carrier = NumForall | NumExists | BagForall | BagExists
  type request =
    {graph : G.graph,scope : G.scope,sources : S.sources,
     work : W.portfolio,focus : G.closure_child}
  type admitted_request =
    {graph : G.graph,scope : G.scope,sources : S.sources,
     work : W.portfolio,admission : F.focus}
  datatype probe = Probe of
    {node : G.node,carrier : carrier option,beta : bool}

  (* Only fixed public constructors; never destruct an input Term. *)
  val all_id = #Name (Term.dest_thy_constid boolSyntax.universal)
  val exists_id = #Name (Term.dest_thy_constid boolSyntax.existential)
  val num_id = #Tyop (Type.dest_thy_typeid numSyntax.num)
  val fun_id = #Tyop
    (Type.dest_thy_typeid (Term.type_of boolSyntax.negation))

  (* Actual KernelSig compares text then epoch. Precharge BOTH name texts
     before comparison, against the SAME remaining invocation allowance.
     This is a Source primitive envelope, not a machine/allocator proof. *)
  fun same_id work (a,b) =
    let
      val _ = W.spend work 1
      val na = KernelSig.name_of_id a
      val nb = KernelSig.name_of_id b
      fun bytes {Thy,Name} =
        IntInf.fromInt (String.size Thy) + IntInf.fromInt (String.size Name)
      val amount = 1 + bytes na + bytes nb
      val limit = IntInf.fromInt (W.work_limit work)
      val _ = if amount <= limit then () else
        raise ERR "same_id" "original comparison allowance exhausted"
      val _ = W.spend work (IntInf.toInt amount)
    in KernelSig.id_compare (a,b) = EQUAL end

  fun inspect_internal admission
      ({graph,scope,sources,work,focus} : request) =
    let
      val limits = W.semantic_limits work
      val original = G.closure_child_node graph scope focus
      val source_limit = case admission of NONE => #input_limit limits
        | SOME held => #source_limit (F.describe_for
            {graph = graph,scope = scope,sources = sources,work = work} held)
      fun spend amount = W.spend work amount
      fun view child =
        let val _ = spend 1
            val n = G.closure_child_node graph scope child
        in (n,G.view graph n) end
      fun missing () = raise ERR "inspect"
        "applicable opaque binder requires genuine recorded discovery"
      fun applicable_input () =
        List.app (fn metric =>
          (spend 1;
           case G.unfolded_nodes graph metric source_limit original of
               SOME count => if count <= source_limit then () else
                 raise ERR "inspect" "applicable root exceeds original cap"
             | NONE => raise ERR "inspect"
                 "applicable root lacks complete recorded input metrics"))
          [G.RawNodes,G.BinderInclusiveNodes]
      fun number ty =
        (spend 1;
         if Type.is_vartype ty then false else
         let val {Tyop,Args,...} = Type.dest_thy_typeid ty
         in same_id work (Tyop,num_id) andalso null Args end)
      fun carrier_type ty =
        if number ty then SOME true else
        (spend 1;
         if Type.is_vartype ty then NONE else
         let val {Tyop,Args,...} = Type.dest_thy_typeid ty
         in if same_id work (Tyop,fun_id) then
              (case Args of [_,range] =>
                 if number range then SOME false else NONE
               | _ => raise ERR "inspect" "malformed function type metadata")
            else NONE
         end)
      (* The cached predicate function domain decides eligibility before
         opening a body or applying an operation's semantic input cap. *)
      fun predicate_domain predicate =
        let val (node,_) = view predicate
            val ty = G.type_of graph node
            val _ = spend 1
            val _ = if Type.is_vartype ty then
              raise ERR "inspect" "quantifier predicate lacks function type"
              else ()
            val {Tyop,Args,...} = Type.dest_thy_typeid ty
        in if same_id work (Tyop,fun_id) then
             (case Args of [domain,_] => domain
              | _ => raise ERR "inspect" "malformed predicate function type")
           else raise ERR "inspect" "quantifier predicate is not a function"
        end
      (* Bound both complete compared types and name bytes under the SAME
         existing template/Work envelope before Type.compare. This is
         nominal source-event admission, not private/machine cost closure. *)
      fun equal_domain left right =
        let val remaining = ref (#template_limit limits)
            val future = ref (0 : IntInf.int)
            fun add amount = future := !future + IntInf.fromInt amount
            fun quote pending =
              (spend 1;case pending of [] => () | spine::more =>
                (spend 1;case spine of [] => quote more
                 | ty::rest =>
                   let val _ = if !remaining > 0 then
                         remaining := !remaining-1 else
                         raise ERR "inspect" "binder type portfolio exceeds cap"
                       val _ = spend 1 val _ = add 2
                   in if Type.is_vartype ty then
                        let val name = Type.dest_vartype ty
                            val _ = add (String.size name)
                            val _ = spend 1
                        in quote (rest::more) end
                      else let val {Tyop,Args,...} = Type.dest_thy_typeid ty
                               val {Thy,Name} = KernelSig.name_of_id Tyop
                               val _ = add (String.size Thy + String.size Name)
                               val _ = spend 2
                           in quote (Args::rest::more) end end))
            val _ = quote [[left,right]]
            val _ = if !future <= IntInf.fromInt (W.work_limit work) then
                spend (IntInf.toInt (!future)) else
              raise ERR "inspect" "binder type comparison exceeds Work"
        in Type.compare (left,right) = EQUAL end
      fun quantify universal predicate =
        let val domain = predicate_domain predicate
        in case carrier_type domain of NONE => NONE
          | SOME natural =>
            (case #2 (view predicate) of
               G.OpaqueRetained => missing ()
             | G.AdmittedBinder _ =>
                 let val _ = applicable_input ()
                     val closure = G.closure_child_binder graph scope predicate
                     val data = G.binder_closure_data graph scope closure
                     val ty = G.type_of graph (#binder data)
                     val _ = if equal_domain ty domain then () else
                       raise ERR "inspect" "binder differs from cached domain"
                 in SOME (if natural then
                      (if universal then NumForall else NumExists)
                    else (if universal then BagForall else BagExists)) end
             | _ => NONE)
        end
      fun attempt () =
        let
          val result = case #2 (view focus) of
              G.Application _ =>
                let val (rator,rand) =
                      G.closure_application_children graph scope focus
                    val (_,operator) = view rator
                    val carrier = case operator of
                        G.Constant id =>
                          if same_id work (id,all_id) then quantify true rand
                          else if same_id work (id,exists_id) then
                            quantify false rand else NONE
                      | _ => NONE
                    val beta = case operator of
                        G.OpaqueRetained => missing ()
                      | G.AdmittedBinder _ =>
                          let val _ = applicable_input ()
                              val c = G.closure_child_binder graph scope rator
                              val d = G.binder_closure_data graph scope c
                              val argument = #1 (view rand)
                              val _ = spend 1
                          in if G.type_id graph argument =
                                G.type_id graph (#binder d) then true else
                               raise ERR "inspect" "invalid beta argument type"
                          end
                      | _ => false
                in (carrier,beta) end
            | _ => (NONE,false)
        in Probe {node=original,carrier= #1 result,beta= #2 result} end
    in W.with_step work attempt end
    handle primary => (W.close work;raise primary)

  fun inspect request = inspect_internal NONE request
  fun inspect_admitted
      ({graph,scope,sources,work,admission} : admitted_request) =
    let val d = F.describe_for
          {graph = graph,scope = scope,sources = sources,work = work} admission
    in inspect_internal (SOME admission)
      {graph = graph,scope = scope,sources = sources,work = work,
       focus = #child d} end
    handle primary => (W.close work;raise primary)

  fun carrier (Probe {carrier,...}) = carrier
  fun beta (Probe {beta,...}) = beta
  fun node (Probe {node,...}) = node
end
