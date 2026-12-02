structure SmtReplayOwnedZ3GroundDefinition :>
    SmtReplayOwnedZ3GroundDefinition =
struct
  structure G = SmtReplayGraph
  structure W = SmtReplayInvocationWork
  structure Q = SmtLib_GraphProof
  structure Z = Z3_GraphProofParser
  structure Scope = SmtReplayOwnedScopeReceipt
  structure P = SmtReplayProof
  structure R = SmtReplayRules
  val _ = Z3_GraphProofParser.create_packet
  val _ = SmtReplayRules.equality
  val _ = SmtReplayOwnedScopeReceipt.description_for
  val _ = SmtLib_GraphProof.proof
  val _ = SmtReplayProof.record_closed
  val ERR = Feedback.mk_HOL_ERR "SmtReplayOwnedZ3GroundDefinition"
  datatype owner = Owner of
    {packet : Z.proof Q.packet,frame : Scope.receipt,
     graph : G.graph,scope : G.scope,limits : W.limits,
     check_type : Type.hol_type -> unit}
  datatype plan = Plan of
    {id : Z.proof_id,
     definition : G.node,name : G.node,residue : G.node,
     target : G.node,law : G.node,reverse : bool,
     definition_term : Term.term,law_term : Term.term,
     private_dependencies : G.node list}
  datatype receipt = Receipt of
    {id : Z.proof_id,
     definition : G.node,name : G.node,residue : G.node,target : G.node,
     law : P.closed_fact,private_dependencies : G.node list}
  fun protected expected action = action ()
    handle error => (W.close expected;raise error)
  fun begin work {packet,frame,check_type} =
    let val data = Scope.description_for frame
    in Owner {packet = packet,frame = frame,graph = #graph data,
      scope = #scope data,limits = W.semantic_limits work,
      check_type = check_type} end
  fun equality graph scope (left,right) =
    let
      val marker = Term.genvar (G.type_of graph left)
      val head = Term.rator (Term.rator (boolSyntax.mk_eq (marker,marker)))
    in G.application graph scope
      (G.application graph scope (G.constant graph scope head,left),right) end
  fun implication graph scope left right = G.application graph scope
    (G.application graph scope
      (G.constant graph scope boolSyntax.implication,left),right)
  fun prepare_equation allow_dependencies expected owner id =
    protected expected (fn () =>
    let
      val Owner {graph,scope,packet,limits,check_type,...} = owner
      val proof = Q.proof packet
      val selected = Redblackmap.peek (#steps proof,id)
      fun applicable (Z.Rule {rule,premises,conclusion,arguments,
              metadata,accepts_bind}) =
            #replay_handler rule = "intro_def" andalso
            null premises andalso null arguments andalso
            not (Option.isSome metadata) andalso not accepts_bind andalso
            #scope conclusion = scope andalso
            (case Z3_Proof.lookup_rule (#z3_version proof) (#name rule) of
               SOME actual => actual = rule | NONE => false)
        | applicable _ = false
      fun ready target = W.with_step expected (fn () =>
        let
          fun pay () = W.spend expected 1
          val _ = pay ()
          val pair = R.equality graph target
          fun allocated node =
            (pay ();
             List.exists (fn current => (pay ();current = node)) (#vars proof)
             andalso List.exists
               (fn value : SmtLib_GraphFrontend.solver_variable =>
                 (pay ();#node value = node andalso
                  G.node_scope graph node = #scope value))
               (Q.variables packet) andalso
             (case G.view graph node of
                G.Variable (G.SolverFlexible,_) => true | _ => false))
          val private_dependencies = ref ([] : G.node list)
          fun public_residue node =
            let
              val seen = ref (Redblackset.empty Int.compare)
              fun visit node =
                let val _ = pay ()
                    val incoming = G.view graph node
                in if Redblackset.member (!seen,G.node_id node) then true
                   else
                     let val _ = seen := Redblackset.add
                           (!seen,G.node_id node)
                     in case incoming of
                         G.Variable (G.SolverFlexible,_) =>
                           if allow_dependencies andalso allocated node then
                             (private_dependencies :=
                                node :: !private_dependencies;true)
                           else false
                       | G.Variable (G.Bound,_) => false
                       | G.Variable _ => true
                       | G.Constant _ => true
                       | G.Application (operator,operand) =>
                           visit operator andalso visit operand
                       | _ => false
                     end
                end
            in visit node end
          val endpoints = case pair of NONE => NONE
            | SOME (left,right) =>
                if allocated left andalso public_residue right then
                  (* Exact Library.is_def_oriented private-variable case.
                     The stored smaller variable is the established name. *)
                  if allow_dependencies andalso allocated right andalso
                      (pay ();Term.var_compare
                        (G.representative graph right,
                         G.representative graph left) = LESS) then
                    SOME (right,left,true)
                  else SOME (left,right,false)
                else if allocated right andalso public_residue left then
                  SOME (right,left,true) else NONE
          val endpoints = if not allow_dependencies then endpoints else
            case endpoints of NONE => NONE
            | SOME (name,residue,reverse) =>
              let val _ = private_dependencies := []
                  val ready = public_residue residue
              in if ready andalso not (List.exists (fn dependency =>
                    dependency = name) (!private_dependencies)) then
                  SOME (name,residue,reverse) else NONE end
        in case endpoints of NONE => NONE
          | SOME (name,residue,reverse) =>
            let
              (* Public-ground orientation remains exact. The separate
                 private mode applies the actual legacy variable order. *)
              val definition = equality graph scope (name,residue)
              val law = implication graph scope definition target
              val alignment = equality graph scope (law,law)
              val cap = #template_limit limits
              fun bound node =
                (pay ();
                 List.app (fn metric =>
                   (pay ();
                    case G.unfolded_nodes graph metric cap node of
                      SOME count => if count <= cap then () else
                        raise ERR "prepare" "actual proof shape exceeds cap"
                    | NONE => raise ERR "prepare"
                        "actual proof shape has an unadmitted binder"))
                   [G.RawNodes,G.BinderInclusiveNodes])
              (* Actual fixed ASSUME, optional SYM, then DISCH portfolios.
                 Conclusions and surviving hypotheses stay independently
                 bounded, with repeated type traversal charged to SAME W. *)
              val portfolio = [definition,definition,definition] @
                (if reverse then [definition,target,definition] else []) @
                [definition,target,definition,law,law,alignment,law]
              val _ = List.app bound portfolio
              (* P.record_closed retains this ORIGINAL independent record
                 contract. Reproduce its exact existing type-shape gate
                 prospectively; this is not a new raw traversal quota. *)
              val closed_types = List.map (G.type_of graph)
                (G.reachable graph [law])
              val remaining = ref cap
              fun record_shapes [] = ()
                | record_shapes (ty::rest) =
                    (pay ();
                     if !remaining = 0 then raise ERR "prepare"
                       "existing closed-record type portfolio exceeds cap"
                     else remaining := !remaining-1;
                     record_shapes ((if Type.is_vartype ty then []
                       else #2 (Type.dest_type ty)) @ rest))
              val _ = record_shapes closed_types
              val definition_term = G.representative graph definition
              val law_term = G.representative graph law
              (* All terms above are fully realized binder-free operands.
                 No total annotation quota is derived from a syntax cap. *)
              val types = ref ([] : Type.hol_type list)
              fun type_shape ty =
                (pay ();
                 if Type.is_vartype ty then () else
                   List.app type_shape (#2 (Type.dest_type ty)))
              fun term_types term =
                (pay ();
                 let val ty = Term.type_of term
                     val _ = type_shape ty
                     val _ = types := ty :: !types
                 in if Term.is_comb term then
                      let val (operator,operand) = Term.dest_comb term
                      in term_types operator;term_types operand end
                    else if Term.is_abs term then
                      raise ERR "prepare" "fixed equation contains a binder"
                    else () end)
              val _ = List.app (term_types o G.representative graph) portfolio
              val _ = List.app check_type (List.rev (!types))
            in SOME (Plan {id = id,
              definition = definition,name = name,residue = residue,
              target = target,law = law,reverse = reverse,
              definition_term = definition_term,law_term = law_term,
              private_dependencies = List.rev (!private_dependencies)}) end
        end)
    in case selected of SOME (step as Z.Rule {conclusion,...}) =>
         if applicable step then ready (#node conclusion) else NONE
       | _ => NONE end)
  fun prepare expected owner id = prepare_equation false expected owner id
  fun prepare_dependent_equation expected owner id =
    prepare_equation true expected owner id
  fun execute expected (Owner {graph,scope,check_type,limits,...}) (Plan
      {id,definition,name,residue,target,law,reverse,definition_term,
       law_term,private_dependencies}) =
    protected expected (fn () => W.with_step expected (fn () =>
      let
        val _ = W.spend expected 1
        val assumed = Thm.ASSUME definition_term
        val result = if reverse then Thm.SYM assumed else assumed
        val conditional = Thm.DISCH definition_term result
        val exact = Thm.EQ_MP
          (Thm.ALPHA (Thm.concl conditional) law_term) conditional
        val closed = P.record_closed graph scope
          {node = law,theorem = exact,
           template_limit = #template_limit limits,check_type = check_type}
        (* This receipt is minted ONLY after this actual definition proof;
           spelling/packet metadata alone never promotes a Source slot. *)
      in Receipt {id = id,
        definition = definition,name = name,residue = residue,
        target = target,law = closed,
        private_dependencies = private_dependencies} end))
  fun description_for (Owner {frame,...}) (Receipt
      {id,definition,name,residue,target,law,...}) =
    {frame = frame,proof_id = id,definition = definition,name = name,
     residue = residue,target = target,law = law}
  fun private_dependencies_for (Receipt {private_dependencies,...}) =
    private_dependencies

end
