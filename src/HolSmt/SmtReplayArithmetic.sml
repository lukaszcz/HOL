(* Arithmetic remains owned by the existing checked procedures. This adapter
   changes their operands, not their mathematical fragment or solver ladder. *)
structure SmtReplayArithmetic :> SmtReplayArithmetic =
struct
  structure G = SmtReplayGraph
  structure C = SmtReplayCanonGraph
  structure P = SmtReplayProof
  val ERR = Feedback.mk_HOL_ERR "SmtReplayArithmetic"

  (* Admission is terminal through nested workers' HOL_ERR fallback ladders.
     Only the outer consumer restores the original exception. Keep the
     carrier here so each arithmetic invocation can unwrap its own callback
     without exposing that callback's payload to intermediate alternatives. *)
  exception TerminalAdmission of exn
  val admission_scopes = ThreadCell.new (fn () => 0)
  fun with_admission_errors f =
    let
      val outer = !(admission_scopes ()) = 0
      val _ = admission_scopes () := !(admission_scopes ()) + 1
      val result = Exn.capture f ()
      val _ = admission_scopes () := !(admission_scopes ()) - 1
    in case result of
        Exn.Exn (TerminalAdmission primary) =>
          if outer then raise primary else raise TerminalAdmission primary
      | _ => Exn.release result
    end

  (* A callback may reenter an admitted worker. Its failure is already
     terminal in the enclosing consumer: never add a second envelope. *)
  fun propagate_admission_error (primary as TerminalAdmission _) =
        raise primary
    | propagate_admission_error primary =
        if !(admission_scopes ()) = 0 then raise primary
        else raise TerminalAdmission primary

  (* A native owner may retry exactly the raw size refusal of its
     original input. Give it a private marker, without changing ordinary
     admission or its terminal behavior through a replay ladder. *)
  fun with_native_source_limit admit roots run retry =
    let
      exception SourceLimit of exn
      fun original_source term =
        List.exists (fn root => Portable.pointer_eq (root,term)) roots
      fun check term = admit term
        handle error as Feedback.HOL_ERR detail =>
          if Feedback.top_structure_of detail = "SmtReplayArithmetic" andalso
             Feedback.message_of detail =
               "arithmetic operator schema exceeds local admission" andalso
             original_source term then raise SourceLimit error
          else raise error
      fun resume original restore =
        case retry () handle TerminalAdmission (Feedback.HOL_ERR _) => NONE of
          SOME value => value
        | NONE => restore original
    in
      run check
      handle TerminalAdmission (SourceLimit original) =>
        resume original (fn error => raise TerminalAdmission error)
      | SourceLimit original => resume original (fn error => raise error)
    end

  fun has_numeric_operand graph {inputs,observe} =
    let
      fun compare pair = (observe ();Int.compare pair)
      val seen = ref (Redblackset.empty compare)
      fun visit node =
        (observe ();
         if Redblackset.member (!seen,G.node_id node) then false else
           (seen := Redblackset.add (!seen,G.node_id node);
            (* Canon's SMT-sort predicate deliberately excludes HOL num.
               Naming also covers natural arithmetic and numeral exponents;
               do not widen the unrelated canonicalization policy. *)
            (G.type_of graph node = numSyntax.num orelse
             SmtReplayCanon.is_arith_type (G.type_of graph node)) orelse
            (case G.view graph node of
               G.Application (f,x) => visit f orelse visit x
             | G.AdmittedBinder _ =>
                 (case G.recorded_binder_closure graph
                     (G.node_scope graph node) node of
                    SOME closure => visit (#body (G.binder_closure_data graph
                      (G.node_scope graph node) closure))
                  | NONE => true)
             (* Unknown syntax cannot certify absence of arithmetic. The
                bounded adapter checks it BEFORE opening any native body. *)
             | G.OpaqueRetained => true
             | _ => false)))
    in List.exists visit inputs end

  (* Syntax-only admission: word dimensions need not be evaluable when an
     arithmetic procedure discards that operand. Retain a bounded physical
     cache of successful checks, not a structural Type comparison. Repeated
     annotations must not repeatedly unfold the same shared Type tree. *)
  fun new_type_check observe =
    let
      val recent = ref ([] : Type.hol_type list)
      val limit = SmtResource.max_bv_replay_term_nodes
      fun hit _ [] = false
        | hit ty (saved::rest) =
            (observe ();Portable.pointer_eq (ty,saved) orelse hit ty rest)
      fun walk [] _ = ()
        | walk (ty::rest) count =
            (observe ();
             SmtResource.check_limit "word-graph-primitive-type-tree"
               limit (count+1);
             walk ((if Type.is_vartype ty then [] else
               #2 (Type.dest_type ty)) @ rest) (count+1))
    in fn ty =>
      (observe ();
       if hit ty (!recent) then () else
         (walk [ty] 0;
          recent := ty :: List.take (!recent,Int.min (15,length (!recent)))))
    end

  fun new_annotation_check unique observe check_type =
    let
      val recent = ref ([] : Term.term list)
      fun hit term [] = false
        | hit term (old::rest) =
            (observe ();Portable.pointer_eq (term,old) orelse hit term rest)
      fun annotations term =
        if unique andalso hit term (!recent) then () else
          (observe ();check_type (Term.type_of term);
           if Term.is_comb term then
             let val (f,x) = Term.dest_comb term
             in annotations f;annotations x end
           else if Term.is_abs term then
             let val (v,b) = SmtReplayImport.dest_abs_preserving_names term
             in annotations v;annotations b end else ();
           if unique then recent := term ::
             List.take (!recent,Int.min (7,length (!recent))) else ())
    in annotations end

  fun new_term_check_using unique {limit,observe} =
    let
      val check_type = new_type_check observe
      val annotations = new_annotation_check unique observe check_type
    in fn term =>
      (case SmtReplayImport.bounded_raw_size_with_type_check_observed
          {check_type=check_type,observe=observe,limit=limit} term of
         SOME _ => annotations term
       | NONE => raise ERR "prove"
           "arithmetic operator schema exceeds local admission")
    end

  val new_term_check = new_term_check_using false

  (* For a check kept over a whole replay.  Every subterm of an admitted
     term is admitted, with its own raw size, so admitted applications and
     abstractions are recorded by pointer with their sizes. Later terms
     built from recorded parts are walked only through their new nodes.
     A proven raw size refusal uses new_term_check's diagnostic directly.
     Other failures are decided by new_term_check. Each bucket holds its
     eight latest entries: equal but distinct terms share a bucket. *)
  fun new_shared_term_check limit =
    let
      val full = new_term_check {limit=limit,observe=fn () => ()}
      val check_type = new_type_check (fn () => ())
      val buckets = 16381
      val table = ref (NONE : (Term.term * int) list Array.array option)
      exception Exceeds of bool
      fun recorded term = case !table of
          NONE => NONE
        | SOME array => Option.map #2 (List.find
            (fn (old,_) => Portable.pointer_eq (old,term))
            (Array.sub (array,SmtResource.pointer_bucket buckets term)))
      fun record term size =
        let
          val array = case !table of
              SOME array => array
            | NONE =>
                let val array = Array.array (buckets,[])
                in table := SOME array;array end
          val index = SmtResource.pointer_bucket buckets term
          val bucket = Array.sub (array,index)
        in
          Array.update (array,index,
            (term,size) :: List.take (bucket,Int.min (7,length bucket)))
        end
      (* The raw size of [term] if it is at most [budget].  Under a binder
         already bounded ([bounded]), every term is within the budget. *)
      fun size bounded budget term =
        if budget < 1 then raise Exceeds (not bounded)
        else case recorded term of
          SOME n =>
            if n <= budget then n
            else raise Exceeds (not bounded andalso Term.is_comb term)
        | NONE =>
            (check_type (Term.type_of term);
             if Term.is_comb term then
               let
                 val (operator,operand) = Term.dest_comb term
                 val m = size bounded (budget - 1) operator
                 val n = 1 + m + size bounded (budget - 1 - m) operand
               in record term n;n end
             else if Term.is_abs term then
               let
                 fun open_body () =
                   let val (variable,body) =
                         SmtReplayImport.dest_abs_preserving_names term
                   in
                     check_type (Term.type_of variable);
                     1 + size true (budget - 1) body
                   end
                 (* Opening walks the whole body: bound the outermost binder
                    first, once, so nested binders aren't walked again. *)
                 val n =
                   if bounded then open_body ()
                   else case
                       SmtReplayImport.bounded_raw_size_with_type_check_observed
                         {check_type=check_type,observe=fn () => (),
                          limit=budget} term of
                     NONE => raise Exceeds true
                   | SOME _ => open_body ()
               in record term n;n end
             else 1)
    in
      fn term => ignore (size false limit term)
        (* Outside an opened binder we follow the native preorder
           and remaining raw count. An admitted application has already
           passed the binder checks for its whole tree. If its cached
           size is too large for the remaining count, the native scan
           of any prefix of it has the same size refusal. An explicit
           binder preflight returning NONE already ran that scan. *)
        handle Exceeds true => raise ERR "prove"
                 "arithmetic operator schema exceeds local admission"
             | Exceeds false => full term
             | Feedback.HOL_ERR _ => full term
    end

  fun prove_admitted_using bounded_variables graph scope
      {inputs,template_limit,observe,procedure} =
    let
      exception AdmissionCallback of exn
      fun tick () = observe 1
      (* Type annotation work has the original primitive-Type allowance and
         diagnostic, NOT the local term-template limit. Check syntax only:
         arithmetic may discard a word with a polymorphic dimension. *)
      val check_type = new_type_check tick
      val sizes = ref (Redblackmap.mkDict Int.compare)
      val opaque_nodes = ref ([] : G.node list)
      fun variable_compare (a,b) = (tick ();Term.compare (a,b))
      val operand_variables = ref (Redblackmap.mkDict Int.compare)
      val visits = ref 0
      fun admit node =
        (tick ();
         case Redblackmap.peek (!sizes,G.node_id node) of SOME size => size
         | NONE =>
             let
               (* Prospective traversal fuel, independently of the unfolded
                  schema size. Never descend an unbounded rejected spine. *)
               val _ = if !visits < template_limit then () else
                 raise ERR "prove" "arithmetic input exceeds local admission"
               val _ = visits := !visits + 1
               val size = case G.view graph node of
                   G.Application (operator,argument) =>
                     SmtResource.saturated_add 1 (SmtResource.saturated_add
                       (admit operator) (admit argument))
                 | G.AdmittedBinder _ =>
                     (opaque_nodes := node :: !opaque_nodes;1)
                 | G.OpaqueRetained =>
                     (opaque_nodes := node :: !opaque_nodes;1)
                 | G.Variable _ =>
                     (operand_variables := Redblackmap.insert
                        (!operand_variables,G.node_id node,node);1)
                 | _ => 1
               val _ = if size <= template_limit then () else
                 raise ERR "prove" "arithmetic input exceeds local admission"
               val _ = check_type (G.type_of graph node)
               val _ = sizes := Redblackmap.insert
                 (!sizes,G.node_id node,size)
             in size end)
      (* These are schema sizes, NOT replacements for original call-site
         resource metrics. Repeated roots keep their original per-input cap. *)
      val _ = List.app (fn node => (visits := 0;ignore (admit node))) inputs
      fun bounded term =
        case SmtReplayImport.bounded_raw_size_with_type_check_observed
            {check_type=check_type,observe=tick,limit=template_limit} term of
          SOME _ => () | NONE => raise ERR "prove"
            "arithmetic operator schema exceeds local admission"
      val check_obligation = new_term_check_using bounded_variables
        {limit=template_limit,observe=tick}
      fun admit_obligation term = check_obligation term
        handle primary as Feedback.HOL_ERR detail =>
          if Feedback.top_structure_of detail = "SmtReplayArithmetic" andalso
             Feedback.message_of detail =
               "arithmetic operator schema exceeds local admission" then
            raise primary
          else raise AdmissionCallback primary
        | primary => raise AdmissionCallback primary
      val annotations =
        new_annotation_check bounded_variables tick check_type
      (* This private namespace is disjoint from G.placeholder's namespace.
         checked_graph_schema reserves it before realization allocates names.
         Fixed-width IDs preserve numeric order for arithmetic elimination
         and avoid defeating the existing procedures' ordinary caches;
         no optional cache or global fresh-name dependency is introduced. *)
      fun allocate nodes = List.map (fn node =>
        (tick ();(node,Term.mk_var
          ("__smt_arith_" ^ StringCvt.padLeft #"0" 16
             (Int.fmt StringCvt.HEX (G.node_id node)),
           G.type_of graph node)))) nodes
      fun clean theorem =
        let val tag = Thm.tag theorem
        in null (Thm.hyp theorem) andalso null (Tag.axioms_of tag) andalso
          List.all (fn tag => tag = "DISK_THM") (#1 (Tag.dest_tag tag)) end
      fun finish node theorem =
        let val original = G.representative graph node
            val theorem = Thm.EQ_MP
              (Thm.ALPHA (Thm.concl theorem) original) theorem
        in {theorem = theorem,node = node} end
      (* Native binder procedures are still available, but ONLY on a fully
         bounded variable-only schema. No compound graph operand is inserted
         under a binder. The full input/Hyp/result and their Types are audited
         before FV, matching, substitution, opening or generalization. *)
      fun binder_result bindings theorem =
        let
          val _ = bounded (Thm.concl theorem)
          val _ = List.app bounded (Thm.hyp theorem)
          val _ = annotations (Thm.concl theorem)
          val _ = if clean theorem then () else raise ERR "prove"
            "arithmetic binder schema is not closed and clean"
          val holes = HOLset.addList (Term.empty_tmset,List.map #2 bindings)
          val _ = if HOLset.isSubset
              (Term.FVL [Thm.concl theorem] Term.empty_tmset,holes) then ()
            else raise ERR "prove" "unowned arithmetic binder schema variable"
          val operands = List.foldl (fn ((node,hole),table) =>
            Redblackmap.insert (table,hole,node))
            (Redblackmap.mkDict variable_compare) bindings
          (* The bag-only finite schema path retains a tiny physical syntax
             memo. This is construction reuse, never semantic equality; frame
             identity keeps lexical variables separate. Misses use the same
             complete discovery. Do not change ordinary binder replay. *)
          val syntax = ref ([] : (G.scope * Term.term * G.node) list)
          fun build frame bound term =
            (tick ();
             if Term.is_var term then
               (case Redblackmap.peek (bound,term) of
                  SOME node => node
                | NONE => raise ERR "prove" "unowned binder recipe variable")
             else if Term.is_const term then G.constant graph frame term
             else if Term.is_comb term then
               let val (f,x) = Term.dest_comb term
               in G.application graph frame (tree frame bound f,
                    tree frame bound x) end
             else
               let val (variable,body) =
                     SmtReplayImport.dest_abs_preserving_names term
                   val child = G.new_scope graph frame []
                   val binder = G.fresh_bound_variable graph child variable
                   val result = tree child
                     (Redblackmap.insert (bound,variable,binder)) body
                   val node = G.recorded_abstraction graph frame template_limit
                     {binder=binder,body=result,body_frame=child}
                   (* Recorded closure children share the owner's lifetime;
                      later consumers must still be able to inspect them. *)
               in node end)
          and tree frame bound term =
            if not bounded_variables then build frame bound term else
            let
              fun lookup [] = NONE
                | lookup ((saved,old,node)::rest) =
                    (tick ();
                     if saved = frame andalso
                         Portable.pointer_eq (old,term) then SOME node
                     else lookup rest)
            in case lookup (!syntax) of SOME node => node
              | NONE =>
                  let val node = build frame bound term
                      val _ = syntax := (frame,term,node) ::
                        List.take (!syntax,Int.min (7,length (!syntax)))
                  in node end
            end
          (* Discover the entire successful result before its single native
             INST. Substitute VARIABLES only, never expanded graph operands. *)
          val node = tree scope operands (Thm.concl theorem)
          val substitution = List.map (fn (actual,hole) =>
            {redex=hole,residue=G.representative graph actual}) bindings
          (* Physical construction/annotation reuse does not waive the
             native substitution's unfolded work. Pay the counting visits
             prospectively, then separately prepay INST's bounded operand
             on the same invocation allowance. *)
          val _ = if not bounded_variables then () else
            (case SmtReplayImport.bounded_raw_size_with_type_check_observed
                {check_type=check_type,observe=tick,limit=template_limit}
                (Thm.concl theorem) of
               SOME count => observe (IntInf.fromInt count)
             | NONE => raise ERR "prove"
                 "arithmetic operator schema exceeds local admission")
          val realized = SmtReplayRuleObservation.INST substitution theorem
        in finish node realized end
      fun binder_schema () =
        let
          val originals = List.map (G.representative graph) inputs
          val _ = List.app bounded originals
          val _ = List.app annotations originals
          (* Read retained constructor identities where available. A native
             x can name distinct scoped/kinded nodes, even WITHIN one binder;
             a single native-variable substitution would silently merge them.
             No construction or rehome in the input's frames is authorized. *)
          val named = ref (Redblackmap.mkDict Int.compare)
          fun hole node =
            case Redblackmap.peek (!named,G.node_id node) of
              SOME (_,term) => term
            | NONE =>
                let val pair = hd (allocate [node])
                in named := Redblackmap.insert
                     (!named,G.node_id node,pair);#2 pair end
          fun literal bound node =
            let
              fun name variable =
                case Redblackmap.peek (bound,variable) of
                  SOME term => term
                | NONE =>
                    let val actual = G.resolve_variable graph
                          (G.node_scope graph node) variable
                        val actual = case G.view graph actual of
                            G.Variable (_,term) =>
                              if Term.aconv term variable then actual else
                                G.variable graph (G.root_scope graph)
                                  G.RigidSource variable
                          | _ => G.variable graph (G.root_scope graph)
                              G.RigidSource variable
                    in hole actual end
              val term = G.representative graph node
            in Term.subst (List.map (fn variable =>
                 {redex=variable,residue=name variable}) (Term.free_vars term))
                 term end
          fun expose bound native node =
            (tick ();case G.view graph node of
               G.Constant _ => G.representative graph node
             | G.Variable _ =>
                 (case Redblackmap.peek (bound,G.node_id node) of
                    SOME term => term | NONE => hole node)
             | G.Application (f,x) =>
                 Term.mk_comb (expose bound native f,expose bound native x)
             | G.AdmittedBinder {binder,body,...} =>
                 let
                   (* Legacy constructors retain authentic child IDs too.
                      Reading them grants no construction/rehome permission
                      in an inferred body frame. *)
                   val (binder,binder_term,body) =
                     case G.recorded_binder_closure graph
                         (G.node_scope graph node) node of
                       NONE => (binder,G.representative graph binder,body)
                     | SOME closure =>
                         let val {binder,binder_term,body,...} =
                               G.binder_closure_data graph
                                 (G.node_scope graph node) closure
                         in (binder,binder_term,body) end
                   val variable = Term.mk_var
                     ("__smt_arith_bound_" ^
                        Int.toString (G.node_id binder),
                      G.type_of graph binder)
                   val body = expose
                     (Redblackmap.insert
                       (bound,G.node_id binder,variable))
                     (Redblackmap.insert (native,binder_term,variable)) body
                 in Term.mk_abs (variable,body) end
             | G.OpaqueRetained => literal native node)
          val templates = List.map
            (expose (Redblackmap.mkDict Int.compare)
              (Redblackmap.mkDict variable_compare)) inputs
          val bindings = List.map #2 (Redblackmap.listItems (!named))
          val _ = List.app bounded templates
          val theorem = procedure admit_obligation templates
        in binder_result bindings theorem end
      fun operator_schema () =
        let
          (* One stable typed name for each distinct graph Variable node. *)
          val bindings = allocate (List.map #2
            (Redblackmap.listItems (!operand_variables)))
          val holes = List.foldl (fn ((node,term),table) =>
            Redblackmap.insert (table,G.node_id node,(node,term)))
            (Redblackmap.mkDict Int.compare) bindings
          val syntax = ref (Redblackmap.mkDict Int.compare)
          fun operand node = #2 (Redblackmap.find (holes,G.node_id node))
          fun expose node =
            (tick ();
             case Redblackmap.peek (!syntax,G.node_id node) of
               SOME term => term
             | NONE =>
                 let val term = case G.view graph node of
                         G.Constant _ => G.representative graph node
                       | G.Application (operator,argument) =>
                           Term.mk_comb (expose operator,expose argument)
                       | _ => operand node
                     val _ = syntax := Redblackmap.insert
                       (!syntax,G.node_id node,term)
                 in term end)
          val templates = List.map expose inputs
          val _ = List.app bounded templates
          val proof = procedure admit_obligation templates
          val _ = bounded (Thm.concl proof)
          val _ = List.app bounded (Thm.hyp proof)
          val _ = List.app annotations (Thm.concl proof :: Thm.hyp proof)
          val pairs = List.map #2 (Redblackmap.listItems holes)
        in
          (* A checked datatype worker can introduce case lambdas even when
             its only input was a scrutinee variable (omitted dt_split).
             Reuse that SAME successful proof, never retry the procedure. *)
          if bounded_variables orelse
              SmtResource.exists_dag Term.is_abs (Thm.concl proof) then
            binder_result pairs
              (if bounded_variables then
                 (* Preserve the operator route's checked Boolean closure
                    (and its DISK_THM dependency), without graph rematching.
                    Its fixed EQT wrapper has the same +4 allowance below. *)
                 Drule.EQT_ELIM (Drule.EQT_INTRO proof)
               else proof)
          else let
          (* The four extra nodes are ONLY EQT_INTRO's fixed wrapper, not an
             increased input, result, skeleton, BV, binder or runtime cap. *)
          val schema = C.checked_graph_schema graph scope
            {theorem = Drule.EQT_INTRO proof,holes = List.map #2 pairs,
             operands = List.map #1 pairs,template_limit = template_limit+4}
          val node = C.graph_schema_source schema
          val conversion = C.graph_schema_leaf graph scope
            {schema=schema,observe=tick}
          val equality = case C.realize_typed_root_schema graph
              template_limit conversion of SOME theorem => theorem
            | NONE =>
                let val block = P.freeze graph
                      {scope=scope,roots=C.graph_roots conversion,sources=[],
                       template_limit=template_limit+4}
                    val edge = C.graph_assemble graph block conversion
                in P.realize block (C.graph_equality conversion) edge end
        in finish node (Drule.EQT_ELIM equality) end end
    in (if null (!opaque_nodes) then operator_schema ()
        else binder_schema ())
       handle TerminalAdmission (AdmissionCallback primary) =>
                propagate_admission_error primary
            | AdmissionCallback primary => raise primary end

  val prove_admitted = prove_admitted_using false
  (* Bag's complete bounded variable-only obligations need not pay for a
     second general graph matching programme over every shared element
     occurrence. The existing binder path discovers the entire result graph
     before one INST of VARIABLES only; no compound operand is substituted.
     All original input/Hyp/result/annotation admission remains mandatory. *)
  val prove_bounded_variables_admitted = prove_admitted_using true
end
