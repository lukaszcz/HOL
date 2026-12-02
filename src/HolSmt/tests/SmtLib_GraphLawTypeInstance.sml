(* Proposed explicit type-instance producer. No legacy selector change. *)
structure SmtLib_GraphLawTypeInstance :> SmtLib_GraphLawTypeInstance =
struct
  structure G = SmtReplayGraph
  structure P = SmtReplayProof
  structure I = SmtReplayImport
  structure W = SmtReplayInvocationWork
  val ERR = Feedback.mk_HOL_ERR "SmtLib_GraphLawTypeInstance"
  datatype producer = Producer of
    {graph : G.graph,scope : G.scope,original : P.closed_fact,
     limit : int,used : int ref,bytes : int ref,
     annotations : Type.hol_type list,variables : Type.hol_type vector,
     raw : int,binder : int,check_type : Type.hol_type -> unit,
     work : W.portfolio option}
  datatype plan = Plan of
    {producer : producer,theta : (Type.hol_type,Type.hol_type) Lib.subst,
     typed_annotations : Type.hol_type list,executed : bool ref}
    | IdentityPlan of {producer : producer,executed : bool ref}
  datatype instance = Instance of
    {producer : producer,typed : P.closed_fact,
     theta : (Type.hol_type,Type.hol_type) Lib.subst}
  fun original_theorem (Producer {original,...}) = P.closed_original original
  fun type_variables (Producer {variables,...}) =
    Vector.foldr op:: [] variables
  fun charged (Producer {used,...}) = !used
  fun spend (Producer {limit,used,work,...}) count =
    (if count < 0 orelse count > limit - !used then
       raise ERR "admit" "original cumulative type-instance cap exhausted"
     else ((case work of NONE => () | SOME budget => W.spend budget count);
           used := !used + count))
  fun run (Producer {work,...}) action =
    case work of NONE => action () | SOME budget => W.with_step budget action

  (* Types are visited BEFORE type_subst/compare/type_vars/matching. The
     declaration ID is retained by the actual Type object, not its text.
     Symbol byte totals are reported, not an invented admission allowance. *)
  fun type_walk spend bytes collect root =
    let
      (* A stack of borrowed spines avoids copying an unadmitted Args
         list. Each child is charged BEFORE its own type inspection. *)
      fun walk [] = ()
        | walk ([] :: rest) = walk rest
        | walk ((ty :: pending) :: rest) =
            (spend 1;
             if Type.is_vartype ty then
               (bytes := !bytes + String.size (Type.dest_vartype ty);
                collect ty;walk (pending :: rest))
             else let
               val {Thy,Tyop,Args} = Type.dest_thy_typeid ty
               val _ = bytes := !bytes + String.size Thy
               (* Tyop is the original kernel declaration identity. *)
               val _ = ignore Tyop
             in walk (Args :: pending :: rest) end)
    in walk [[root]] end

  (* The original-law inspection shared by the int and policy producers.
     The caller supplies what differs: the cap the charges run against
     and the Work spend. *)
  fun begin_walk {graph,original,template_limit,charge_limit,spend_work} =
    let
      val node = P.closed_node original
      val _ = List.app (fn kind =>
        case G.unfolded_nodes graph kind template_limit node of
          SOME n => if n <= template_limit then () else
            raise ERR "begin_original" "original graph metric exceeds cap"
        | NONE => raise ERR "begin_original" "unknown original graph metric")
        [G.RawNodes,G.BinderInclusiveNodes]
      val theorem = P.closed_original original
      val term = Thm.concl theorem
      (* Measure ACTUAL original input, not the canonical graph spelling.
         The existing counter has its own small binder/count-body envelope;
         it is not a theorem-free whole early-admission claim. *)
      val raw = case I.bounded_raw_size template_limit term of SOME n => n
        | NONE => raise ERR "begin_original" "actual original raw size"
      val binder = case I.bounded_binder_size template_limit term of
          SOME n => n
        | NONE => raise ERR "begin_original" "actual original binder size"
      val used = ref 0
      val bytes = ref 0
      fun charge n =
        if n < 0 orelse n > charge_limit - !used then
          raise ERR "begin_original" "original annotation/name cap exhausted"
        else (spend_work n;used := !used + n)
      val annotations = ref ([] : Type.hol_type list)
      val variables = ref ([] : Type.hol_type list)
      fun variable ty =
        let fun exists [] = false
              | exists (v :: rest) =
                  (charge 1; (* Each admitted atomic variable comparison. *)
                   Type.compare (v,ty) = EQUAL orelse exists rest)
        in if exists (!variables) then () else variables := ty :: !variables
        end
      fun annotation ty =
        (type_walk charge bytes variable ty;
         annotations := ty :: !annotations)
      (* Experimental inst1 can rename only when a matching new variable
         key has a DIFFERENT original type. ONE actual original type per
         spelling excludes that branch, including repeated same-type
         binder names in fixed BAG laws. Different-type collisions remain
         an explicitly unsupported pre-kernel refusal. *)
      val spellings = ref ([] : (string * Type.hol_type) list)
      fun spelling (name,ty) =
        let fun find [] = NONE
              | find ((held,old) :: rest) =
                  (charge 1; (* Text work has no symbol-byte grant. *)
                   if held = name then SOME old else find rest)
        in case find (!spellings) of
          NONE => spellings := (name,ty) :: !spellings
        | SOME held =>
            (type_walk charge bytes (fn _ => ()) held;
             type_walk charge bytes (fn _ => ()) ty;
             if Type.compare (held,ty) = EQUAL then () else
               raise ERR "begin_original" "ambiguous actual variable spelling")
        end
      fun walk current =
        let val _ = charge 1
            val _ = annotation (Term.type_of current)
        in
          if Term.is_comb current then
            let val (f,x) = Term.dest_comb current in
              walk f;walk x end
          else if Term.is_abs current then
            let val (v,body) = Term.dest_abs current
                val (name,ty) = Term.dest_var v
                val _ = annotation ty
                val _ = bytes := !bytes + String.size name
                val _ = spelling (name,ty)
            in walk body end
          else if Term.is_var current then
            let val value as (name,_) = Term.dest_var current
                val _ = bytes := !bytes + String.size name
            in spelling value end
          else ()
        end
      val _ = walk term
    in {used = used,bytes = bytes,raw = raw,binder = binder,
        annotations = List.rev (!annotations),
        variables = Vector.fromList (List.rev (!variables))} end

  fun begin_internal work graph scope {original,template_limit,check_type} =
    let
      val {used,bytes,raw,binder,annotations,variables} = begin_walk
        {graph = graph,original = original,
         template_limit = template_limit,charge_limit = template_limit,
         spend_work = fn n => (case work of NONE => ()
           | SOME budget => W.spend budget n)}
    in Producer {graph = graph,scope = scope,original = original,
      limit = template_limit,used = used,bytes = bytes,
      annotations = annotations,variables = variables,
      raw = raw,binder = binder,check_type = check_type,work = work} end

  (* Existing APIs retain their old per-producer cap and no-op hook. *)
  fun begin_original graph scope args = begin_internal NONE graph scope args
  fun begin_original_with_work graph scope
      {original,template_limit,check_type,work} =
    W.with_step work (fn () =>
      begin_internal (SOME work) graph scope
        {original = original,template_limit = template_limit,
         check_type = check_type})

  (* The instance preparation shared by the int and policy producers.  The
     caller supplies what differs: the error origin, the Work-charging spend
     and the Type policy. *)
  fun prepare_walk {name,spend,check,variables,annotations,
                    bytes,raw,binder} {bindings} =
    let
      val seen = ref ([] : int list)
      fun seen_index _ [] = false
        | seen_index index (old :: rest) =
            (spend 1;old = index orelse seen_index index rest)
      fun rows [] = []
        | rows ((index,residue) :: rest) =
            let
              val _ = spend 1 (* BEFORE ordinal/table lookup *)
              val _ = if index >= 0 andalso index < Vector.length variables
                  andalso not (seen_index index (!seen))
                then () else raise ERR name "invalid/duplicate domain"
              val _ = type_walk spend bytes (fn _ => ()) residue
              val _ = seen := index :: !seen
              val redex = Vector.sub (variables,index)
            in {redex = redex,residue = residue} :: rows rest end
      val theta = rows bindings
      (* Repeated annotations count separately. A returned residue is walked
         literally, never recursively substituted: self ranges/swaps are
         valid finite simultaneous instances, not unification cycles. *)
      fun lookup _ [] = NONE
        | lookup ty ({redex,residue} :: rest) =
            (* One forecast search plus TWO reserved kernel searches:
               Type.type_subst over annotations and actual INST_TYPE.
               Domain variables are admitted atomic types; text-byte work
               remains an explicit prerequisite outside this node counter. *)
            (spend 3;
             if Type.compare (redex,ty) = EQUAL then SOME residue
             else lookup ty rest)
      fun output ty =
        let val _ = spend 5
        in if Type.is_vartype ty then
          (case lookup ty theta of
             NONE =>
               (bytes := !bytes + String.size (Type.dest_vartype ty);1)
           | SOME residue =>
               let val count = ref 0
                   fun charge n = (spend (5*n);count := !count+n)
                   val _ = type_walk charge bytes (fn _ => ()) residue
               in !count end)
        else let val {Thy,Args,...} = Type.dest_thy_typeid ty
                 val _ = bytes := !bytes + String.size Thy
                 fun children [] size = size
                   | children (child :: rest) size =
                       children rest (size + output child)
             in children Args 1 end
        end
      val _ = List.app (ignore o output) annotations
      (* Reserve typed graph and P-recording incidences BEFORE proof work.
         Type instantiation preserves syntax shape under this no-rename
         envelope; binder variable slots are included independently. *)
      val _ = spend raw
      val _ = spend binder
      val _ = spend 1
      val output_types = List.map (Type.type_subst theta) annotations
      val _ = List.app check (annotations @ output_types)
    in {theta = theta,output_types = output_types} end

  fun prepare_internal (p as Producer
      {variables,annotations,bytes,raw,binder,check_type,...}) args =
    let val {theta,output_types} = prepare_walk
          {name = "prepare",spend = spend p,check = check_type,
           variables = variables,annotations = annotations,bytes = bytes,
           raw = raw,binder = binder} args
    in Plan {producer = p,theta = theta,
             typed_annotations = output_types,executed = ref false} end

  fun prepare p args = run p (fn () => prepare_internal p args)

  (* Empty-variable identity has no substitution, new type table,
     INST_TYPE, import or P recording. The original repeated portfolio is
     still paid BEFORE any policy call; no cumulative counter is reset.
     Shared by the int and policy producers; the caller supplies the error
     origin, the Work-charging spend and the Type policy. *)
  fun identity_walk {name,spend,variables,annotations,bytes,check_type} =
    let
      val _ = if Vector.length variables = 0 then () else
        raise ERR name "original law has type variables"
      (* Borrow the original list. Pay each retained policy-list incidence
         and actual type node BEFORE inspecting it or invoking policies. *)
      fun quote [] = ()
        | quote (ty :: rest) =
            (spend 1;type_walk spend bytes (fn _ => ()) ty;quote rest)
      val _ = quote annotations
      val _ = spend 2 (* Plan and retained identity-result records. *)
    in List.app check_type annotations end

  fun prepare_identity_internal (p as Producer
      {variables,annotations,bytes,check_type,...}) =
    (identity_walk
       {name = "prepare_identity",spend = spend p,variables = variables,
        annotations = annotations,bytes = bytes,check_type = check_type};
     IdentityPlan {producer = p,executed = ref false})

  fun prepare_identity p = run p (fn () => prepare_identity_internal p)

  fun planned_syntax (Plan {producer = Producer {raw,binder,...},
      typed_annotations,...}) =
    {raw = raw,binder = binder,typed_annotations = typed_annotations}
    | planned_syntax (IdentityPlan {producer = Producer
        {raw,binder,annotations,...},...}) =
        {raw = raw,binder = binder,typed_annotations = annotations}

  fun consume name executed =
    if !executed then raise ERR name "instance plan consumed"
    else executed := true

  (* The single-use INST_TYPE execution shared by the int and policy
     producers.  The caller supplies the error origin and the Graph
     import/open and Proof recording calls (int or policy); the type-count
     caps use limit.  The Type policy already ran at preparation. *)
  fun execute_walk {name,graph,original,limit,theta,executed,import,
                    record_opened,record_closed} =
    let
      val _ = consume name executed
      val theorem = Thm.INST_TYPE theta (P.closed_original original)
      (* Retain the whole genuine source bridge, including distinct raw
         occurrences of an alpha-shared binder. Do not discard child
         bridges. *)
      val imported = import (Thm.concl theorem)
      val node = #node (record_opened (#node imported))
      val _ = List.app (fn kind =>
        case G.unfolded_nodes graph kind limit node of
          SOME n => if n <= limit then () else
            raise ERR name "typed result metric exceeds original cap"
        | NONE => raise ERR name "typed result remains opaque")
        [G.RawNodes,G.BinderInclusiveNodes]
    in record_closed {node = node,theorem = theorem,check_type = fn _ => ()}
    end

  fun execute_internal (Plan {producer = p as Producer
      {graph,scope,original,limit,...},theta,executed,...}) =
    let val typed = execute_walk
          {name = "execute",graph = graph,original = original,limit = limit,
           theta = theta,executed = executed,
           import = fn term => G.import graph scope limit term,
           record_opened = fn node =>
             G.record_opened_view graph scope limit node,
           record_closed = fn {node,theorem,check_type} =>
             P.record_closed_from_import graph scope
               {node = node,theorem = theorem,template_limit = limit,
                check_type = check_type}}
    in Instance {producer = p,typed = typed,theta = theta} end
    | execute_internal (IdentityPlan {producer = p as Producer {original,...},
                                      executed}) =
        (consume "execute" executed;
         Instance {producer = p,typed = original,theta = []})

  fun execute (plan as Plan {producer,...}) =
    run producer (fn () => execute_internal plan)
    | execute (plan as IdentityPlan {producer,...}) =
        run producer (fn () => execute_internal plan)

  fun selected_original (Instance {producer = Producer {original,...},...}) =
    P.closed_original original
  fun typed_theorem (Instance {typed,...}) = P.closed_original typed
  fun typed_plan (Instance {typed,...}) = typed
  fun substitution (Instance {theta,...}) = theta
  fun specialize_internal (Instance {producer = p as Producer
      {graph,limit,bytes,check_type,...},typed,...}) {operands} =
    let
      fun admit [] = ()
        | admit (node :: rest) =
            let val _ = spend p 1
                val _ = List.app (fn kind =>
                  case G.unfolded_nodes graph kind limit node of
                    SOME n => if n <= limit then spend p n else
                      raise ERR "specialize" "operand exceeds original cap"
                  | NONE => raise ERR "specialize" "unknown operand metric")
                  [G.RawNodes,G.BinderInclusiveNodes]
                val _ = type_walk (spend p) bytes (fn _ => ())
                  (G.type_of graph node)
            in admit rest end
      val _ = admit operands
    in P.specialize_closed typed
         {operands = operands,check_type = check_type}
    end
  fun specialize (instance as Instance {producer,...}) args =
    run producer (fn () => specialize_internal instance args)
  structure RP=SmtReplayResourcePolicy
  structure NC=SmtReplayNativeContract
  datatype policy_producer = PolicyProducer of
    {graph : G.graph,scope : G.scope,original : P.closed_fact,
     limit : int,used : int ref,bytes : int ref,
     annotations : Type.hol_type list,variables : Type.hol_type vector,
     raw : int,binder : int,check_type : Type.hol_type -> unit,
     work : W.portfolio,import_limit : int,
     model_limit:int,policy_limit:RP.limit}
  datatype policy_plan = PolicyPlan of
    {policy_producer : policy_producer,theta : (Type.hol_type,Type.hol_type)
      Lib.subst,
     typed_annotations : Type.hol_type list,executed : bool ref}
    | PolicyIdentityPlan of
      {policy_producer : policy_producer,executed : bool ref}
  datatype policy_instance = PolicyInstance of
    {policy_producer : policy_producer,typed : P.closed_fact,
     theta : (Type.hol_type,Type.hol_type) Lib.subst}
  fun type_variables_with_policy (PolicyProducer {variables,...}) =
    Vector.foldr op:: [] variables
  fun charged_with_policy (PolicyProducer {used,...}) = !used
  fun spend (PolicyProducer {used,work,model_limit,...}) count =
    if count < 0 orelse count > model_limit - !used then
      raise ERR "admit"
        "original cumulative type-policy_instance cap exhausted"
    else (W.spend_policy work (IntInf.fromInt count);used := !used + count)
  fun run (PolicyProducer {work,...}) action = W.with_step work action

  (* Actual finite native contract, never an int metadata projection. *)
  fun begin_original_with_policy graph scope
      {original,check_type,work,native_contract} =
    W.with_step work (fn () =>
      let
        val native = NC.for_work native_contract
        val template_limit = #template_limit (#semantic_limits native)
        val model_limit = Int.min (template_limit,#type_work_limit native)
        val {used,bytes,raw,binder,annotations,variables} = begin_walk
          {graph = graph,original = original,
           template_limit = template_limit,charge_limit = model_limit,
           spend_work = fn n => W.spend_policy work (IntInf.fromInt n)}
      in PolicyProducer {graph = graph,scope = scope,original = original,
        limit = template_limit,used = used,bytes = bytes,
        annotations = annotations,variables = variables,
        raw = raw,binder = binder,check_type = check_type,work = work,
        import_limit = #import_limit native,model_limit = model_limit,
        policy_limit = #template_limit (W.semantic_policy work)} end)
    handle primary => (W.close work;raise primary)

  fun prepare_internal (p as PolicyProducer
    {variables,annotations,bytes,raw,binder,check_type,...}) args =
    let val {theta,output_types} = prepare_walk
          {name = "prepare_with_policy",spend = spend p,check = check_type,
           variables = variables,annotations = annotations,
           bytes = bytes,raw = raw,binder = binder} args
    in PolicyPlan {policy_producer = p,theta = theta,
             typed_annotations = output_types,executed = ref false} end

  fun prepare_with_policy p args = run p (fn () => prepare_internal p args)

  fun prepare_identity_internal (p as PolicyProducer
      {variables,annotations,bytes,check_type,...}) =
    (identity_walk
       {name = "prepare_identity_with_policy",spend = spend p,
        variables = variables,annotations = annotations,bytes = bytes,
        check_type = check_type};
     PolicyIdentityPlan {policy_producer = p,executed = ref false})

  fun prepare_identity_with_policy p = run p (fn () =>
    prepare_identity_internal p)

  fun planned_syntax_with_policy (PolicyPlan {policy_producer =
      PolicyProducer {raw,binder,...},typed_annotations,...}) =
    {raw = raw,binder = binder,typed_annotations = typed_annotations}
    | planned_syntax_with_policy (PolicyIdentityPlan {policy_producer =
        PolicyProducer {raw,binder,annotations,...},...}) =
        {raw = raw,binder = binder,typed_annotations = annotations}

  fun execute_internal (PolicyPlan {policy_producer = p as PolicyProducer
      {graph,scope,original,limit,policy_limit,import_limit,...},
       theta,executed,...}) =
    let val typed = execute_walk
          {name = "execute_with_policy",graph = graph,original = original,
           limit = limit,theta = theta,executed = executed,
           import = fn term => G.import_with_policy graph scope
             (RP.AtMost (IntInf.fromInt import_limit)) term,
           record_opened = fn node =>
             G.record_opened_view_with_policy graph scope
               (RP.AtMost (IntInf.fromInt limit)) node,
           record_closed = fn {node,theorem,check_type} =>
             P.record_closed_from_import_with_policy graph scope
               {node = node,theorem = theorem,template_limit = policy_limit,
                check_type = check_type}}
    in PolicyInstance {policy_producer = p,typed = typed,theta = theta} end
    | execute_internal (PolicyIdentityPlan {policy_producer = p as
        PolicyProducer {original,...},executed}) =
        (consume "execute_with_policy" executed;
         PolicyInstance {policy_producer = p,typed = original,theta = []})

  fun execute_with_policy (plan as PolicyPlan {policy_producer,...}) =
    run policy_producer (fn () => execute_internal plan)
    | execute_with_policy (plan as PolicyIdentityPlan {policy_producer,...}) =
        run policy_producer (fn () => execute_internal plan)

  fun typed_theorem_with_policy (PolicyInstance {typed,...}) =
    P.closed_original typed
  fun typed_plan_with_policy (PolicyInstance {typed,...}) = typed
  fun substitution_with_policy (PolicyInstance {theta,...}) = theta
end
