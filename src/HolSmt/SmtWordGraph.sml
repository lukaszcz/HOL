(* Copyright (c) 2026 The HOL4 contributors. *)

(* Sharing-preserving checked normalization for word-bearing Boolean graphs. *)

structure SmtWordGraph :> SmtWordGraph =
struct

  open HolKernel

  val ERR = Feedback.mk_HOL_ERR "SmtWordGraph"
  val maximum = SmtResource.max_skeleton_replay_dag_nodes

  val term_maximum = SmtResource.max_bv_replay_term_nodes

  datatype outcome = Proved of thm | Refuted
  exception CheckedRefutation
  exception CandidateSatMiss

  type proof_cache = (term, thm) Redblackmap.dict ref
  type indexed_proof_cache = (int, thm) Redblackmap.dict ref
  type frontier_cache =
    (term,(thm option * (int * hol_type) list) option)
      Redblackmap.dict ref
  type context =
    {normalized : indexed_proof_cache, expanded : indexed_proof_cache,
     proof_normalized : indexed_proof_cache,
     proof_expanded : indexed_proof_cache,
     index : term -> int option, entries : int ref,
     word_schemas : proof_cache, bit_schemas : proof_cache,
     proof_schemas : proof_cache,
     frontier_programs : frontier_cache,
     proof_frontier_programs : frontier_cache,
     schema_entries : int ref, local_schema_entries : int ref,
     local_law_reuse : bool,
     sat_context : SmtSkeletonProve.sat_context,
     cache_generation : unit ref ref,
     cache_live_check : term -> bool,
     prepare_budget : unit -> unit,
     refresh_caches : unit -> unit}

  fun new_context_with_local_laws local_law_reuse : context =
    let
      val signature_witness = ref (SmtSkeletonProve.cache_signature ())
      val cache_generation = ref (ref ())
      val live_hints = ref (NONE : SmtSkeletonProve.live_memo option)
      val normalized = ref (Redblackmap.mkDict Int.compare)
      val expanded = ref (Redblackmap.mkDict Int.compare)
      val proof_normalized = ref (Redblackmap.mkDict Int.compare)
      val proof_expanded = ref (Redblackmap.mkDict Int.compare)
      val index = ref (SmtResource.new_bounded_term_index maximum)
      val word_schemas = ref (Redblackmap.mkDict Term.compare)
      val bit_schemas = ref (Redblackmap.mkDict Term.compare)
      val proof_schemas = ref (Redblackmap.mkDict Term.compare)
      val frontier_programs = ref (Redblackmap.mkDict Term.compare)
      val proof_frontier_programs = ref (Redblackmap.mkDict Term.compare)
      val entries = ref 0 and schema_entries = ref 0
      val sat_context = SmtSkeletonProve.new_sat_context ()
      val factor = ref (SmtResource.step_factor ())
      fun reset_caches () =
          (cache_generation := ref ();
           live_hints := NONE;
           normalized := Redblackmap.mkDict Int.compare;
           expanded := Redblackmap.mkDict Int.compare;
           proof_normalized := Redblackmap.mkDict Int.compare;
           proof_expanded := Redblackmap.mkDict Int.compare;
           index := SmtResource.new_bounded_term_index maximum;
           word_schemas := Redblackmap.mkDict Term.compare;
           bit_schemas := Redblackmap.mkDict Term.compare;
           proof_schemas := Redblackmap.mkDict Term.compare;
           frontier_programs := Redblackmap.mkDict Term.compare;
           proof_frontier_programs := Redblackmap.mkDict Term.compare;
           entries := 0; schema_entries := 0;
           #refresh_caches sat_context ();
           signature_witness := SmtSkeletonProve.cache_signature ())
      fun refresh_caches () =
        if SmtSkeletonProve.cache_signature_matches (!signature_witness)
        then () else reset_caches ()
      (* A retained frontier program may have declined a projection at its
         previous width allowance. Rebuild such programs on a new factor. *)
      fun prepare_budget () =
        let val current = SmtResource.step_factor () in
          if current = !factor then ()
          else (reset_caches (); factor := current)
        end
      fun cache_live_check term =
        let
          val _ = refresh_caches ()
          val memo = case !live_hints of SOME memo => memo
            | NONE => let val memo = SmtSkeletonProve.new_live_memo ()
                      in live_hints := SOME memo; memo end
        in SmtSkeletonProve.live_check_with_hints
          (!signature_witness) memo term end
    in
      {normalized = normalized, expanded = expanded, entries = entries,
       proof_normalized = proof_normalized, proof_expanded = proof_expanded,
       index = fn term => (refresh_caches (); (!index) term),
       word_schemas = word_schemas, bit_schemas = bit_schemas,
       proof_schemas = proof_schemas, schema_entries = schema_entries,
       local_schema_entries = schema_entries,
       frontier_programs = frontier_programs,
       proof_frontier_programs = proof_frontier_programs,
       local_law_reuse = local_law_reuse, sat_context = sat_context,
       cache_generation = cache_generation,
       cache_live_check = cache_live_check, prepare_budget = prepare_budget,
       refresh_caches = refresh_caches}
    end

  fun new_context () = new_context_with_local_laws false

  (* Word normalization and proof-only reflexivity have distinct normal
     forms. Share checked operator/SAT schemas, not callback-sensitive node
     results; their aggregate entry limit is still the original bound. *)
  fun proof_context (context : context) : context =
    {normalized= #proof_normalized context,expanded= #proof_expanded context,
     proof_normalized= #proof_normalized context,
     proof_expanded= #proof_expanded context,index= #index context,
     entries= #entries context,word_schemas= #word_schemas context,
     bit_schemas= #bit_schemas context,proof_schemas= #proof_schemas context,
     schema_entries= #schema_entries context,
     local_schema_entries= #local_schema_entries context,
     frontier_programs= #proof_frontier_programs context,
     proof_frontier_programs= #proof_frontier_programs context,
     local_law_reuse= #local_law_reuse context,
     sat_context= #sat_context context,
     cache_generation= #cache_generation context,
     cache_live_check= #cache_live_check context,
     prepare_budget= #prepare_budget context,
     refresh_caches= #refresh_caches context}

  fun schema_lookup (context : context) cache source =
    (#refresh_caches context ();
    case Redblackmap.peek (!cache, source) of
      NONE => NONE
    | SOME theorem =>
        SOME (SmtSkeletonProve.anchor_left source theorem, true))

  fun context_lookup (context : context) cache source =
    (#refresh_caches context ();
    case (#index context) source of
      NONE => NONE
    | SOME id =>
        (case Redblackmap.peek (!cache, id) of
           NONE => NONE
         | SOME theorem =>
             SOME (SmtSkeletonProve.anchor_left source theorem, true)))

  fun context_save (context : context) cache source (theorem, changed) =
    (#refresh_caches context ();
    if not changed orelse !(#entries context) >= maximum orelse
       not (#cache_live_check context (Thm.concl theorem)) then ()
    else
      case (#index context) source of NONE => () | SOME id =>
      if Option.isSome (Redblackmap.peek (!cache, id)) then () else let
        val _ = if List.null (Thm.hyp theorem) then ()
          else raise ERR "context_save" "normalization has hypotheses"
        val _ = Library.check_oracle_tags "SmtWordGraph" "context_save"
          theorem
      in
        cache := Redblackmap.insert (!cache, id, theorem);
        #entries context := !(#entries context) + 1
      end)

  (* Portable HOL does not expose a numeric physical-identity key.  Small
     operation-local caches use pointer lists (SmtPointerTable.peek); the
     potentially large generated graph uses SmtPointerTable's shallow-hash
     buckets.  Neither lookup unfolds equal
     shared terms through Term.compare. *)
  fun eager_bits value =
    if value = Arbnum.zero then 1
    else 1 + Arbnum.toInt (Arbnum.log2 value)

  fun bounded_eager_product digit_limit left right =
    if digit_limit < 1 orelse eager_bits left > digit_limit orelse
       eager_bits right > digit_limit then NONE
    else if left = Arbnum.zero orelse right = Arbnum.zero then SOME Arbnum.zero
    else if left = Arbnum.one then SOME right
    else if right = Arbnum.one then SOME left
    else if eager_bits left + eager_bits right - 1 > digit_limit then NONE
    else
      (* The lower bit-length bound permits at most one additional digit of
         temporary product here.  Inspect that exact product before retaining
         it as an admitted eager intermediate. *)
      let val product = Arbnum.* (left, right)
      in if eager_bits product <= digit_limit then SOME product else NONE end

  datatype dimension = UnknownDimension | Within of Arbnum.num | TooLarge

  datatype eager_dimension =
      EagerUnknown
    | EagerWithin of Arbnum.num
    | EagerTooLarge

  datatype type_key =
      TypeVariableKey of string
    | TypeOperatorKey of KernelSig.kernelid * int list

  fun int_list_compare ([], []) = EQUAL
    | int_list_compare ([], _ :: _) = LESS
    | int_list_compare (_ :: _, []) = GREATER
    | int_list_compare (left :: lefts, right :: rights) =
        (case Int.compare (left, right) of
           EQUAL => int_list_compare (lefts, rights)
         | order => order)

  fun type_key_compare
      (TypeVariableKey left, TypeVariableKey right) =
        String.compare (left, right)
    | type_key_compare (TypeVariableKey _, TypeOperatorKey _) = LESS
    | type_key_compare (TypeOperatorKey _, TypeVariableKey _) = GREATER
    | type_key_compare
        (TypeOperatorKey (left, lefts), TypeOperatorKey (right, rights)) =
        (case KernelSig.id_compare (left, right) of
           EQUAL => int_list_compare (lefts, rights)
         | order => order)

  type type_info =
    {cardinality : dimension, eager : eager_dimension,
     tree_work : int, identity : int}

  type type_admission =
    {type_info : hol_type -> type_info,
     check_primitive_type : hol_type -> unit,
     bounded_word_width : hol_type -> dimension}

  fun new_type_admission () =
    let
      val width_limit = SmtResource.scaled maximum
      val width_unbounded = SOME width_limit = Int.maxInt
      val dimension_limit = Arbnum.fromInt width_limit
      val type_work_limit =
        SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      val eager_digit_limit = Int.max (1, (type_work_limit - 3) div 2)
      val eager_digit_limit_num = Arbnum.fromInt eager_digit_limit
      val type_cache = ref ([] : (hol_type * type_info) list)
      val type_infos = ref
        (Redblackmap.mkDict type_key_compare :
          (type_key, type_info) Redblackmap.dict)
      val next_type_id = ref 0
      val type_nodes = ref 0
      fun operator_id ty = #Tyop (Type.dest_thy_typeid ty)
      val one_id = operator_id (fcpSyntax.mk_int_numeric_type 1)
      val bit0_id = operator_id (fcpSyntax.mk_int_numeric_type 2)
      val bit1_id = operator_id (fcpSyntax.mk_int_numeric_type 3)
      val sum_id = operator_id
        (Type.mk_thy_type
          {Thy = "sum", Tyop = "sum", Args = [Type.bool, Type.bool]})
      val prod_id = operator_id
        (Type.mk_thy_type
          {Thy = "pair", Tyop = "prod", Args = [Type.bool, Type.bool]})
      val fun_id = operator_id (Type.bool --> Type.bool)
      val cart_id = operator_id
        (fcpSyntax.mk_cart_type (Type.bool, Type.bool))
      fun same_operator left right =
        KernelSig.id_compare (left, right) = EQUAL

      fun bounded_count_add left right =
        if left <= type_work_limit andalso right <= type_work_limit - left
        then left + right
        else if SOME type_work_limit = Int.maxInt then type_work_limit
        else type_work_limit + 1

      fun bounded_plus (Within left) (Within right) =
            let val result = Arbnum.+ (left, right)
            in if Arbnum.<= (result, dimension_limit)
               then Within result else TooLarge end
        | bounded_plus TooLarge _ = TooLarge
        | bounded_plus _ TooLarge = TooLarge
        | bounded_plus _ _ = UnknownDimension

      fun bounded_times (Within left) right =
            if left = Arbnum.one then right
            else (case right of
                    Within value =>
                      let val result = Arbnum.* (left, value)
                      in if Arbnum.<= (result, dimension_limit)
                         then Within result else TooLarge end
                  | TooLarge => TooLarge
                  | UnknownDimension => UnknownDimension)
        | bounded_times left (Within right) =
            if right = Arbnum.one then left
            else (case left of TooLarge => TooLarge
                 | UnknownDimension => UnknownDimension
                 | Within _ => raise ERR "bounded_times" "impossible")
        | bounded_times TooLarge _ = TooLarge
        | bounded_times _ TooLarge = TooLarge
        | bounded_times _ _ = UnknownDimension

      fun bounded_power base exponent =
        if base = Arbnum.one then Within Arbnum.one
        else
          case exponent of
            Within power =>
              let
                fun loop n result =
                  if n = Arbnum.zero then Within result
                  else if Arbnum.>
                      (result, Arbnum.div (dimension_limit, base)) then
                    TooLarge
                  else loop (Arbnum.less1 n) (Arbnum.* (result, base))
              in loop power Arbnum.one end
          | TooLarge => TooLarge
          | UnknownDimension => UnknownDimension

      fun eager_plus (EagerWithin left) (EagerWithin right) =
            if Int.max (eager_bits left, eager_bits right) + 1 >
               eager_digit_limit then EagerTooLarge
            else EagerWithin (Arbnum.+ (left, right))
        | eager_plus EagerTooLarge _ = EagerTooLarge
        | eager_plus _ EagerTooLarge = EagerTooLarge
        | eager_plus _ _ = EagerUnknown

      fun eager_times (EagerWithin left) (EagerWithin right) =
            if left = Arbnum.zero orelse right = Arbnum.zero then
              EagerWithin Arbnum.zero
            else if left = Arbnum.one then EagerWithin right
            else if right = Arbnum.one then EagerWithin left
            else
              (case bounded_eager_product eager_digit_limit left right of
                 SOME product => EagerWithin product
               | NONE => EagerTooLarge)
        | eager_times EagerTooLarge _ = EagerTooLarge
        | eager_times _ EagerTooLarge = EagerTooLarge
        | eager_times _ _ = EagerUnknown

      fun eager_power (EagerWithin base) (EagerWithin exponent) =
            if exponent = Arbnum.zero then EagerWithin Arbnum.one
            else if base = Arbnum.zero then EagerWithin Arbnum.zero
            else if base = Arbnum.one then EagerWithin Arbnum.one
            else if Arbnum.> (exponent, eager_digit_limit_num) then
              EagerTooLarge
            else
              let
                val two = Arbnum.fromInt 2
                fun loop power factor result =
                  if power = Arbnum.zero then EagerWithin result
                  else
                    let
                      val result' =
                        if Arbnum.mod (power, two) = Arbnum.one then
                          eager_times (EagerWithin result)
                            (EagerWithin factor)
                        else EagerWithin result
                    in
                      case result' of
                        EagerWithin value =>
                          if power = Arbnum.one then EagerWithin value
                          else
                            (case eager_times (EagerWithin factor)
                                (EagerWithin factor) of
                               EagerWithin square => loop
                                 (Arbnum.div (power, two)) square value
                             | other => other)
                      | other => other
                    end
              in loop exponent base Arbnum.one end
        | eager_power EagerTooLarge _ = EagerTooLarge
        | eager_power _ EagerTooLarge = EagerTooLarge
        | eager_power _ _ = EagerUnknown

      fun type_info ty =
        case SmtResource.recent_pointer_lookup type_cache ty of
          SOME info => info
        | NONE =>
            let
              val arguments = if Type.is_vartype ty then []
                else Lib.snd (Type.dest_type ty)
              val children = List.map type_info arguments
              val key = if Type.is_vartype ty then
                  TypeVariableKey (Type.dest_vartype ty)
                else TypeOperatorKey
                  (operator_id ty, List.map #identity children)
              val info =
                case Redblackmap.peek (!type_infos, key) of
                  SOME saved => saved
                | NONE =>
                    let
                      val _ = type_nodes := !type_nodes + 1
                      val _ = SmtResource.check_effective_limit
                        "word-graph-type-dag" width_limit (!type_nodes)
                      val tree_work = List.foldl
                        (fn ({tree_work, ...}, total) =>
                          bounded_count_add total tree_work) 1 children
                      val id = if Type.is_vartype ty then NONE
                        else SOME (operator_id ty)
                      fun selected expected =
                        case id of SOME actual => same_operator actual expected
                         | NONE => false
                      val cardinality =
                        if width_unbounded then UnknownDimension
                        else case children of
                          [] => if selected one_id then Within Arbnum.one
                            else UnknownDimension
                        | [child] =>
                            if selected bit0_id then bounded_times
                              (Within (Arbnum.fromInt 2)) (#cardinality child)
                            else if selected bit1_id then bounded_plus
                              (Within Arbnum.one)
                              (bounded_times (Within (Arbnum.fromInt 2))
                                (#cardinality child))
                            else UnknownDimension
                        | [left, right] =>
                            if selected sum_id then bounded_plus
                              (#cardinality left) (#cardinality right)
                            else if selected prod_id then bounded_times
                              (#cardinality left) (#cardinality right)
                            else if selected fun_id then
                              (case #cardinality right of
                                 Within base => bounded_power base
                                   (#cardinality left)
                               | TooLarge => TooLarge
                               | UnknownDimension => UnknownDimension)
                            else if selected cart_id then
                              (case #cardinality left of
                                 Within base => bounded_power base
                                   (#cardinality right)
                               | TooLarge => TooLarge
                               | UnknownDimension => UnknownDimension)
                            else UnknownDimension
                        | _ => UnknownDimension
                      fun evaluate () =
                        case children of
                          [] => if selected one_id then EagerWithin Arbnum.one
                            else EagerUnknown
                        | [child] =>
                            if selected bit0_id then eager_times
                              (EagerWithin (Arbnum.fromInt 2)) (#eager child)
                            else if selected bit1_id then eager_plus
                              (EagerWithin Arbnum.one)
                              (eager_times (EagerWithin (Arbnum.fromInt 2))
                                (#eager child))
                            else EagerUnknown
                        | [left, right] =>
                            if selected sum_id then eager_plus
                              (#eager left) (#eager right)
                            else if selected prod_id then eager_times
                              (#eager left) (#eager right)
                            else if selected fun_id then eager_power
                              (#eager right) (#eager left)
                            else if selected cart_id then eager_power
                              (#eager left) (#eager right)
                            else EagerUnknown
                        | _ => EagerUnknown
                      fun unrepresentable () = SmtResource.refuse_limit
                        "word-graph-dimension-evaluation"
                        "dimension exceeds the numeric representation"
                      val eager = evaluate ()
                        handle Overflow => unrepresentable ()
                             | Size => unrepresentable ()
                      val created =
                        {cardinality = cardinality, eager = eager,
                         tree_work = tree_work, identity = !next_type_id}
                      val _ = next_type_id := !next_type_id + 1
                      val _ = type_infos :=
                        Redblackmap.insert (!type_infos, key, created)
                    in created end
              val _ = type_cache := (ty, info) :: !type_cache
            in info end

      fun refuse_eager () =
        if SOME type_work_limit = Int.maxInt then
          SmtResource.refuse_limit "word-graph-dimension-evaluation"
            "dimension exceeds the numeric representation"
        else SmtResource.node_limit
          "word-graph-dimension-evaluation" type_work_limit

      fun width_of ({cardinality, eager, ...} : type_info) =
        if not width_unbounded then cardinality
        else case eager of
          EagerWithin width => Within width
        | EagerUnknown => UnknownDimension
        | EagerTooLarge => refuse_eager ()

      fun bounded_word_width ty =
        width_of (type_info (wordsSyntax.dest_word_type ty))

      fun check_primitive_type ty =
        let
          val {tree_work, ...} = type_info ty
          val seen = ref ([] : (hol_type * unit) list)
          fun check_width nested =
            case List.find (fn (saved, _) =>
                Portable.pointer_eq (nested, saved)) (!seen) of
              SOME (_, ()) => ()
            | NONE =>
                (seen := (nested, ()) :: !seen;
                 if wordsSyntax.is_word_type nested then
                   let val dimension = type_info
                     (wordsSyntax.dest_word_type nested)
                   in
                     (case #eager dimension of
                        EagerWithin _ => ()
                      | EagerUnknown => raise Conv.UNCHANGED
                      | EagerTooLarge => refuse_eager ());
                     case width_of dimension of
                       Within _ => ()
                     | UnknownDimension => raise Conv.UNCHANGED
                     | TooLarge => SmtResource.node_limit
                         "word-graph-width" width_limit
                   end
                 else if Type.is_vartype nested then ()
                 else List.app check_width (Lib.snd (Type.dest_type nested)))
        in
          SmtResource.check_effective_limit "word-graph-primitive-type-tree"
            type_work_limit tree_work;
          check_width ty
        end
    in
      {type_info = type_info,
       check_primitive_type = check_primitive_type,
       bounded_word_width = bounded_word_width}
    end

  fun admit_primitive_type admission ty =
    #check_primitive_type admission ty

  fun word_width admission ty =
    (#check_primitive_type admission ty;
     case #bounded_word_width admission ty of
       Within width => width
     | UnknownDimension => raise Conv.UNCHANGED
     | TooLarge => raise ERR "word_width" "admission invariant")

  fun unchanged_node _ = raise Conv.UNCHANGED

  (* A stable identity lets the native template worker avoid preparing
     callbacks whose own first test would decline without a primitive. *)
  fun reflexive_node term =
    if boolSyntax.is_eq term then SmtReplayCanon.reflexive_equality_conv term
    else raise Conv.UNCHANGED

  (* Native matching/simplification can inspect annotations as well as
     terms. Bound their syntax WITHOUT evaluating word dimensions: a
     projection may discard an inadmissibly wide, unused producer. *)
  fun admit_callback_template (admission : type_admission) root =
    let
      val limit = SmtResource.max_bv_replay_term_nodes
      val _ = SmtResource.check_nodes "word-graph-schema"
        SmtResource.term_nodes_up_to term_maximum root
      val seen = ref ([] : term list)
      fun visit term =
        if List.exists (fn old => Portable.pointer_eq (old,term)) (!seen)
        then () else
          let
            val _ = seen := term :: !seen
            val {tree_work,...} = #type_info admission (Term.type_of term)
            val _ = SmtResource.check_limit "word-graph-primitive-type-tree"
              limit tree_work
          in List.app visit (SmtResource.term_children term) end
    in visit root end

  fun admit_callback_dimensions (admission : type_admission) root =
    let
      val seen = ref ([] : term list)
      fun visit term =
        if List.exists (fn old => Portable.pointer_eq (old,term)) (!seen)
        then () else let
          val _ = seen := term :: !seen
          val (head,args) = boolSyntax.strip_comb term
          val selector = Term.is_const head andalso
            let val {Thy,Name,...} = Term.dest_thy_const head
            in Thy="pair" andalso (Name="FST" orelse Name="SND") end
          val full_word_operator = Term.is_const head andalso
            #Thy (Term.dest_thy_const head)="words" andalso
            length args=length (#1
              (boolSyntax.strip_fun (Term.type_of head)))
          val relation = boolSyntax.is_eq term andalso
            wordsSyntax.is_word_type (Term.type_of (boolSyntax.lhs term))
          val projection = wordsSyntax.is_index term andalso
            wordsSyntax.is_word_type
              (Term.type_of (#1 (wordsSyntax.dest_index term)))
          val _ = if full_word_operator orelse relation orelse projection then
            #check_primitive_type admission (Term.type_of head) else ()
        in
          (* Fixed field projections retain first refusal. Their schema
             keeps producer fields opaque and does not evaluate dimensions. *)
          if selector then ()
          else List.app visit (SmtResource.term_children term)
        end
    in visit root end

  fun checked_node_callback admission callback term =
    if Portable.pointer_eq (callback,unchanged_node) then callback term
    else (admit_callback_dimensions admission term; callback term)

  fun guarded_conversions {word_conversion,bit_conversion,node_conversion} =
    let
      (* Optional schema admission may fall back, but not after a primitive
         failed on a resource limit. Keep the exception itself intact for
         profiling/cleanup, and share this flag through binder discovery.
         Admission stays OUTSIDE the tracked raw callback. *)
      val callback_failed = ref false
      fun track conversion =
        if Portable.pointer_eq (conversion,unchanged_node) then conversion
        else fn term => conversion term
          handle exn as Feedback.HOL_ERR error =>
            (if SmtResource.is_limit error then
               callback_failed := true else ();
             raise exn)
      val node_conversion = track node_conversion
    in
      {callback_failed=callback_failed,
       word_conversion=track word_conversion,
       bit_conversion=track bit_conversion,
       node_conversion=fn admission =>
         if Portable.pointer_eq (node_conversion,unchanged_node)
         then unchanged_node
         else checked_node_callback admission node_conversion}
    end

  val add_to_bsum = blastTheory.BITWISE_ADD
  val bsum_conv = Conv.REWR_CONV
    (Rewrite.REWRITE_RULE [blastTheory.bsum_def] blastTheory.BSUM_def)
  val carry_zero_conv = Conv.REWR_CONV (Thm.CONJUNCT1 blastTheory.BCARRY_def)
  val carry_suc_conv = Conv.REWR_CONV (Rewrite.REWRITE_RULE
    [blastTheory.bcarry_def] (Thm.CONJUNCT2 blastTheory.BCARRY_def))
  val carry_head = Term.prim_mk_const {Thy="blast", Name="BCARRY"}

  (* Graph producers run this worker only on bounded operator templates:
     their INST residues are schema holes, never actual graph operands.
     The independent term-facing FP adapter below retains its old contract. *)
  fun normalize_template_stopping_using_in stop share_ripple
      (context : context) reuse type_admission
      protect_callbacks
      {word_conversion, bit_conversion, node_conversion, callback_failed}
      root =
    let
      val _ = #refresh_caches context ()
      val signature_witness = SmtSkeletonProve.cache_signature ()
      (* After a callback changes signatures, discard local hints as well.
         Rebuild local DAG memoization rather than disabling it: even this
         fallback must not unfold shared graphs. Do not publish results from
         this invocation into the retained caches after such a change. *)
      val generation_witness = !(#cache_generation context)
      val local_signature = ref signature_witness
      val local_generation = ref generation_witness
      val reset_local = ref (fn () => ())
      fun reusable () =
        (#refresh_caches context ();
         if !local_generation = !(#cache_generation context) andalso
            SmtSkeletonProve.cache_signature_matches (!local_signature)
         then () else
           ((!reset_local) ();
            local_signature := SmtSkeletonProve.cache_signature ();
            local_generation := !(#cache_generation context));
         generation_witness = !(#cache_generation context) andalso
         SmtSkeletonProve.cache_signature_matches signature_witness)
      (* Reserve operand names from the entire admitted input, including
         variables exposed when the bounded walk opens binders. Keep only
         names that can collide with a schema operand. *)
      val operand_prefix = "word_graph_operand_"
      val reserved = ref (HOLset.empty String.compare)
      fun reserve_operand_name term =
        if Term.is_var term then
          let val (name, _) = Term.dest_var term in
            if String.isPrefix operand_prefix name then
              reserved := HOLset.add (!reserved, name)
            else ()
          end
        else ()
      val input_limit = SmtResource.scaled maximum
      val input_nodes = SmtResource.dag_nodes_up_to_with_inspector
        reserve_operand_name input_limit root
      val _ = SmtResource.check_effective_limit
        "word-graph-input" input_limit input_nodes
      val bucket_count = 8191
      (* Operator templates are usually tiny.  Allocate their physical
         indexes to match the admitted input, growing only when generated
         syntax needs it. The initial sizing limit is also the plateau.
         Exact pointer keys decide cache hits. *)
      val initial_buckets = Int.max (17, Int.min (bucket_count, input_nodes))
      fun new_pointer_table () : 'a SmtPointerTable.table =
        SmtPointerTable.new
          {hint = SmtResource.pointer_code, initial = initial_buckets,
           plateau = bucket_count}
      val serial = ref 0

      fun fresh ty =
        let
          val name = operand_prefix ^ Int.toString (!serial)
          val _ = serial := !serial + 1
        in
          if HOLset.member (!reserved, name) then fresh ty
          else Term.mk_var (name, ty)
        end

      fun literal term =
        Term.is_const term orelse numSyntax.is_numeral term orelse
        wordsSyntax.is_word_literal term

      val node_conversion = node_conversion type_admission
      val type_info = #type_info type_admission
      val bounded_word_width = #bounded_word_width type_admission
      val check_primitive_type = #check_primitive_type type_admission

      fun is_word_projection term =
        wordsSyntax.is_index term andalso
        wordsSyntax.is_word_type
          (Term.type_of (Lib.fst (wordsSyntax.dest_index term)))

      datatype node_key =
          ConstantKey of int * int
        | ApplicationKey of int * int * int
        | AbstractionKey of int * int * int

      fun node_key_compare (ConstantKey left, ConstantKey right) =
            pair_compare (Int.compare, Int.compare) (left, right)
        | node_key_compare (ConstantKey _, _) = LESS
        | node_key_compare (_, ConstantKey _) = GREATER
        | node_key_compare (ApplicationKey (f,x,t), ApplicationKey (g,y,u)) =
            pair_compare (Int.compare, pair_compare (Int.compare, Int.compare))
              ((f,(x,t)), (g,(y,u)))
        | node_key_compare (ApplicationKey _, _) = LESS
        | node_key_compare (_, ApplicationKey _) = GREATER
        | node_key_compare (AbstractionKey (v,b,t), AbstractionKey (w,c,u)) =
            pair_compare (Int.compare, pair_compare (Int.compare, Int.compare))
              ((v,(b,t)), (w,(c,u)))

      fun node_key_hash (ConstantKey fields) =
            SmtResource.integer_pair_hash fields
        | node_key_hash (ApplicationKey (operator,operand,ty)) =
            Word.xorb (SmtResource.integer_pair_hash (operator,operand),
              Word.* (0w173,Word.fromInt ty))
        | node_key_hash (AbstractionKey (binder,body,ty)) =
            Word.xorb (SmtResource.integer_pair_hash (binder,body),
              Word.* (0w179,Word.fromInt ty))

      val next_node_id = ref 0
      val node_pointer_cache : int SmtPointerTable.table =
        new_pointer_table ()
      val node_keys = SmtResource.new_key_map node_key_compare node_key_hash
      val constant_identities = ref ([] : (term * int) list)
      val next_constant_id = ref 0

      fun new_node_id () =
        let val identity = !next_node_id
        in next_node_id := identity + 1; identity end

      fun constant_id term =
        case List.find (fn (saved, _) => Term.same_const term saved)
            (!constant_identities) of
          SOME (_, identity) => identity
        | NONE =>
            let val identity = !next_constant_id
            in
              next_constant_id := identity + 1;
              constant_identities := (term, identity) :: !constant_identities;
              identity
            end

      fun intern_node key term =
        case #peek node_keys key of
          SOME entry => entry
        | NONE =>
            let val entry = (new_node_id (),term)
            in #insert node_keys (key,entry); entry end

      fun typed_constant_id term tyid =
        #1 (intern_node (ConstantKey (constant_id term,tyid)) term)

      fun node_id term =
        SmtPointerTable.memo node_pointer_cache term (fn () =>
          let val tyid = #identity (type_info (Term.type_of term))
          in
            if Term.is_const term then typed_constant_id term tyid
            else new_node_id ()
          end)

      fun canonicalize_key key theorem =
        let
          val right = boolSyntax.rhs (Thm.concl theorem)
          val (identity,representative) = intern_node key right
          val theorem =
            if Portable.pointer_eq (right,representative) then theorem
            else SmtSkeletonProve.anchor_right representative theorem
        in (theorem,identity) end

      fun full_words_operator term =
        if not (Term.is_comb term) then false
        else
          let
            val (head, arguments) = boolSyntax.strip_comb term
            val (argument_types, result_type) =
              boolSyntax.strip_fun (Term.type_of head)
          in
            Term.is_const head andalso
            #Thy (Term.dest_thy_const head) = "words" andalso
            List.length arguments = List.length argument_types andalso
            List.exists wordsSyntax.is_word_type
              (result_type :: argument_types)
          end

      fun full_projection_operator term =
        if not (Term.is_comb term) then false
        else
          let
            val (head, arguments) = boolSyntax.strip_comb term
            val (argument_types, result_type) =
              boolSyntax.strip_fun (Term.type_of head)
          in
            if not (Term.is_const head) then false
            else
              let val {Thy, Name, ...} = Term.dest_thy_const head
              in
                List.length arguments = List.length argument_types andalso
                wordsSyntax.is_word_type result_type andalso
                (Thy = "words" orelse Thy = "bitstring" orelse Thy = "fcp"
                 orelse Thy = "bool" andalso Name = "COND")
              end
          end

      fun word_relation term =
        wordsSyntax.is_word_lo term orelse
        (boolSyntax.is_eq term andalso
         wordsSyntax.is_word_type
           (Term.type_of (Lib.fst (boolSyntax.dest_eq term))))

      fun schematize head arguments rebuild =
        let
          val _ = check_primitive_type (Term.type_of head)
          (* Names need only be distinct within this schema and absent from
             the source.  Restarting gives identical operator/literal/alias
             shapes identical templates, independent of their operands. *)
          val _ = serial := 0
          val substitutions = ref ([] : (term * term) list)
          fun abstract argument =
            if literal argument then argument
            else
              case List.find
                  (fn (actual, _) => Portable.pointer_eq (argument, actual))
                  (!substitutions) of
                SOME (_, variable) => variable
              | NONE =>
                  let val variable = fresh (Term.type_of argument)
                  in
                    substitutions := (argument, variable) :: !substitutions;
                    variable
                  end
          val schematic = rebuild
            (Term.list_mk_comb (head, List.map abstract arguments))
          val _ = SmtResource.check_nodes "word-graph-schema"
            SmtResource.term_nodes_up_to term_maximum schematic
        in
          (schematic, !substitutions)
        end

      (* These tables contain checked operator schemas, not facts about the
         caller's values.  Word simplification and bit projection have separate
         normal forms.  Cache saturation affects reuse only, never admission. *)
      fun schema_conversion cache conversion schematic =
        let
          val cache_laws = reusable () andalso
            (reuse orelse #local_law_reuse context)
          val cached = if cache_laws then
              schema_lookup context cache schematic
            else NONE
          val theorem = case cached of SOME (theorem, _) =>
              theorem
            | NONE =>
                let val theorem = Conv.QCONV conversion schematic
                    val _ = if List.null (Thm.hyp theorem) then () else
                      raise ERR "schema_conversion"
                        "operator schema has hypotheses"
                    val _ = Library.check_oracle_tags "SmtWordGraph"
                      "operator schema" theorem
                in theorem end
          val can_retain = reusable ()
          val theorem = SmtSkeletonProve.anchor_left schematic theorem
          val _ = if not can_retain orelse not cache_laws orelse
              Option.isSome cached orelse
              !(#schema_entries context) >= maximum orelse
              not (#cache_live_check context (Thm.concl theorem)) then ()
            else
              (cache := Redblackmap.insert (!cache, schematic, theorem);
               #schema_entries context := !(#schema_entries context) + 1)
        in theorem end

      fun instantiate_changed term schematic substitutions reduced =
        let
          val right = boolSyntax.rhs (Thm.concl reduced)
          val _ = SmtResource.check_nodes "word-graph-schema-output"
            SmtResource.term_nodes_up_to term_maximum right
        in
          if Term.aconv schematic right then (Thm.REFL term, false)
          else
            let
              val instantiated = Thm.INST
                (List.map (fn (actual, variable) =>
                  {redex = variable, residue = actual}) substitutions) reduced
              val result = SmtSkeletonProve.anchor_left term instantiated
            in (result, true) end
        end

      fun operator_conversion term =
        if not (full_words_operator term) then (Thm.REFL term, false)
        else
          let
            val (head, arguments) = boolSyntax.strip_comb term
            val (schematic, substitutions) = schematize head arguments I
            (* Word simplification alone can leave [word_bit n w] opaque
               when w is a variable.  Canonicalize its guarded projection
               as well, so it shares the same atom as an in-range FCP index.
               The guard is essential: an out-of-range word_bit is false,
               whereas a bare out-of-range FCP index is unspecified. *)
            val reduced =
              case Lib.total wordsSyntax.dest_word_bit schematic of
                SOME (index, word) =>
                  if numSyntax.is_numeral index then
                    (case bounded_word_width (Term.type_of word) of
                       Within width => simpLib.SIMP_CONV bossLib.std_ss
                         [wordsTheory.word_bit_def, fcpLib.DIMINDEX width]
                         schematic
                     | _ => schema_conversion (#word_schemas context)
                         word_conversion schematic)
                  else schema_conversion (#word_schemas context)
                    word_conversion schematic
              | NONE => schema_conversion (#word_schemas context)
                  word_conversion schematic
          in instantiate_changed term schematic substitutions reduced end
        handle Conv.UNCHANGED => (Thm.REFL term, false)

      (* NONE records exact reflexivity without allocating a kernel theorem.
         Realize it only at a changed congruence boundary, and share that
         theorem if another boundary needs the same physical source. *)
      val reflexive : thm SmtPointerTable.table = new_pointer_table ()
      fun proof term (SOME theorem) = theorem
        | proof term NONE =
            (case SmtPointerTable.lookup reflexive term of
               SOME theorem => theorem
             | NONE => let val theorem = Thm.REFL term
                       in SmtPointerTable.insert reflexive term theorem;
                          theorem end)
      fun right term NONE = term
        | right _ (SOME theorem) = boolSyntax.rhs (Thm.concl theorem)
      fun changed (theorem, true) = SOME theorem
        | changed (_, false) = NONE
      fun compose NONE second = second
        | compose first NONE = first
        | compose (SOME first) (SOME second) =
            SOME (Thm.TRANS first second)
      fun save_result cache term NONE = ()
        | save_result cache term (SOME theorem) =
            if reuse andalso reusable () then
              context_save context cache term (theorem, true)
            else ()

      val normalize_index = ref
        (SmtResource.new_bounded_term_index maximum)
      val normalize_cache = ref
        (Redblackmap.mkDict Int.compare :
          (int, thm option) Redblackmap.dict)
      val normalize_physical : thm option SmtPointerTable.table =
        new_pointer_table ()

      fun stopped term = case stop of
          NONE => false
        | SOME predicate => predicate term
      (* Lexical stops are occurrence-sensitive. Do not consult or populate
         structural memoization that could identify a stopped occurrence
         with an equal but non-stopped one. Physical memoization is local. *)
      fun normalization_id term =
        case stop of NONE => (!normalize_index) term | SOME _ => NONE

      fun cached_normalization term =
        let val _ = reusable () in
        case SmtPointerTable.lookup normalize_physical term of
          SOME result => SOME result
        | NONE =>
            (case Option.mapPartial
                (fn id => Redblackmap.peek (!normalize_cache, id))
                (normalization_id term) of
               NONE => if reuse andalso reusable () then
                   Option.map changed
                     (context_lookup context (#normalized context) term)
                 else NONE
             | SOME result => SOME (Option.map
                 (SmtSkeletonProve.anchor_left term) result))
        end

      fun external_conversion source =
        if Portable.pointer_eq (node_conversion, unchanged_node) orelse
            (Portable.pointer_eq (node_conversion,reflexive_node) andalso
             not (boolSyntax.is_eq source)) then
          (reusable (); NONE)
        else let
          val _ = if protect_callbacks andalso not
              (Portable.pointer_eq (node_conversion,unchanged_node)) then
              admit_callback_template type_admission source else ()
          val result = SOME (node_conversion source)
            handle Conv.UNCHANGED => NONE
          val _ = reusable ()
        in case result of NONE => NONE
         | SOME theorem =>
            let
              val _ = if List.null (Thm.hyp theorem) then () else
                raise ERR "external_conversion"
                  "operator schema has hypotheses"
              val _ = Library.check_oracle_tags "SmtWordGraph"
                "node schema" theorem
              val theorem = SmtSkeletonProve.anchor_left source theorem
              val right = boolSyntax.rhs (Thm.concl theorem)
            in if Term.aconv source right then NONE else SOME theorem end
        end

      fun normalize_source term =
        if stopped term then NONE
        else case cached_normalization term of
          SOME result => result
        | NONE =>
            let
              val pre = external_conversion term
              val result =
                case pre of SOME theorem =>
                  let
                    (* A projection callback gets first refusal so it can
                       consume one field without normalizing the complete
                       tuple producer. *)
                    val tail = normalize_source (right term pre)
                  in compose pre tail end
                | NONE =>
                  let
                    val children =
                      if Term.is_comb term andalso not (literal term) then
                        let
                          val (operator, operand) = Term.dest_comb term
                          val operator_result = normalize_source operator
                          val operand_result = normalize_source operand
                        in
                          if isSome operator_result orelse
                              isSome operand_result then
                            SOME (SmtSkeletonProve.anchor_left term
                              (Thm.MK_COMB
                                (proof operator operator_result,
                                 proof operand operand_result)))
                          else NONE
                        end
                      else if Term.is_abs term then
                        let
                          val (binder, body) = Term.dest_abs term
                          val body_result = normalize_source body
                        in
                          case body_result of NONE => NONE
                          | SOME theorem =>
                            let
                              val _ = SmtResource.check_nodes
                                "word-graph-binder-body"
                                SmtResource.term_nodes_up_to term_maximum body
                              val _ = SmtResource.check_nodes
                                "word-graph-binder-result"
                                SmtResource.term_nodes_up_to term_maximum
                                (right body body_result)
                            in SOME (SmtSkeletonProve.anchor_left term
                                 (Thm.ABS binder theorem)) end
                        end
                      else NONE
                    val residue = right term children
                    val external = external_conversion residue
                    val first = case external of SOME _ => external
                      | NONE => if full_words_operator residue then
                          changed (operator_conversion residue) else NONE
                    val tail = case external of NONE => NONE
                      | SOME _ => normalize_source (right residue external)
                  in compose children (compose first tail) end
              val _ = reusable ()
              val _ = case normalization_id term of NONE => ()
                | SOME id => normalize_cache :=
                    Redblackmap.insert (!normalize_cache, id, result)
              val _ = SmtPointerTable.insert normalize_physical term result
              val _ = save_result (#normalized context) term result
            in result end

      fun projection_closed schematic theorem =
        let
          val _ = SmtResource.check_nodes "word-graph-schema-output"
            SmtResource.term_nodes_up_to term_maximum
            (boolSyntax.rhs (Thm.concl theorem))
          val allowed = Term.free_vars schematic
          (* A scan may cover one bit even when the input circuit is large. *)
          val seen = SmtPointerTable.new
            {hint = SmtResource.pointer_code, initial = 17,
             plateau = bucket_count}
          fun visit term =
            if not (SmtPointerTable.mark seen term) then true
            else let
              val locally_closed =
                if word_relation term then false
                else if is_word_projection term then
                  let val word = Lib.fst (wordsSyntax.dest_index term)
                  in
                    if Term.is_var word andalso
                       List.exists (fn variable =>
                         Term.aconv variable word) allowed orelse
                      wordsSyntax.is_word_literal word then true
                    else false
                  end
                else true
            in
              locally_closed andalso
              List.all visit (SmtResource.term_children term)
            end
        in visit (boolSyntax.rhs (Thm.concl theorem)) end

      fun relation_conversion term =
        if not (word_relation term) then (Thm.REFL term, false)
        else
          let
            val (head, arguments) = boolSyntax.strip_comb term
            val (schematic, substitutions) = schematize head arguments I
            val reduced = schema_conversion (#bit_schemas context)
              bit_conversion schematic
            val changed = not (Term.aconv schematic
              (boolSyntax.rhs (Thm.concl reduced)))
          in
            if not changed then (Thm.REFL term, false)
            else
              if projection_closed schematic reduced then
                instantiate_changed term schematic substitutions reduced
              else (Thm.REFL term, false)
          end
        handle Conv.UNCHANGED => (Thm.REFL term, false)

      val ripple_schemas = ref (Redblackmap.mkDict Term.compare)

      fun listed_projection word index width =
        let
          val (bits, dimension) = bitstringSyntax.dest_v2w word
          val length_thm =
            case Lib.total listLib.LENGTH_CONV (listSyntax.mk_length bits) of
              SOME theorem => theorem
            | NONE => raise Conv.UNCHANGED
          val _ = if numSyntax.dest_numeral
              (boolSyntax.rhs (Thm.concl length_thm)) = width
            then () else raise Conv.UNCHANGED
          val law = Thm.INST_TYPE [Type.alpha |-> dimension]
            HolSmtTheory.LISTED_WORD_INDEX
          val instance = Drule.SPECL [index, bits] law
          val guard = boolSyntax.lhand (Thm.concl instance)
          val length_conv = Conv.REWR_CONV length_thm
          val side = Conv.THENC
            (Conv.LAND_CONV (Conv.LAND_CONV length_conv),
             computeLib.EVAL_CONV) guard
          val index_conv = Conv.THENC
            (Conv.LAND_CONV (Conv.LAND_CONV length_conv),
             numLib.REDUCE_CONV)
        in
          Conv.CONV_RULE (Conv.RAND_CONV (Conv.THENC
            (Conv.LAND_CONV index_conv, listLib.EL_CONV)))
            (Thm.MP instance (Drule.EQT_ELIM side))
        end

      fun projection_conversion term word index numeric_index =
          case bounded_word_width (Term.type_of word) of
            UnknownDimension => (Thm.REFL term, false)
          | TooLarge => SmtResource.node_limit
              "word-graph-width" (SmtResource.scaled maximum)
          | Within width =>
              if not (Arbnum.< (numeric_index, width)) then
                (Thm.REFL term, false)
              else if bitstringSyntax.is_v2w word then
                (listed_projection word index width, true)
              else
                let val (head, arguments) = boolSyntax.strip_comb word
                in
                  if not (full_projection_operator word) then
                    (Thm.REFL term, false)
                  else
                    let
                      val (schematic, substitutions) = schematize
                        head arguments
                        (fn schematic_word =>
                          wordsSyntax.mk_index (schematic_word, index))
                      val ripple = share_ripple andalso
                        wordsSyntax.is_word_add word
                      fun bit term = Conv.THENC
                        (simpLib.SIMP_CONV (simpLib.++
                          (bossLib.std_ss, fcpLib.FCP_ss))
                          [add_to_bsum, fcpLib.DIMINDEX width],
                         bsum_conv) term
                      val reduced =
                        if not ripple then schema_conversion
                          (#bit_schemas context) bit_conversion schematic
                        else case Redblackmap.peek
                          (!ripple_schemas, schematic) of
                          SOME theorem => theorem
                        | NONE =>
                            let val theorem = bit schematic
                            in
                              ripple_schemas := Redblackmap.insert
                                (!ripple_schemas, schematic, theorem);
                              theorem
                            end
                      val changed = not (Term.aconv schematic
                        (boolSyntax.rhs (Thm.concl reduced)))
                    in
                      if not changed then (Thm.REFL term, false)
                      else
                        if ripple orelse projection_closed schematic reduced
                        then
                          instantiate_changed term schematic substitutions
                            reduced
                        else (Thm.REFL term, false)
                    end
                end
        handle Conv.UNCHANGED => (Thm.REFL term, false)

      val expand_cache : (thm option * int) SmtPointerTable.table =
        new_pointer_table ()
      val bit_cache = ref
        (Redblackmap.mkDict (pair_compare (Int.compare, Arbnum.compare)))

      val carry_cache = ref (Redblackmap.mkDict
        (pair_compare (pair_compare (Int.compare, Int.compare),
          Arbnum.compare)))

      fun new_expansion_keys () :
          {peek : int -> (thm option * int) option,
           insert : int * (thm option * int) -> unit} =
        SmtResource.new_key_map Int.compare Word.fromInt

      (* Generated Boolean syntax contains many copies of the same operator
         applications. Key the FP expansion by exact typed child identities.
         A physical routing miss only recomputes a structural identity.
         Lexical source stops still need occurrence-local expansion. *)
      val shared_expansions =
        if share_ripple andalso not (Option.isSome stop) then
          SOME (new_pointer_table (), ref (new_expansion_keys ()))
        else NONE

      fun source_id routing term =
        if Term.is_comb term then
          SmtPointerTable.remember routing
            (fn source =>
              let
                val (operator,operand) = Term.dest_comb source
                val tyid = #identity (type_info (Term.type_of source))
                val key = ApplicationKey
                  (source_id routing operator,source_id routing operand,tyid)
              in #1 (intern_node key source) end) term
        else if Term.is_const term then
          typed_constant_id term (#identity (type_info (Term.type_of term)))
        else node_id term

      fun projection term =
        if is_word_projection term then
          let val (word, index) = wordsSyntax.dest_index term in
            if numSyntax.is_numeral index then
              SOME (word, index, numSyntax.dest_numeral index)
            else NONE
          end
        else NONE

      (* The streams in an addition carry are the index functions of its two
         original word operands. Reuse an expanded prefix across projected
         sums before rebuilding any of its Boolean gates. *)
      fun carry term =
        if not share_ripple orelse Term.type_of term <> Type.bool orelse
           not (Term.is_comb term) orelse
           not (Term.same_const (Term.rand term) boolSyntax.F)
        then NONE
        else
          case boolSyntax.strip_comb term of
            (head, [index, left, right, _]) =>
              if Term.is_const head andalso Term.same_const head carry_head
                 andalso numSyntax.is_numeral index andalso
                 Term.is_comb left andalso Term.is_comb right andalso
                 Term.same_const (Term.rator left) wordsSyntax.fcp_index_tm
                 andalso
                 Term.same_const (Term.rator right) wordsSyntax.fcp_index_tm
              then SOME (node_id (Term.rand left), node_id (Term.rand right),
                         numSyntax.dest_numeral index)
              else NONE
          | _ => NONE

      fun carry_conversion term index =
        if index = Arbnum.zero then carry_zero_conv term
        else
          let
            val previous = numSyntax.mk_numeral (Arbnum.less1 index)
            val index_eq = Thm.SYM
              (numLib.REDUCE_CONV (numSyntax.mk_suc previous))
            val expose_index = Conv.RATOR_CONV (Conv.RATOR_CONV
              (Conv.RATOR_CONV (Conv.RAND_CONV (fn _ => index_eq))))
          in Conv.THENC (expose_index, carry_suc_conv) term end

      fun cached_expansion term cache key compute =
        case Redblackmap.peek (!cache, key) of
          SOME (result, identity) =>
            (Option.map (SmtSkeletonProve.anchor_left term) result, identity)
        | NONE =>
            let val result = compute ()
            in cache := Redblackmap.insert (!cache,key,result);
               result end

      fun expand_conversion term NONE = expand_children term
        | expand_conversion _ (SOME conversion) = after_conversion conversion

      and after_conversion conversion =
        let
          val (tail,identity) = expand (boolSyntax.rhs (Thm.concl conversion))
        in (compose (SOME conversion) tail, identity) end

      and expand_children term =
        if Term.is_comb term andalso not (literal term) then
          let
            val (operator, operand) = Term.dest_comb term
            val (operator_result, operator_id) = expand operator
            val (operand_result, operand_id) = expand operand
          in
            if isSome operator_result orelse isSome operand_result then
              let
                val rebuilt = SmtSkeletonProve.anchor_left term
                  (Thm.MK_COMB
                    (proof operator operator_result,
                     proof operand operand_result))
                val tyid = #identity (type_info (Term.type_of term))
                val (canonical, identity) = canonicalize_key
                  (ApplicationKey (operator_id, operand_id, tyid))
                  rebuilt
              in (SOME canonical, identity) end
            else (NONE, node_id term)
          end
        else if Term.is_abs term then
          let
            val (binder, body) = Term.dest_abs term
            val (body_result, body_id) = expand body
          in
            case body_result of NONE => (NONE, node_id term)
            | SOME theorem =>
                let
                  val _ = SmtResource.check_nodes "word-graph-binder-body"
                    SmtResource.term_nodes_up_to term_maximum body
                  val _ = SmtResource.check_nodes
                    "word-graph-binder-result"
                    SmtResource.term_nodes_up_to term_maximum
                    (right body body_result)
                  val rebuilt = SmtSkeletonProve.anchor_left term
                    (Thm.ABS binder theorem)
                  val tyid = #identity (type_info (Term.type_of term))
                  val (canonical, identity) = canonicalize_key
                    (AbstractionKey (node_id binder, body_id, tyid))
                    rebuilt
                in (SOME canonical, identity) end
          end
        else (NONE, node_id term)

      and expand_relation term =
        expand_conversion term (if word_relation term then
          changed (relation_conversion term) else NONE)

      and expand_general term compute =
        case shared_expansions of
          SOME (routing,proofs) =>
            let val key = source_id routing term in
              case #peek (!proofs) key of
                SOME (result,identity) =>
                  (Option.map (SmtSkeletonProve.anchor_left term) result,
                   identity)
              | NONE =>
                  let val result = compute ()
                  in #insert (!proofs) (key,result); result end
            end
        | NONE => expand_physical term compute

      and expand_physical term compute =
        case SmtPointerTable.probe expand_cache term of
          SmtPointerTable.Bound result => result
        | SmtPointerTable.Unbound place =>
            let
              val result =
                case if reuse andalso reusable () then
                    context_lookup context (#expanded context) term
                  else NONE of
                  SOME (theorem, _) =>
                    (SOME theorem,
                     node_id (boolSyntax.rhs (Thm.concl theorem)))
                | NONE =>
                    let
                      val result as (equality, _) = compute ()
                      val _ = save_result (#expanded context) term equality
                    in result end
              val _ = SmtPointerTable.settle expand_cache place term result
            in result end

      and expand_projection term (word,index,numeric_index) =
        cached_expansion term bit_cache (node_id word,numeric_index)
          (fn () => expand_conversion term (changed
            (projection_conversion term word index numeric_index)))

      and expand term =
        if stopped term then (NONE, node_id term)
        else
          let val _ = reusable () in
            if share_ripple then
              (* Generated bit and carry occurrences need only the operand
                 identities and index. Do not retain duplicate physical
                 applications in the general expansion table. *)
              case projection term of
                SOME parts => expand_projection term parts
              | NONE =>
                  (case carry term of
                     SOME (left,right,index) =>
                       cached_expansion term carry_cache ((left,right),index)
                         (fn () => after_conversion
                           (carry_conversion term index))
                   | NONE => expand_general term
                       (fn () => expand_relation term))
            else
              expand_general term (fn () =>
                case projection term of
                  SOME parts => expand_projection term parts
                | NONE => expand_relation term)
          end

      val _ = reset_local := (fn () =>
        (normalize_index := SmtResource.new_bounded_term_index maximum;
         normalize_cache := Redblackmap.mkDict Int.compare;
         SmtPointerTable.clear reflexive;
         SmtPointerTable.clear normalize_physical;
         SmtPointerTable.clear expand_cache;
         Option.app (fn (routing,proofs) =>
           (SmtPointerTable.clear routing; proofs := new_expansion_keys ()))
           shared_expansions;
         ripple_schemas := Redblackmap.mkDict Term.compare;
         bit_cache := Redblackmap.mkDict
           (pair_compare (Int.compare, Arbnum.compare));
         carry_cache := Redblackmap.mkDict (pair_compare
           (pair_compare (Int.compare, Int.compare), Arbnum.compare))))

      val normalized = normalize_source root
      val normalized_right = right root normalized
      val (expanded, _) = expand normalized_right
      val combined = compose normalized expanded
      val combined = case combined of SOME theorem => theorem
        | NONE => raise Conv.UNCHANGED
      val theorem = SmtSkeletonProve.anchor_left root
        combined
    in
      theorem
    end

  (* Existing consumers have no lexical stops and retain their cache and
     callback policy verbatim. *)
  val normalize_template_using_in =
    normalize_template_stopping_using_in NONE false

  structure G = SmtReplayGraph

  fun import_scaled steer graph scope term =
    let val limit = SmtResource.scaled maximum in
      if not steer then G.import graph scope limit term
      else case G.try_import graph scope limit term of
        SOME source => source
      | NONE =>
          (SmtResource.growing_limit_reached limit;
           SmtResource.budget_breached ();
           SmtResource.refuse_limit "word-graph-import"
             "application import DAG budget exhausted")
    end

  structure C = SmtReplayCanonGraph
  structure P = SmtReplayProof

  (* A completed word schema keeps uninterpreted operands opaque, even
     when one occurrence is nearer its root than another. In particular
     never expose an arbitrary UF spine merely to prove x + 0 = x. *)
  fun typed_frontier graph hole depth node =
    let
      val term = G.representative graph node
      fun spine node args = case G.view graph node of
          G.Application (f,x) => spine f (x::args)
        | _ => (node,args)
    in
      if Term.is_const term orelse numSyntax.is_numeral term orelse
          wordsSyntax.is_word_literal term then term
      else if depth < 0 then hole node
      else case G.view graph node of G.Application _ =>
        let
          val (head,args) = spine node []
          val operator = G.representative graph head
          val known = Term.is_const operator andalso
            List.exists (fn thy => #Thy (Term.dest_thy_const operator)=thy)
              ["words","bool","min","fcp","bitstring","pair",
               "arithmetic","num"]
        in if known then Term.list_mk_comb
          (operator,List.map (typed_frontier graph hole (depth-1)) args)
          else hole node end
      | _ => hole node
    end

  (* Keep the existing operator prover/cache, but run it on typed named
     frontiers. Successful proofs become graph recipes, not instantiated
     facts about actual operands. Revisit discovers generated projections
     and their successful dependencies BEFORE the one final freeze. *)
  fun discover_using_in canonical_frontiers (context : context) reuse
      admission conversions record graph scope source =
    let
      val _ = #prepare_budget context ()
      val _ = #refresh_caches context ()
      val limit = SmtResource.max_bv_replay_term_nodes
      val effective_limit = SmtResource.scaled limit
      fun realize_local schema =
        case C.realize_typed_root_schema_using
            (fn () => SmtResource.growing_limit_reached effective_limit)
            graph effective_limit schema of
          SOME proof => proof
        | NONE => raise ERR "realize_local" "local Type frontier"
      val retain_scalars = Option.isSome record
      val cache_frontiers = canonical_frontiers orelse retain_scalars
      fun save item = case record of NONE => () | SOME record => record item
      (* Built-in graph adapters reuse checked frontier programs across
         calls in this context. Retained/custom adapters keep local tables.
         Persistent programs share the original schema entry allowance.
         Custom graph callbacks keep their occurrence-sensitive fresh holes.
         Canonical holes below preserve operand alias shape and all literal
         data. Signature changes discard both positive and declined hints. *)
      val frontier_programs = if canonical_frontiers then
          #frontier_programs context
        else ref (Redblackmap.mkDict Term.compare)
      val frontier_callbacks = ref (Redblackmap.mkDict Term.compare)
      val frontier_entries = if canonical_frontiers then
          #local_schema_entries context else ref 0
      val frontier_generation = ref (!(#cache_generation context))
      val frontier_signature = ref (SmtSkeletonProve.cache_signature ())
      fun refresh_frontiers () =
        (#refresh_caches context ();
         if !frontier_generation = !(#cache_generation context) andalso
             SmtSkeletonProve.cache_signature_matches (!frontier_signature)
         then () else
           (frontier_programs := Redblackmap.mkDict Term.compare;
            frontier_callbacks := Redblackmap.mkDict Term.compare;
            if canonical_frontiers then () else frontier_entries := 0;
            frontier_generation := !(#cache_generation context);
            frontier_signature := SmtSkeletonProve.cache_signature ()))
      (* Dictionary keys are optional small data. Do not compare a large
         Type before the ordinary producer's own admission boundary. *)
      fun cacheable_frontier template =
        let fun small_type ty =
              let val remaining = ref 64
                  fun visit ty = if !remaining=0 then false else
                    (remaining := !remaining-1;
                     Type.is_vartype ty orelse
                       List.all visit (#Args (Type.dest_thy_type ty)))
              in visit ty end
            fun small_term term = small_type (Term.type_of term) andalso
              not (Term.is_abs term) andalso
              List.all small_term (SmtResource.term_children term)
        in Option.isSome (SmtReplayImport.bounded_raw_size maximum template)
          andalso small_term template end
      fun frontier_cached on_hit admissible table conversion template =
        if not cache_frontiers orelse
            (canonical_frontiers andalso not (cacheable_frontier template))
          then conversion template else
        let
          val _ = refresh_frontiers ()
          fun result NONE = raise Conv.UNCHANGED
            | result (SOME value) = value
        in case Redblackmap.peek (!table,template) of
            SOME saved => (Option.app on_hit saved; result saved)
          | NONE =>
              let
                val generation = !(#cache_generation context)
                val signature_witness = SmtSkeletonProve.cache_signature ()
                val saved = SOME (conversion template)
                  handle Conv.UNCHANGED => NONE
                val _ = refresh_frontiers ()
                val _ = if generation = !(#cache_generation context) andalso
                    SmtSkeletonProve.cache_signature_matches
                      signature_witness andalso
                    !frontier_entries < maximum andalso
                    (not canonical_frontiers orelse
                     (case saved of NONE => true
                      | SOME value => admissible value)) then
                    (table := Redblackmap.insert (!table,template,saved);
                     frontier_entries := !frontier_entries+1)
                  else ()
              in result saved end
        end
      fun frontier_hole holes node =
        if not cache_frontiers then Term.genvar (G.type_of graph node)
        else Term.mk_var
          ("word_graph_frontier_" ^
             Int.toString (Redblackmap.numItems (!holes)),
           G.type_of graph node)
      val node_callback = #node_conversion conversions admission
      fun spine node args = case G.view graph node of
          G.Application (operator,argument) => spine operator (argument::args)
        | _ => (node,args)
      fun is_literal node =
        let val term = G.representative graph node
        in Term.is_const term orelse numSyntax.is_numeral term orelse
          wordsSyntax.is_word_literal term orelse
          (* The retained adapter must not replace a closed DIMINDEX count
             by a free schema hole. Keep only prospectively bounded scalar
             data; the existing callback Type admission precedes native FV. *)
          retain_scalars andalso Term.type_of term = numSyntax.num andalso
          Option.isSome (SmtReplayImport.bounded_raw_size 32 term) andalso
          (admit_callback_template admission term;
           List.null (Term.free_vars term)) end
      (* The built-in proof callback only changes an equality. Fixed
         Boolean connectives and atomic nodes also have no word/projection
         conversion. Certify those misses before allocating a schematic
         frontier; custom callback routes retain their original visits. *)
      val equality_id = #Name (Term.dest_thy_constid boolSyntax.equality)
      val boolean_ids = List.map (fn term =>
          #Name (Term.dest_thy_constid term))
        [Term.rator (boolSyntax.mk_neg boolSyntax.T),
         Term.rator (Term.rator (boolSyntax.mk_conj (boolSyntax.T,boolSyntax.T))),
         Term.rator (Term.rator (boolSyntax.mk_disj (boolSyntax.T,boolSyntax.T))),
         Term.rator (Term.rator (boolSyntax.mk_imp (boolSyntax.T,boolSyntax.T)))]
      fun equality_node node = case G.view graph node of
          G.Application (partial,_) =>
            (case G.view graph partial of G.Application (head,_) =>
               (case G.view graph head of G.Constant id =>
                  KernelSig.id_compare (id,equality_id)=EQUAL | _ => false)
             | _ => false)
        | _ => false
      fun fixed_boolean_node node =
        let
          fun head 0 _ = NONE
            | head fuel node = case G.view graph node of
                G.Constant id => SOME id
              | G.Application (operator,_) => head (fuel-1) operator
              | _ => NONE
        in case G.view graph node of
            G.Variable _ => true | G.Constant _ => true
          | _ => case head 3 node of NONE => false
            | SOME id => List.exists (fn expected =>
                KernelSig.id_compare (id,expected)=EQUAL) boolean_ids
        end
      fun propose node =
        if canonical_frontiers andalso fixed_boolean_node node then NONE
        else let
          val holes = ref (Redblackmap.mkDict Int.compare)
          fun hole node =
            case Redblackmap.peek (!holes,G.node_id node) of
              SOME (_,term) => term
            | NONE =>
                let val term = frontier_hole holes node
                in holes := Redblackmap.insert
                  (!holes,G.node_id node,(node,term)); term end
          (* Whole operator spines and literals are small. One further
             operator layer exposes a word beneath FCP/word_bit and the
             tuple selectors used by replay's projection callbacks. Equal
             operands retain one typed hole, irrespective of occurrence. *)
          fun listed node =
            case G.view graph node of
              G.Application (partial, tail) =>
                (case G.view graph partial of
                   G.Application (cons, bit) =>
                     let val operator = G.representative graph cons
                     in
                       if Term.same_const operator listSyntax.cons_tm then
                         Term.list_mk_comb (operator, [hole bit, listed tail])
                       else hole node
                     end
                 | _ => hole node)
            | G.Constant _ => G.representative graph node
            | _ => hole node
          fun frontier depth node =
            if is_literal node then G.representative graph node
            else if depth < 0 then hole node
            else case G.view graph node of
                G.Application _ =>
                  let val (head,args) = spine node []
                      val operator = case G.view graph head of
                          G.Constant _ => G.representative graph head
                        | _ => hole head
                      val operands =
                        if depth = 0 andalso
                           Term.same_const operator bitstringSyntax.v2w_tm
                        then List.map listed args
                        else List.map (frontier (depth-1)) args
                  in Term.list_mk_comb (operator, operands) end
              | _ => hole node
          val shallow = frontier 0 node
          val projection = wordsSyntax.is_index shallow
          val template = if projection then frontier 1 node else shallow
          val {word_conversion,bit_conversion,node_conversion,
               callback_failed} = conversions
          (* The word child was normalized by graph postorder already.
             Projection discovery must not repeat that primitive call. *)
          val local_conversions =
            {callback_failed=callback_failed,
             word_conversion=if projection then
               (fn _ => raise Conv.UNCHANGED) else word_conversion,
             bit_conversion=bit_conversion,node_conversion=node_conversion}
          val _ = if retain_scalars then
              admit_callback_template admission template else ()
          (* A persistent program replays its Type requests into this
             call's cumulative admission, including unchanged programs. *)
          fun replay (_,requests) = List.app
            (fn (kind,ty) =>
              let
                fun request code = case code of
                    0 => ignore (#type_info admission ty)
                  | 1 => #check_primitive_type admission ty
                  | _ => ignore (#bounded_word_width admission ty)
              in
                if kind<3 then request kind
                else (request (kind-3) handle Conv.UNCHANGED => ())
              end) requests
          fun make template =
            let
              val requests = ref []
              fun record kind action ty =
                let
                  val outcome = Exn.capture action ty
                  (* Primitive admission may decline inside a successful
                     normalization. Repeat that request and its local catch. *)
                  val code = case outcome of
                      Exn.Exn Conv.UNCHANGED => kind+3 | _ => kind
                  val _ = if List.exists (fn (old,prior) => old=code andalso
                      Portable.pointer_eq (prior,ty)) (!requests) then ()
                    else requests := (code,ty) :: !requests
                in Exn.release outcome end
              val tracked =
                {type_info=record 0 (#type_info admission),
                 check_primitive_type=record 1
                   (#check_primitive_type admission),
                 bounded_word_width=record 2
                   (#bounded_word_width admission)}
              val result = SOME (normalize_template_using_in context reuse
                (if canonical_frontiers then tracked else admission) true
                local_conversions template)
                handle Conv.UNCHANGED => NONE
            in (result,List.rev (!requests)) end
          fun bounded (result,requests) =
            length requests <= maximum andalso
            List.all (fn (_,ty) => cacheable_frontier
              (Term.mk_var ("word_graph_admitted_type",ty))) requests andalso
            (case result of NONE => true | SOME theorem =>
              cacheable_frontier (Thm.concl theorem))
          val outcome = Exn.capture (fn () =>
            case frontier_cached replay bounded frontier_programs make
                template of
              (NONE,_) => raise Conv.UNCHANGED
            | (SOME result,_) => result) ()
        in case outcome of
            Exn.Exn Conv.UNCHANGED => NONE
          | Exn.Exn exn => raise exn
          | Exn.Res theorem =>
              let
                val pairs = List.map #2 (Redblackmap.listItems (!holes))
                val schema = C.checked_graph_schema graph scope
                  {theorem=theorem,holes=List.map #2 pairs,
                   operands=List.map #1 pairs,template_limit=limit}
                val _ = if C.graph_schema_source schema = node then () else
                  raise ERR "discover" "wrong operator schema endpoint"
                val _ = save (false,node,C.graph_schema_result schema,
                  fn () => realize_local (C.graph_schema_leaf graph scope schema))
              in SOME schema end
        end
      fun pre_propose node =
        if Portable.pointer_eq (node_callback,unchanged_node) orelse
            (canonical_frontiers andalso not (equality_node node))
        then NONE else let
          val holes = ref (Redblackmap.mkDict Int.compare)
          fun hole node = case Redblackmap.peek (!holes,G.node_id node) of
              SOME (_,term) => term
            | NONE =>
                let val term = frontier_hole holes node
                in holes := Redblackmap.insert
                  (!holes,G.node_id node,(node,term)); term end
          fun prefix depth node =
            if is_literal node then G.representative graph node
            else if depth < 0 then hole node
            else case G.view graph node of G.Application _ =>
              let
                val (head,args) = spine node []
                val operator = case G.view graph head of
                    G.Constant _ => G.representative graph head
                  | _ => hole head
                val selector = if Term.is_const operator then
                    let val {Thy,Name,...} = Term.dest_thy_const operator
                    in Thy="pair" andalso (Name="FST" orelse Name="SND") end
                  else false
                val tuple = Term.is_const operator andalso
                  let val {Thy,Name,...} = Term.dest_thy_const operator
                  in Thy="pair" andalso Name="," end
                val next = if selector then Int.max (1,depth-1)
                  else if tuple then ~1 else depth-1
              in Term.list_mk_comb (operator,List.map (prefix next) args) end
              | _ => hole node
          val shallow = prefix 0 node
          val template = if wordsSyntax.is_index shallow then prefix 1 node
            else shallow
          val _ = admit_callback_template admission template
          val theorem = frontier_cached (fn _ => ())
            (cacheable_frontier o Thm.concl) frontier_callbacks
            node_callback template
          val pairs = List.map #2 (Redblackmap.listItems (!holes))
          val schema = C.checked_graph_schema graph scope
            {theorem=theorem,holes=List.map #2 pairs,
             operands=List.map #1 pairs,template_limit=limit}
          val _ = if C.graph_schema_source schema=node then () else
            raise ERR "discover" "wrong projection schema endpoint"
        in if C.graph_schema_source schema=C.graph_schema_result schema then
            NONE else
              (save (true,node,C.graph_schema_result schema,
                 fn () => realize_local (C.graph_schema_leaf graph scope schema));
               SOME schema) end
        handle Conv.UNCHANGED => NONE

      (* Binders are completed bounded local proofs, never schema templates.
         Close their local word normalization before the native ABS; both
         fully realized operands are admitted at the old binder boundary. *)
      fun local_conversion node =
        case G.view graph node of G.OpaqueRetained =>
          let val term = G.representative graph node
          in if not (Term.is_abs term) then NONE else
            let
              val _ = SmtResource.term_children term
              val (binder,body) = Term.dest_abs term
              val proof = normalize_using_in context reuse admission
                conversions body
              val _ = SmtResource.check_nodes "word-graph-binder-body"
                SmtResource.term_nodes_up_to term_maximum body
              val _ = SmtResource.check_nodes "word-graph-binder-result"
                SmtResource.term_nodes_up_to term_maximum
                (boolSyntax.rhs (Thm.concl proof))
              val theorem = SmtSkeletonProve.nodewise_exact_left term
                (Thm.ABS binder proof)
              val target = boolSyntax.rhs (Thm.concl theorem)
              val binder_limit = effective_limit
              val target_node =
                #node (G.import graph scope binder_limit target)
              val theorem = SmtSkeletonProve.exact_equality term
                (G.representative graph target_node) theorem
              val source_view =
                G.record_opened_view graph scope binder_limit node
              val target_view =
                G.record_opened_view graph scope binder_limit target_node
              val converted = P.record_typed_conversion graph scope
                {source=node,source_view=source_view,target=target_node,
                 target_view=target_view,theorem=theorem,
                 template_limit=binder_limit}
              val _ = save (false,node,target_node,fn () => theorem)
            in SOME converted end
            handle Conv.UNCHANGED => NONE
          end
        | _ => NONE
      val plan = C.graph_conversion_with_schema_leaves graph scope
        {propose=propose,pre_propose=pre_propose,
         local_conversion=local_conversion} source
      val _ = #refresh_caches context ()
    in plan end

  and normalize_using_in context reuse admission conversions root =
    let
      val _ = SmtResource.check_nodes "word-graph-input"
        SmtResource.dag_nodes_up_to maximum root
      val graph = G.new ()
      val scope = G.root_scope graph
      val source = import_scaled false graph scope root
      fun completed_frontier () =
        let
          val holes = ref (Redblackmap.mkDict Int.compare)
          fun hole node = case Redblackmap.peek (!holes,G.node_id node) of
              SOME (_,term) => term
            | NONE =>
                let val term = Term.genvar (G.type_of graph node)
                in holes := Redblackmap.insert
                  (!holes,G.node_id node,(node,term)); term end
          val template = typed_frontier graph hole 1 (#node source)
          val pairs = List.map #2 (Redblackmap.listItems (!holes))
          fun atom (node,_) = case G.view graph node of
              G.Variable _ => true | G.Constant _ => true | _ => false
        in if not (List.all atom pairs) orelse not (Option.isSome
            (SmtReplayImport.bounded_raw_size
              SmtResource.max_bv_replay_term_nodes template)) then NONE else
          let
            (* Optional completed schemas cannot spend the mandatory
               discovery's Type budget before first-refusal pruning. *)
            val theorem = normalize_template_using_in context reuse
              (new_type_admission ()) true conversions template
            val schema = C.checked_graph_schema graph scope
              {theorem=theorem,holes=List.map #2 pairs,
               operands=List.map #1 pairs,
               template_limit=SmtResource.max_bv_replay_term_nodes}
            val _ = if C.graph_schema_source schema= #node source then () else
              raise ERR "normalize" "wrong completed word schema endpoint"
          in SOME (C.graph_schema_leaf graph scope schema) end
        end
      fun optional_frontier () =
        completed_frontier ()
        handle Feedback.HOL_ERR error =>
          if SmtResource.is_limit error andalso
             not (!(#callback_failed conversions)) then NONE
          else raise Feedback.HOL_ERR error
      val (attempt,breached) = SmtResource.track_step_breach_with false
        (Exn.capture optional_frontier) ()
      val ready = case attempt of
          Exn.Res result => result
        | Exn.Exn error =>
            (if breached then SmtResource.step_breached () else ();
             raise error)
      val plan = case ready of SOME ready => ready
        | NONE => discover_using_in false context reuse admission conversions
            NONE graph scope (#node source)
      val _ = if C.graph_source plan <> C.graph_result plan then ()
        else raise Conv.UNCHANGED
      val theorem = case C.realize_typed_root_schema graph
          SmtResource.max_bv_replay_term_nodes plan of SOME theorem => theorem
        | NONE =>
            let val block = P.prepare_needed_sources_with_conversions graph
              {scope=scope,roots=C.graph_roots plan,sources=[],
               conversions=C.graph_conversions plan,
               template_limit=SmtResource.scaled
                 SmtResource.max_bv_replay_term_nodes}
            in P.realize block (C.graph_equality plan)
              (C.graph_assemble_named graph block plan) end
      (* Retain exact unchanged source occurrences in the public normal
         form. This is a memoized syntax view, not an equality certificate;
         the checked nodewise anchor below still proves every incidence. *)
      val occurrences = ref (Redblackmap.mkDict Int.compare)
      fun occurrence node =
        case Redblackmap.peek (!occurrences,G.node_id node) of
          SOME term => term
        | NONE =>
            let val term = case G.source_anchor graph node of
                    SOME {original,...} => original
                  | NONE => (case G.view graph node of
                      G.Application (left,right) =>
                        Term.mk_comb (occurrence left,occurrence right)
                    | _ => G.representative graph node)
                val _ = occurrences := Redblackmap.insert
                  (!occurrences,G.node_id node,term)
            in term end
      val theorem = SmtSkeletonProve.exact_equality root
        (occurrence (C.graph_result plan)) theorem
    in theorem end

  (* Arithmetic normalization expands negated bitwise operations into adders.
     Keep their one-bit laws available until projection expansion instead. *)
  fun builtin_word_conversion term =
    let
      val (head, arguments) = boolSyntax.strip_comb term
      val negated_bitwise =
        case Lib.total Term.dest_thy_const head of
          SOME {Thy="words", Name, ...} =>
            List.exists (fn name => name = Name)
              ["word_1comp", "word_nand", "word_nor", "word_xnor"]
        | _ => false
    in
      if negated_bitwise andalso
         not (List.all wordsSyntax.is_word_literal arguments) then
        raise Conv.UNCHANGED
      else Library.replay_word_simp_conv term
    end

  val projection_simp = simpLib.SIMP_CONV
    (simpLib.++ (simpLib.++ (simpLib.++ (boolSimps.bool_ss, fcpLib.FCP_ss),
      wordsLib.SIZES_ss), numSimps.REDUCE_ss))
    [combinTheory.o_THM, fcpTheory.index_sum,
     wordsTheory.word_and_def, wordsTheory.word_or_def,
     Rewrite.REWRITE_RULE [blastTheory.xor_thm] wordsTheory.word_xor_def,
     wordsTheory.word_1comp_def, wordsTheory.word_nand_def,
     wordsTheory.word_nor_def, wordsTheory.word_xnor_def,
     wordsTheory.word_lsl_def,
     wordsTheory.word_lsr_def, wordsTheory.word_extract_def,
     wordsTheory.word_bits_def, wordsTheory.w2w,
     wordsTheory.word_concat_def, wordsTheory.word_join_index]

  fun literal_bit_conversion term =
    case Lib.total wordsSyntax.dest_index term of
      SOME (word, _) =>
        if wordsSyntax.is_word_literal word then wordsLib.WORD_EVAL_CONV term
        else raise Conv.UNCHANGED
    | NONE => raise Conv.UNCHANGED

  (* The bits of the result of these words operators are wired from, or
     combine pointwise, bits of the operands.  A projection of any other
     operator has its own copy of the circuit below that bit, such as a
     carry chain. *)
  fun direct_projection name arguments =
    List.exists (fn direct => direct = name)
      ["word_and", "word_or", "word_xor", "word_1comp",
       "word_nand", "word_nor", "word_xnor",
       "word_concat", "word_join", "w2w"]
    orelse
    (List.exists (fn shift => shift = name) ["word_lsl", "word_lsr"] andalso
     case arguments of [_, amount] => numSyntax.is_numeral amount
       | _ => false)
    orelse
    (List.exists (fn slice => slice = name)
       ["word_extract", "word_bits"] andalso
     case arguments of [high, low, _] =>
       numSyntax.is_numeral high andalso numSyntax.is_numeral low
     | _ => false)

  fun copies_circuits term =
    wordsSyntax.is_word_type (Term.type_of term) andalso
    Term.is_comb term andalso
    not (wordsSyntax.is_word_literal term) andalso
    let val (head, arguments) = boolSyntax.strip_comb term in
      case Lib.total Term.dest_thy_const head of
        SOME {Thy="words", Name, ...} =>
          not (direct_projection Name arguments)
      | _ => false
    end

  (* Blast's variable shift expansion needs at least two bits. *)
  val word1_shift_bit = Conv.FIRST_CONV (List.map Conv.REWR_CONV
    (HolSmtTheory.word1_shift_projections ::
     Drule.CONJUNCTS HolSmtTheory.word1_right_shift_projections))

  (* Project these operators before expanding a whole word into bits. *)
  fun builtin_bit_conversion term =
    let
      val direct =
        case Lib.total wordsSyntax.dest_index term of
          NONE => false
        | SOME (word, _) =>
            let val (head, arguments) = boolSyntax.strip_comb word in
              case Lib.total Term.dest_thy_const head of
                SOME {Thy="words", Name, ...} =>
                  direct_projection Name arguments
              | _ => false
            end
      val blast = Library.contain_sat blastLib.BIT_BLAST_CONV
      fun project term =
        let
          val theorem = Conv.THENC (projection_simp,
            Conv.THENC (Conv.DEPTH_CONV literal_bit_conversion,
              Rewrite.REWRITE_CONV [])) term
          fun compound_projection subterm =
            case Lib.total wordsSyntax.dest_index subterm of
              SOME (word, _) =>
                not (Term.is_var word orelse wordsSyntax.is_word_literal word)
            | NONE => false
        in
          if SmtResource.contains compound_projection
               (boolSyntax.rhs (Thm.concl theorem)) then
            raise Conv.UNCHANGED
          else theorem
        end
    in
      Conv.ORELSEC (if direct then project else word1_shift_bit, blast) term
    end

  (* Inside with_shared_schemas, checked operator schemas proved by the
     builtin word and bit conversions are shared by every normalization and
     proof: the same wide operator schemas recur at every bit of a wide
     operator and in each bit-blast step of one certificate, and re-proving
     them doubled such replays.  A nested scope starts empty and the outer
     one is restored on every exit; outside a scope nothing is shared.  Node
     results stay per call: they depend on the node conversion. *)
  val shared_schemas = ThreadCell.new (fn () => (NONE : context option))

  fun with_shared_schemas action input =
    let
      val outer = !(shared_schemas ())
      fun restore () = shared_schemas () := outer
    in
      shared_schemas () := SOME (new_context_with_local_laws true);
      (action input before restore ())
      handle error => (restore (); raise error)
    end

  fun clear_shared_schemas () =
    case !(shared_schemas ()) of
      NONE => ()
    | SOME _ => shared_schemas () := SOME (new_context_with_local_laws true)

  (* The word and bit schemas, and their entry count, are the replay's;
     everything else, the proof schemas and frontier programs with their
     own count included, stays the call's. *)
  fun schema_sharing_context (fresh : context) : context =
    case !(shared_schemas ()) of
      NONE => fresh
    | SOME shared =>
      let
        fun refresh_caches () =
          (#refresh_caches shared (); #refresh_caches fresh ())
      in
        {normalized = #normalized fresh, expanded = #expanded fresh,
         proof_normalized = #proof_normalized fresh,
         proof_expanded = #proof_expanded fresh,
         index = #index fresh, entries = #entries fresh,
         word_schemas = #word_schemas shared,
         bit_schemas = #bit_schemas shared,
         proof_schemas = #proof_schemas fresh,
         frontier_programs = #frontier_programs fresh,
         proof_frontier_programs = #proof_frontier_programs fresh,
         schema_entries = #schema_entries shared,
         local_schema_entries = #local_schema_entries fresh,
         local_law_reuse = true, sat_context = #sat_context fresh,
         cache_generation = #cache_generation fresh,
         cache_live_check = #cache_live_check fresh,
         prepare_budget = fn () =>
           (#prepare_budget shared (); #prepare_budget fresh ()),
         refresh_caches = refresh_caches}
      end

  (* Built-in operator laws are pure and reusable within this producer.
     Custom conversion probes above retain their uncached contract. *)
  fun normalize root =
    normalize_using_in
      (schema_sharing_context (new_context_with_local_laws true)) false
      (new_type_admission ())
      (guarded_conversions
        {word_conversion = builtin_word_conversion,
         bit_conversion = builtin_bit_conversion,
         node_conversion = unchanged_node}) root

  (* Independent term-facing FP field/LET/beta compatibility adapter.
     Preserve its existing local-binder and projection-first contract;
     graph word consumers retain the discovery recipe instead. *)
  fun normalize_with_stops stop node_conversion root =
    normalize_template_stopping_using_in stop true
      (schema_sharing_context (new_context ())) false (new_type_admission ())
      false {callback_failed = ref false,
       word_conversion = builtin_word_conversion,
       bit_conversion = builtin_bit_conversion,
       node_conversion = fn _ => node_conversion} root

  val normalize_with_node_conversion = normalize_with_stops NONE

  fun normalize_with_node_conversion_stopping sources =
    normalize_with_stops (SOME (fn term => List.exists
      (fn source => Portable.pointer_eq (source, term)) sources))

  fun graph_normalize_in context graph scope source =
    discover_using_in true context true (new_type_admission ())
      (guarded_conversions {word_conversion=builtin_word_conversion,
       bit_conversion=builtin_bit_conversion,node_conversion=unchanged_node})
      NONE graph scope source

  fun graph_normalize_using conversions graph scope source =
    let val admission = new_type_admission ()
    in discover_using_in false (new_context ()) false admission
      (guarded_conversions conversions) NONE graph scope source end

  (* Retained-source term boundary with the EXISTING graph admissions.
     Discover every bounded schema first. Then instantiate only those local
     laws, joining their exact endpoints with MK_COMB/TRANS. In particular,
     never substitute actual operands into a completed circuit theorem. *)
  fun normalize_retaining_sources_using import sources node_conversion root =
    let
      val graph = G.new ()
      val scope = G.root_scope graph
      val _ = List.app (fn term => ignore (G.retain_source graph scope term))
        sources
      val source = #node (import graph scope root)
      val early = ref (Redblackmap.mkDict Int.compare)
      val late = ref (Redblackmap.mkDict Int.compare)
      fun record (pre,node,result,proof) =
        let val table = if pre then early else late
        in table := Redblackmap.insert
          (!table,G.node_id node,(result,proof)) end
      val plan = discover_using_in false
        (schema_sharing_context (new_context_with_local_laws true)) false
        (new_type_admission ())
        (guarded_conversions
          {word_conversion=builtin_word_conversion,
           bit_conversion=builtin_bit_conversion,
           node_conversion=node_conversion}) (SOME record) graph scope source
      val _ = if C.graph_source plan=C.graph_result plan then
          raise Conv.UNCHANGED else ()
      val memo = ref (Redblackmap.mkDict Int.compare)
      fun exact left right proof = SmtSkeletonProve.exact_equality
        (G.representative graph left) (G.representative graph right) proof
      fun reflexive node = Thm.REFL (G.representative graph node)
      fun realize node =
        case Redblackmap.peek (!memo,G.node_id node) of
          SOME result => result
        | NONE =>
            let
              val (current,prefix,rule) =
                case Redblackmap.peek (!early,G.node_id node) of
                  SOME rule => (node,reflexive node,SOME rule)
                | NONE =>
                    let
                      val (current,prefix) = case G.view graph node of
                          G.Application (operator,operand) =>
                            let
                              val (left,left_proof) = realize operator
                              val (right,right_proof) = realize operand
                              val current =
                                G.application graph scope (left,right)
                            in (current,
                              if current=node then reflexive node
                              else exact node current
                                (Thm.MK_COMB (left_proof,right_proof))) end
                        | _ => (node,reflexive node)
                    in (current,prefix,
                      Redblackmap.peek (!late,G.node_id current)) end
              val (result,proof) = case rule of
                  NONE => (current,prefix)
                | SOME (next,local_proof) =>
                    let
                      val step = exact current next (local_proof ())
                      val (result,tail) = if next=current then
                          (next,reflexive next) else realize next
                    in (result,exact node result
                      (Thm.TRANS prefix (Thm.TRANS step tail))) end
              val _ = memo := Redblackmap.insert
                (!memo,G.node_id node,(result,proof))
            in (result,proof) end
      val (result,theorem) = realize source
      val theorem = SmtSkeletonProve.exact_equality root
        (G.representative graph result) theorem
    in theorem end

  val normalize_retaining_sources_with_node_conversion =
    normalize_retaining_sources_using
      (import_scaled false)

  (* Only this initial retained-source import steers the owning rung.
     The retry leaves local discovery and its proof admissions in place. *)
  fun import_with_budget graph scope term =
    case SmtResource.current_budget () of
      SmtResource.Unbudgeted => G.import_uncapped graph scope term
    | SmtResource.Budgeted => import_scaled true graph scope term

  val normalize_retaining_sources_with_steering_import =
    normalize_retaining_sources_using import_with_budget

  local
    val type_operator = #Tyop o Type.dest_thy_typeid o Type.mk_thy_type
    val one = type_operator {Thy="one",Tyop="one",Args=[]}
    val bit0 = type_operator {Thy="fcp",Tyop="bit0",Args=[Type.alpha]}
    val bit1 = type_operator {Thy="fcp",Tyop="bit1",Args=[Type.alpha]}
  in
  fun concrete_width dimension =
    case Lib.total Type.dest_thy_typeid dimension of
      SOME {Tyop,Args=[],...} => if Tyop=one then SOME Arbnum.one else NONE
    | SOME {Tyop,Args=[inner],...} =>
        if Tyop=bit0 then Option.map Arbnum.times2 (concrete_width inner)
        else if Tyop=bit1 then
          Option.map (Arbnum.plus1 o Arbnum.times2) (concrete_width inner)
        else NONE
    | _ => NONE
  end

  fun independent_leaf term =
    if Term.is_var term then Term.type_of term = Type.bool
    else case Lib.total wordsSyntax.dest_index term of
      SOME (word,index) => Term.is_var word andalso
        (case (concrete_width (wordsSyntax.dim_of word),
               Lib.total numSyntax.dest_numeral index) of
           (SOME width,SOME n) => Arbnum.< (n,width) andalso
             Term.term_eq index (numSyntax.mk_numeral n)
         | _ => false)
    | NONE => false
    handle Feedback.HOL_ERR _ => false

  val independent_leaves = List.all independent_leaf

  (* Canonical root applications over rigid variables and canonical
     numerals are interned structurally. Each distinct bit name selects a
     distinct position of a word variable. FCP_BETA lets these positions
     take arbitrary values, together with the Boolean variables. *)
  fun exact_boolean_frontier graph gate result =
    let
      val root = G.root_scope graph
      fun numeral node = case G.view graph node of
          G.Constant _ => true
        | G.Application (operator,operand) =>
            G.node_scope graph node = root andalso
            (case G.view graph operator of G.Constant _ => numeral operand
              | _ => false)
        | _ => false
      fun leaf node = case G.view graph node of
          G.Variable (G.RigidSource,term) => Term.type_of term = Type.bool
        | G.Application (partial,index) =>
            G.node_scope graph node = root andalso
            G.node_scope graph partial = root andalso
            (case G.view graph partial of
               G.Application (head,word) =>
                 (case (G.view graph head,G.view graph word) of
                    (G.Constant _,G.Variable (G.RigidSource,_)) =>
                      numeral index andalso
                      independent_leaf (G.representative graph node)
                  | _ => false)
             | _ => false)
        | _ => false
      fun visit [] _ = true
        | visit (node :: rest) seen =
            let val id = G.node_id node in
              if Redblackset.member (seen,id) then visit rest seen
              else
                let val seen = Redblackset.add (seen,id) in
                  case gate node of
                    SOME (_,operands) => visit (operands @ rest) seen
                  | NONE => leaf node andalso visit rest seen
                end
            end
    in visit [result] (Redblackset.empty Int.compare) end

  (* SAT sees only Boolean constructors over compact block names. Word
     operands, their definitions and any realized Hyp never enter a matcher,
     simplifier or SAT-template substitution. Close SAT and word proofs
     together, THEN realize the original statement once. *)
  fun prove_discovered_with_freeze freeze retained_retry refute use_status
      model on_model (context : context) graph scope plan =
    let
      fun phase name action = Profile.profile_with_exn_name
        ("word-graph/prove/" ^ name) action
      val _ = #refresh_caches context ()
      val source = C.graph_source plan
      val result = C.graph_result plan
      fun gate node =
        case SmtBooleanGraph.bounded_gate_application graph node of
          NONE => NONE
        | application as SOME (term,args) =>
            let val arity = length args
                fun named constant n = arity=n andalso
                  Term.same_const term constant
            in if named boolSyntax.T 0 orelse named boolSyntax.F 0 orelse
              named boolSyntax.negation 1 orelse
              named boolSyntax.conjunction 2 orelse
              named boolSyntax.disjunction 2 orelse
              named boolSyntax.implication 2 orelse
              named SmtCircuitSat.xor_gate 2 orelse
              (named boolSyntax.equality 2 andalso
               G.type_of graph (hd args)=Type.bool) orelse
              (named boolSyntax.conditional 3 andalso
               G.type_of graph node=Type.bool) then application else NONE end
      val gates = phase "gates"
        (fn () => List.filter (Option.isSome o gate)
          (G.reachable graph [result])) ()
      val block = phase "prepare" (fn () =>
        freeze graph
          {scope=scope,roots=C.graph_roots plan,sources=[],
           conversions=C.graph_conversions plan,
           template_limit=SmtResource.scaled
             SmtResource.max_bv_replay_term_nodes}) ()
      val definitions = phase "constructors"
        (List.map (P.constructor block)) gates
      val equations = phase "equations"
        (List.map (Thm.concl o P.theorem block)) definitions
      fun original_sat () =
        let
          val antecedent = case equations of [] => boolSyntax.T
            | _ => boolSyntax.list_mk_conj equations
          val obligation = if null equations then P.name block result else
            boolSyntax.mk_imp (antecedent,P.name block result)
          val law = phase "sat" (SmtSkeletonProve.propositional_prove_using
            on_model (#sat_context context)) obligation
        in phase "assemble-sat" (fn () =>
          if null equations then P.checked block law else
            P.compose block
              (fn proofs => Thm.MP law (Drule.LIST_CONJ proofs))
              definitions) () end
      fun circuit_sat cache =
        let
          (* The ordinary route uses this Boolean inventory within the
             standing Skeleton cap. The retained retry starts with a source
             that the ordinary admission declined. *)
          val equivalence = SmtCircuitSat.balanced_equivalences
            (List.map SmtCircuitSat.definition_cnf equations)
          val cnf = boolSyntax.rhs (Thm.concl equivalence)
          val output = P.name block result
          val target = boolSyntax.mk_imp (cnf,output)
          (* Gate equations determine the output for every leaf valuation.
             The normalization recipe uses closed equalities, so an exact
             model of this output also falsifies the source. *)
          fun report observe assignments =
            let
              val values = List.foldl (fn ((atom,value), table) =>
                Redblackmap.insert (table,atom,value))
                (Redblackmap.mkDict Term.compare) assignments
              fun source node =
                let val term = G.representative graph node in
                  if independent_leaf term then
                    Option.map (fn value => (term,value))
                      (Redblackmap.peek (values,P.name block node))
                  else NONE
                end
            in
              observe (List.mapPartial source (G.reachable graph [result]))
            end
          fun counterexample (witness,assignments) =
            if refute andalso (use_status orelse Option.isSome witness)
               andalso exact_boolean_frontier graph gate result then
              (case witness of
                 SOME _ =>
                   (Option.app (fn observe => report observe assignments)
                      model;
                    raise CheckedRefutation)
               | NONE => raise CandidateSatMiss)
            else on_model witness
          fun replay () =
            (case model of
               NONE => SmtCircuitSat.prove_cnf_on_model
                 (fn witness => counterexample (witness,[]))
             | SOME _ => SmtCircuitSat.prove_cnf_with_model counterexample)
              (cnf,output)
          val prove =
            if cache then
              let val measure = SmtSkeletonProve.term_measure target
              in fn () => SmtSkeletonProve.cached_sat_proof
                (#sat_context context) target (#dag_nodes measure) replay end
            else replay
          val law = phase "sat" prove ()
        in phase "assemble-sat" (fn () => P.compose block
          (fn proofs => Thm.MP law (Thm.EQ_MP equivalence
            (SmtCircuitSat.balanced_conjunction proofs))) definitions) () end
      val small = length gates <= SmtResource.max_skeleton_replay_dag_nodes
      val proof =
        if small then circuit_sat true
        else if retained_retry then circuit_sat false
        else original_sat ()
      val conversion = phase "assemble-normalization" (fn () => P.compose block
        (fn [named,constructor] => Thm.EQ_MP constructor named
          | _ => raise Fail "word graph equality opening")
        [C.graph_assemble_named graph block plan,
         P.constructor block (C.graph_equality plan)]) ()
      val proof = phase "assemble-transport" (fn () => P.compose block
        (fn [conversion,proof] => Thm.EQ_MP (Thm.SYM conversion) proof
          | _ => raise Fail "word graph SAT transport") [conversion,proof]) ()
    in phase "realize" (P.realize block source) proof end

  fun prove_discovered_model_in retained_retry refute use_status model on_model
      context graph scope plan =
    if retained_retry then
      SmtResource.steering_rung_keep_error (fn () =>
        prove_discovered_with_freeze P.freeze_with_steering_conversions
          retained_retry refute use_status model on_model
          context graph scope plan)
    else
      prove_discovered_with_freeze P.freeze_with_conversions
        retained_retry refute use_status model on_model
        context graph scope plan

  fun prove_discovered_using_in retained_retry refute =
    prove_discovered_model_in retained_retry refute false NONE

  val prove_discovered_in =
    prove_discovered_using_in false false Library.sat_counterexample

  val prove_refutable_discovered_in =
    prove_discovered_using_in false true Library.sat_counterexample

  fun prove_graph_using_in import prove_discovered (context : context)
      node_conversion target =
    let
      val graph = G.new ()
      val scope = G.root_scope graph
      val source = #node (import graph scope target)
      val admission = new_type_admission ()
      val conversions = guarded_conversions
        {word_conversion=builtin_word_conversion,
         bit_conversion=builtin_bit_conversion,
         node_conversion=node_conversion}
      fun reflexive admission =
        if Portable.pointer_eq (node_conversion,unchanged_node) andalso
            not (Library.no_fastpath ()) then reflexive_node
        else let val callback = #node_conversion conversions admission
        in fn term => if boolSyntax.is_eq term then
            (SmtReplayCanon.reflexive_equality_conv term
             handle Conv.UNCHANGED => callback term)
          else callback term end
      (* The built-in reflexivity callback is pure. Reuse its admitted
         frontier programmes just as graph_normalize_in does, in the
         separate proof normal form. Custom callbacks retain fresh holes
         and their original invocation behaviour. *)
      val canonical_frontiers =
        Portable.pointer_eq (node_conversion,unchanged_node) andalso
        not (Library.no_fastpath ())
      val plan = discover_using_in canonical_frontiers context true
        admission
        {callback_failed= #callback_failed conversions,
         word_conversion= #word_conversion conversions,
         bit_conversion= #bit_conversion conversions,node_conversion=reflexive}
        NONE graph scope source
    in SmtSkeletonProve.exact_conclusion target
      (prove_discovered context graph scope plan) end

  (* Retain the cheap completed-schema route for shallow word identities.
     The whole schema proof (word lowering AND SAT) closes on holes. Its
     typed root law is itself the complete compact proof, so no unused
     operand-interior definitions need to be assembled. The callers check
     the target's DAG size before selecting this proof path. *)
  fun prove_using_in import prove_discovered (context : context)
      node_conversion target =
    let
      val _ = #refresh_caches context ()
      val context = proof_context context
      exception NoRootSchema
      fun root_schema () =
        let
          val graph = G.new ()
          val scope = G.root_scope graph
          val source = #node (import graph scope target)
          val holes = ref ([] : (G.node * term) list)
          fun hole node = case List.find (fn (old,_) => old=node) (!holes) of
              SOME (_,term) => term
            | NONE =>
                let val term = Term.mk_var ("word_graph_proof_operand_" ^
                      Int.toString (length (!holes)),G.type_of graph node)
                in holes := !holes @ [(node,term)]; term end
          val template = typed_frontier graph hole 1 source
          (* The schema must hold for arbitrary operands.  An equation whose
             sides have operands, but none in common, then holds only if both
             sides are constant: leave it to the full prover, rather than
             spend an attempt on refuting it. *)
          val _ = case Lib.total boolSyntax.dest_eq template of
              NONE => ()
            | SOME (left,right) =>
                let
                  val left = Term.free_vars left
                  val right = Term.free_vars right
                in
                  if null left orelse null right orelse
                     List.exists (fn hole => Lib.op_mem Term.aconv hole right)
                       left
                  then ()
                  else raise NoRootSchema
                end
          val _ = case SmtReplayImport.bounded_raw_size
              SmtResource.max_bv_replay_term_nodes template of
              SOME _ => () | NONE => raise NoRootSchema
          val admission = new_type_admission ()
          val _ = admit_callback_template admission template
            handle Feedback.HOL_ERR error =>
              if SmtResource.is_limit error then raise NoRootSchema
              else raise Feedback.HOL_ERR error
          val callback = checked_node_callback admission node_conversion
          fun reflexive term =
            if boolSyntax.is_eq term then
              (SmtReplayCanon.reflexive_equality_conv term
               handle Conv.UNCHANGED => callback term)
            else callback term
          val _ = #refresh_caches context ()
          val signature_witness = SmtSkeletonProve.cache_signature ()
          val generation_witness = !(#cache_generation context)
          val theorem = case Redblackmap.peek (!(#proof_schemas context),
              template) of SOME theorem => theorem
            | NONE =>
                let
                  (* Where bit projections would copy circuits, the graph
                     prover, which builds each circuit once, proves the
                     schema.  A refuted schema says nothing about the
                     target. *)
                  fun on_model _ = raise NoRootSchema
                  fun by_graph () =
                    prove_graph_using_in import
                      (prove_discovered_using_in false false on_model) context
                      node_conversion template
                  fun by_projection () =
                    let
                      val normalized = normalize_template_using_in context true
                        admission true
                        {callback_failed=ref false,
                         word_conversion=builtin_word_conversion,
                         bit_conversion=builtin_bit_conversion,
                         node_conversion=fn _ =>
                           if Portable.pointer_eq (node_conversion,unchanged_node)
                               andalso not (Library.no_fastpath ()) then
                             reflexive_node else reflexive} template
                        handle Conv.UNCHANGED => Thm.REFL template
                      val residue = boolSyntax.rhs (Thm.concl normalized)
                      val law = SmtSkeletonProve.propositional_prove_using
                        on_model (#sat_context context) residue
                    in Thm.EQ_MP (Thm.SYM normalized) law end
                  val theorem =
                    if SmtResource.contains copies_circuits template then
                      by_graph ()
                    else by_projection ()
                  val _ = #refresh_caches context ()
                  val _ = if generation_witness <>
                      !(#cache_generation context) orelse
                      not (SmtSkeletonProve.cache_signature_matches
                        signature_witness) orelse
                      !(#local_schema_entries context) >= maximum orelse
                      not (#cache_live_check context
                        (Thm.concl theorem)) then () else
                    (#proof_schemas context := Redblackmap.insert
                       (!(#proof_schemas context),template,theorem);
                     #local_schema_entries context :=
                       !(#local_schema_entries context) + 1)
                in theorem end
          val schema = C.checked_graph_schema graph scope
            {theorem=Drule.EQT_INTRO theorem,holes=List.map #2 (!holes),
             operands=List.map #1 (!holes),
             template_limit=SmtResource.max_bv_replay_term_nodes}
          val _ = if C.graph_schema_source schema=source then () else
            raise ERR "prove" "wrong completed word schema endpoint"
          val plan = C.graph_schema_leaf graph scope schema
        in Option.map
          (SmtSkeletonProve.exact_conclusion target o Drule.EQT_ELIM)
          (C.realize_typed_root_schema graph
            SmtResource.max_bv_replay_term_nodes plan) end
        handle NoRootSchema => NONE
    in case root_schema () of SOME theorem => theorem
      | NONE =>
          prove_graph_using_in import prove_discovered
            context node_conversion target
    end


  fun prove_retained_shared context shared =
    prove_graph_using_in
      (fn graph => fn scope => G.import graph scope Array.maxLen)
      (prove_discovered_using_in true false Library.sat_counterexample)
      (proof_context context) unchanged_node shared

  fun prove_retained_in context target =
    let
      val share_thm = SmtReplayCanon.share_conv target
      val shared = boolSyntax.rhs (Thm.concl share_thm)
    in
      Thm.EQ_MP (Thm.SYM share_thm) (prove_retained_shared context shared)
    end

  (* Normalize a shared finite-word circuit once, retaining shared operator
     projection proofs, then replay a checked SAT certificate for its Boolean
     graph. Only ordinary input-size refusals select retained replay. *)
  fun prove_using_context retry prove_discovered (context : context) target =
    let
      val _ = #refresh_caches context ()
      fun exceeds limit term = SOME limit <> Int.maxInt andalso
        SmtResource.dag_nodes_up_to limit term > limit
      val source_maximum = SmtResource.scaled
        SmtResource.max_bv_replay_term_nodes
      val large_source = exceeds source_maximum target
      val _ = if retry orelse not large_source then ()
        else SmtResource.node_limit "word-circuit-source" source_maximum
      val share_thm = SmtReplayCanon.share_conv target
      val shared = boolSyntax.rhs (Thm.concl share_thm)
      fun ordinary () =
        let
          val maximum = SmtResource.scaled
            SmtResource.max_skeleton_replay_dag_nodes
          (* Check reflexivity here and after expanding words into Boolean
             gates. The retained retry answers only an input-size refusal. *)
          fun full_circuit () =
            let
              exception Retain
              fun attempt graph scope term =
                let val limit = SmtResource.scaled
                  SmtResource.max_skeleton_replay_dag_nodes
                in case G.try_import graph scope limit term of
                    SOME source => source
                  | NONE => raise Retain
                end
              val import = if retry then attempt else import_scaled false
            in prove_using_in import prove_discovered context unchanged_node
                 shared
               handle Retain => prove_retained_shared context shared
            end
        in
          if exceeds maximum shared then
            if retry then prove_retained_shared context shared
            else SmtResource.node_limit "word-circuit-replay" maximum
          else
            (SmtSkeletonProve.congruence_prove_in (#sat_context context) shared
             handle Feedback.HOL_ERR _ => full_circuit ())
        end
      val result =
        if large_source then prove_retained_shared context shared
        else ordinary ()
    in
      Thm.EQ_MP (Thm.SYM share_thm) result
    end

  val prove_in = prove_using_context false prove_discovered_in
  val prove_with_retained_in = prove_using_context true prove_discovered_in

  (* Match a small binder skeleton against the original abstraction. Scoped
     matching supplies capture-free operands directly from that source.
     Only the schematic body goes through ABS; INST inserts the operands
     into the finished theorem. *)
  fun prove_word_binder context target =
    let
      val (left,right) = boolSyntax.dest_eq target
      fun peel term =
        if Term.is_abs term then (NONE,term)
        else if Term.is_comb term then
          let val (operator,binder) = Term.dest_comb term in
            if Term.is_abs binder andalso
              (Term.same_const operator boolSyntax.universal orelse
               Term.same_const operator boolSyntax.existential)
            then (SOME operator,binder)
            else raise Conv.UNCHANGED
          end
        else raise Conv.UNCHANGED
      val (lq,labs) = peel left
      val (rq,rabs) = peel right
      val _ = case (lq,rq) of (NONE,NONE) => ()
        | (SOME l,SOME r) => if Term.term_eq l r then ()
            else raise Conv.UNCHANGED
        | _ => raise Conv.UNCHANGED
      val lty = Term.type_of labs
      val (domain,_) = Type.dom_rng lty
      val _ = if lty = Term.type_of rabs andalso
          wordsSyntax.is_word_type domain then ()
        else raise Conv.UNCHANGED
      val x = Term.genvar domain
      fun clip depth term =
        if Term.is_const term orelse
            (Term.is_var term andalso Term.term_eq term x) then term
        else if depth > 0 then
          let val (head,args) = strip_comb term in
            if Term.is_const head then
              list_mk_comb (head,List.map (clip (depth - 1)) args)
            else Term.genvar (Term.type_of term)
          end
        else Term.genvar (Term.type_of term)
      fun source abs =
        let
          val opened = boolSyntax.rhs (Thm.concl
            (Thm.Beta (Thm.REFL (Term.mk_comb (abs,x)))))
          (* A predicate and its immediate word operator form the schema.
             The matcher refuses a hole that would capture the binder. *)
          val template = clip 2 opened
          val (theta,_) = Term.match_term (Term.mk_abs (x,template)) abs
        in (template,theta) end
      val (l,ltheta) = source labs
      val (r,rtheta) = source rabs
      val substitutions = ref []
      fun canonical {redex,residue} =
        let
          val match = List.find (fn {residue=actual,...} =>
            Term.aconv residue actual) (!substitutions)
          val chosen = case match of SOME maplet => #redex maplet
            | NONE => (substitutions := {redex=redex,residue=residue} ::
                !substitutions; redex)
        in {redex=redex,residue=chosen} end
      val (l,r) = (Term.subst (List.map canonical ltheta) l,
                   Term.subst (List.map canonical rtheta) r)
      val result = Thm.ABS x (prove_in context (boolSyntax.mk_eq (l,r)))
      val result = case lq of NONE => result
        | SOME operator => Thm.MK_COMB (Thm.REFL operator,result)
      val realized = Thm.INST (!substitutions) result
    in Thm.EQ_MP (Thm.ALPHA (Thm.concl realized) target) realized end

  fun prove_retained_binders_in context target =
    let
      val memo = SmtPointerTable.new
        {hint=SmtReplayImport.pointer_code 4,initial=1,plateau=Array.maxLen}
      fun finish term result = case result of
          SOME theorem => theorem
        | NONE => prove_in context term
      fun recover term = SmtPointerTable.memo memo term (fn () =>
        if boolSyntax.is_conj term then
          let
            val (left,right) = boolSyntax.dest_conj term
            val (l,r) = (recover left,recover right)
          in case (l,r) of (NONE,NONE) => NONE
             | _ => SOME (Thm.CONJ (finish left l) (finish right r))
          end
        else if boolSyntax.is_eq term then
          (SOME (prove_word_binder context term)
           handle Conv.UNCHANGED => NONE)
        else NONE)
    in case recover target of
         SOME theorem =>
           Thm.EQ_MP (Thm.ALPHA (Thm.concl theorem) target) theorem
       | NONE => raise ERR "prove_retained_binders_in" "no word binder equality"
    end

  fun prove_with_conversion prove_discovered node_conversion target =
    (SmtResource.check_nodes "word-graph-input"
       SmtResource.dag_nodes_up_to maximum target;
     prove_using_in (import_scaled false) prove_discovered
       (schema_sharing_context (new_context ()))
       node_conversion target)

  val prove_with_node_conversion = prove_with_conversion prove_discovered_in

  fun prove_with_node_conversion_outcome node_conversion target =
    Proved (prove_with_conversion prove_refutable_discovered_in
      node_conversion target)
    handle CheckedRefutation => Refuted

  fun prove target =
    prove_in (schema_sharing_context (new_context ())) target

  fun prove_with_retained target =
    prove_with_retained_in (schema_sharing_context (new_context ())) target

  fun prove_outcome_in context target =
    Proved (prove_using_context false prove_refutable_discovered_in
      context target)
    handle CheckedRefutation => Refuted

  fun prove_candidate_in context observe target =
    let val prove = prove_discovered_model_in false true
          (not (Option.isSome observe)) observe Library.sat_counterexample
    in SOME (prove_using_context false prove context target) end
    handle CheckedRefutation => NONE
         | CandidateSatMiss => NONE

  fun prove_outcome target =
    prove_outcome_in (schema_sharing_context (new_context ())) target

end
