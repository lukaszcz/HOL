(* Copyright (c) 2026 The HOL4 contributors. *)

structure CPC_StringLaw :> CPC_StringLaw =
struct
  open CPC_Proof boolSyntax CPC_Concat cpcStringTheory

  val ERR = Feedback.mk_HOL_ERR "CPC_StringLaw"
  val zero = intSyntax.zero_tm
  val one = intSyntax.one_tm

  fun forms seq str = [[seq, str]]
  fun directed seq seq_rev str str_rev = [[seq, str], [seq_rev, str_rev]]

  fun schemas StringLengthNonEmpty =
        forms seq_length_non_empty str_length_non_empty
    | schemas ConcatEq =
        directed (Thm.CONJUNCT1 listTheory.APPEND_11)
          (Thm.CONJUNCT2 listTheory.APPEND_11)
          smtstringTheory.smtstr_concat_left_cancel
          smtstringTheory.smtstr_concat_right_cancel
    | schemas ConcatCsplit =
        directed seq_csplit seq_csplit_rev str_csplit str_csplit_rev
    | schemas ConcatSplit =
        directed seq_split seq_split_rev str_split str_split_rev
    | schemas ConcatLprop =
        directed seq_lprop seq_lprop_rev str_lprop str_lprop_rev
    | schemas ConcatCprop =
        directed seq_cprop seq_cprop_rev str_cprop str_cprop_rev
    | schemas StringDecompose =
        directed seq_decompose seq_decompose_rev str_decompose
          str_decompose_rev
    | schemas ExistsStringLength =
        forms seq_witness_length str_witness_length
    | schemas StringCodeInj = [[str_code_inj]]
    | schemas StringSeqUnitInj = [[seq_unit_inj]]
    | schemas StringExt = forms seq_ext str_ext
    | schemas ArithStringPredEntail =
        forms seq_length_lower smtstringTheory.smtstr_len_nonnegative
    | schemas ArithStringPredSafeApprox =
        [[seq_extract_len_count_lower, str_extract_len_count_lower,
          seq_extract_len_count_upper, str_extract_len_count_upper,
          seq_extract_len_source_upper, str_extract_len_source_upper,
          seq_extract_len_remaining_lower, str_extract_len_remaining_lower,
          seq_extract_len_remaining_upper, str_extract_len_remaining_upper,
          seq_replace_len_source_lower, str_replace_len_source_lower,
          seq_replace_len_source_upper, str_replace_len_source_upper,
          seq_replace_len_sum_upper, str_replace_len_sum_upper,
          seq_replace_len_diff_lower, str_replace_len_diff_lower,
          str_from_int_len_positive_upper, str_from_int_len_upper,
          str_from_int_len_lower, seq_indexof_lower, str_indexof_lower,
          seq_indexof_source_upper, str_indexof_source_upper,
          seq_indexof_remaining_upper, str_indexof_remaining_upper,
          str_to_int_lower]]
    | schemas StringContainsMultisetSubset =
        [[cpc_count_contains, cpc_str_count_contains,
          cpc_count_extract_upper, cpc_str_count_extract_upper,
          cpc_count_replace_upper, cpc_str_count_replace_upper]]
    | schemas StringOverlapSplitContains =
        forms seq_overlap_split_contains str_overlap_split_contains
    | schemas StringOverlapEndpointsContains =
        forms seq_overlap_endpoints_contains str_overlap_endpoints_contains
    | schemas StringOverlapEndpointsIndexof =
        forms seq_overlap_endpoints_indexof str_overlap_endpoints_indexof
    | schemas StringOverlapEndpointsReplace =
        forms seq_overlap_endpoints_replace str_overlap_endpoints_replace
    | schemas _ = []

  fun handles law = not (null (schemas law))
  fun theorems law = List.concat (schemas law)

  fun equation_rule ArithStringPredEntail = true
    | equation_rule ArithStringPredSafeApprox = true
    | equation_rule StringContainsMultisetSubset = true
    | equation_rule StringOverlapSplitContains = true
    | equation_rule StringOverlapEndpointsContains = true
    | equation_rule StringOverlapEndpointsIndexof = true
    | equation_rule StringOverlapEndpointsReplace = true
    | equation_rule _ = false

  fun records_result ConcatEq = true
    | records_result ConcatCsplit = true
    | records_result ConcatSplit = true
    | records_result ConcatLprop = true
    | records_result ConcatCprop = true
    | records_result StringDecompose = true
    | records_result StringSeqUnitInj = true
    | records_result _ = false

  fun schema law ({string, ...} : carrier) reverse =
    List.nth (List.nth (schemas law, if reverse then 1 else 0),
              if string then 1 else 0)

  fun direction tm =
    if Term.aconv tm T then true
    else if Term.aconv tm F then false
    else raise ERR "direction" "the direction argument must be a Boolean"

  val string_len = Term.prim_mk_const {Thy = "smtstring", Name = "smtstr_len"}
  val string_ctor = Term.prim_mk_const {Thy = "smtstring", Name = "SmtStr"}

  fun length ({string, ...} : carrier) tm =
    if string then Term.mk_comb (string_len, tm)
    else intSyntax.mk_injected (listSyntax.mk_length tm)

  fun length_operand tm =
    if intSyntax.is_injected tm then
      listSyntax.dest_length (intSyntax.dest_injected tm)
    else
      let val (operator, argument) = Term.dest_comb tm
      in
        if Term.same_const operator string_len then argument
        else raise ERR "length_operand" "expected a String or Seq length"
      end

  fun concat_source (ApplicationProvenance (head, operands)) =
        if head = "str.++" orelse head = "seq.++" then
          SOME (head, operands)
        else NONE
    | concat_source _ = NONE

  (* The parser associates the outer argument list to the left. Source
     arity keeps explicitly nested operands opaque. *)
  fun components ({dest, ...} : carrier) count tm =
    let
      fun take 1 tm rest = tm :: rest
        | take count tm rest =
            let val (left, right) = dest tm
            in take (count - 1) left (right :: rest) end
    in take count tm [] end

  fun join ({mk, empty, ...} : carrier) operands =
    case operands of
      [] => empty
    | first :: rest =>
        List.foldl (fn (right, left) => mk (left, right)) first rest

  fun edge_equality carrier reverse equality left right =
    let
      val (source, target) = dest_eq (Thm.concl equality)
      val source_edge = outer_edge_decomposition carrier reverse source left
      val target_edge = outer_edge_decomposition carrier reverse target right
    in
      Thm.TRANS (Thm.SYM (#theorem source_edge))
        (Thm.TRANS equality (#theorem target_edge))
    end

  fun apply consequent facts =
    let
      val theorem = Conv.BETA_RULE
        (Rewrite.PURE_REWRITE_RULE [boolTheory.LET_THM] consequent)
    in Drule.MATCH_MP theorem (Drule.LIST_CONJ facts) end

  fun prove_equation premises target =
    Drule.LIST_MP premises (SmtSeqEquations.prove
      (list_mk_imp (List.map Thm.concl premises, target)))

  val unknown_source = UnavailableProvenance
    "CPC string law has no source occurrence for this operand"

  fun concat_endpoints (EqualityProvenance pair :: _) = pair
    | concat_endpoints _ = (unknown_source, unknown_source)

  fun outer_parts carrier (head, operands) tm =
    let val terms = components carrier (List.length operands) tm
    in (head, ListPair.zip (terms, operands)) end

  fun first true parts = List.last parts
    | first false parts = hd parts

  fun selected_source carrier reverse source whole selected =
    case concat_source source of
      SOME application =>
        let
          val (candidate, provenance) =
            first reverse (#2 (outer_parts carrier application whole))
        in
          if Term.aconv candidate selected then provenance
          else unknown_source
        end
    | NONE => if Term.aconv whole selected then source else unknown_source

  fun concat_head ({string, ...} : carrier) =
    if string then "str.++" else "seq.++"

  fun concat_node carrier left right =
    ApplicationProvenance (concat_head carrier, [left, right])

  fun edge_result carrier reverse selected other remainder =
    EqualityProvenance (selected,
      if reverse then concat_node carrier remainder other
      else concat_node carrier other remainder)

  fun record_checked record provenance theorem =
    (record {term = Thm.concl theorem, provenance = provenance}; theorem)

  (* Pair the outer terms with their source occurrences before stripping
     either edge. A remaining singleton can expose its own concat boundary. *)
  fun concat_occurrence (carrier as {dest, empty, ...} : carrier) source tm =
    case concat_source source of
      SOME application => outer_parts carrier application tm
    | NONE =>
        let val head = concat_head carrier in
          if Term.aconv tm empty then (head, [])
          else if Lib.can dest tm then
            raise ERR "concat_occurrence" "missing source concatenation operands"
          else (head, [(tm, source)])
        end

  fun parts_with_sources carrier source tm =
    #2 (concat_occurrence carrier source tm)

  (* HOL associates the source concatenation, so equal HOL operands can
     still carry distinct concat boundaries. Compare the retained occurrences
     before cancelling. Atomic and unavailable metadata can stand for a
     checked opaque term and supply no conflicting source boundary. *)
  fun new_concat_boundary_comparison () =
    let
      fun hint item = Word.fromInt (provenance_bucket item)
      val nodes = Susp.delay (fn () => SmtPointerTable.new
        {hint = hint, initial = 7, plateau = provenance_bucket_count})
      val pairs = Susp.delay (fn () => SmtPointerTable.new
        {hint = fn (left, right) => 0w33 * hint left + hint right,
         initial = 7, plateau = provenance_bucket_count})
      fun same_pair ((left, right), (left', right')) =
        Portable.pointer_eq (left, left') andalso
        Portable.pointer_eq (right, right')
      fun has_concat source =
        case source of
          AtomicProvenance => false
        | _ => SmtPointerTable.memo (Susp.force nodes) source (fn () =>
            case source of
              ApplicationProvenance (_, operands) =>
                Option.isSome (concat_source source) orelse
                List.exists has_concat operands
            | EqualityProvenance (left, right) =>
                has_concat left orelse has_concat right
            | ConjunctionProvenance (_, operands) =>
                List.exists has_concat operands
            | BinderProvenance (_, body) => has_concat body
            | BinderBlockProvenance (_, _, body) => has_concat body
            | _ => false)
      fun agree (pair as (left, right)) =
        Portable.pointer_eq pair orelse
        (case pair of
           (AtomicProvenance, _) => true
         | (_, AtomicProvenance) => true
         | (UnavailableProvenance _, _) => true
         | (_, UnavailableProvenance _) => true
         | (AmbiguousProvenance _, _) => true
         | (_, AmbiguousProvenance _) => true
         | _ => SmtPointerTable.memo_with same_pair (Susp.force pairs) pair
              (fn () => compare pair))
      and compare (pair as (left, right)) =
        let fun empty () = not (has_concat left orelse has_concat right) in
          case pair of
            (ApplicationProvenance (head, operands),
             ApplicationProvenance (head', operands')) =>
                (head = head' andalso ListPair.allEq agree
                  (operands, operands')) orelse empty ()
          | (EqualityProvenance (a, b), EqualityProvenance (a', b')) =>
              agree (a, a') andalso agree (b, b')
          | (ConjunctionProvenance (_, operands),
             ConjunctionProvenance (_, operands')) =>
              ListPair.allEq agree (operands, operands') orelse empty ()
          | (BinderProvenance (_, body), BinderProvenance (_, body')) =>
              agree (body, body')
          | (BinderBlockProvenance (_, count, body),
             BinderBlockProvenance (_, count', body')) =>
              (count = count' andalso agree (body, body')) orelse empty ()
          | _ => empty ()
        end
    in agree end

  fun concat_eq endpoints record equality reverse =
    let
      val (left, right) = dest_eq (Thm.concl equality)
      val carrier = carrier (Term.type_of left)
      val (left_source, right_source) = endpoints ()
      val (left_head, left_parts) = concat_occurrence carrier left_source left
      val (right_head, right_parts) =
        concat_occurrence carrier right_source right
      fun orient xs = if reverse then List.rev xs else xs
      val agree = new_concat_boundary_comparison ()
      fun strip (l as (a, source) :: xs, r as (b, source') :: ys) =
            if Term.aconv a b andalso agree (source, source') then
              strip (xs, ys)
            else (l, r)
        | strip pair = pair
      val (lhs, rhs) = strip (orient left_parts, orient right_parts)
      fun residual head parts =
        let
          val (terms, sources) = ListPair.unzip (orient parts)
          val source =
            case sources of
              [] => AtomicProvenance
            | [one] => one
            | _ => ApplicationProvenance (head, sources)
        in (join carrier terms, source) end
      val (left, left_source) = residual left_head lhs
      val (right, right_source) = residual right_head rhs
      val target = mk_eq (left, right)
      val theorem =
        if Term.aconv (Thm.concl equality) target then equality
        else if Term.aconv left right then Thm.REFL left
        else prove_equation [equality] target
      val () = record {term = target,
        provenance = EqualityProvenance (left_source, right_source)}
    in theorem end

  fun length_pair dest fact =
    let val (left, right) = dest (Thm.concl fact)
    in (length_operand left, length_operand right) end

  fun split law endpoints record equality guard rev =
    let
      val (left, right) = length_pair
        (if law = ConcatSplit then dest_eq o dest_neg
         else intSyntax.dest_greater) guard
      val carrier = carrier (Term.type_of left)
      val reverse = direction rev
      val (left_word, right_word) = dest_eq (Thm.concl equality)
      val (left_source, right_source) = endpoints ()
      val source = selected_source carrier reverse
      val left_source = source left_source left_word left
      val right_source = source right_source right_word right
      val edge = edge_result carrier reverse
      val longer = edge left_source right_source unknown_source
      val alternative =
        if law = ConcatSplit then
          ApplicationProvenance ("or",
            [longer, edge right_source left_source unknown_source])
        else longer
      val provenance = ConjunctionProvenance
        (RecoveredConjunction, [alternative, unknown_source, unknown_source])
    in
      record_checked record provenance (apply (schema law carrier reverse)
        [edge_equality carrier reverse equality left right, guard])
    end

  fun nonzero_length th = length_operand (lhs (dest_neg (Thm.concl th)))

  fun csplit endpoints record equality guard rev =
    let
      val left = nonzero_length guard
      val carrier = carrier (Term.type_of left)
      val reverse = direction rev
      val (left_word, right_word) = dest_eq (Thm.concl equality)
      val (left_source, right_source) = endpoints ()
      val (right, right_source) =
        case parts_with_sources carrier right_source right_word of
          [] => raise ERR "concat_csplit" "expected a singleton edge"
        | parts => first reverse parts
      val left_source = selected_source carrier reverse
        left_source left_word left
      val single = SmtSeqEquations.prove_length_bound []
        (mk_eq (length carrier right, one))
      val provenance = edge_result carrier reverse
        left_source right_source unknown_source
    in
      record_checked record provenance
        (apply (schema ConcatCsplit carrier reverse)
          [edge_equality carrier reverse equality left right,
           Thm.CONJ guard single])
    end

  fun literal_items (carrier as {string, dest, ...} : carrier) tm =
    if string then
      let val (operator, items) = Term.dest_comb tm in
        if Term.same_const operator string_ctor then
          #1 (listSyntax.dest_list items)
        else raise ERR "literal_items" "expected a String literal"
      end
    else
      case Lib.total listSyntax.dest_list tm of
        SOME (items, _) => items
      | NONE =>
          let val (left, right) = dest tm
          in literal_items carrier left @ literal_items carrier right end

  fun make_literal (carrier as {string, ...} : carrier) items =
    if string then
      Term.mk_comb (string_ctor, listSyntax.mk_list (items, numSyntax.num))
    else
      join carrier (List.map (fn x =>
        listSyntax.mk_list ([x], Term.type_of x)) items)

  fun cprop endpoints record equality guard rev =
    let
      val left = nonzero_length guard
      val carrier = carrier (Term.type_of left)
      val {mk, dest, ...} = carrier
      val reverse = direction rev
      fun orient xs = if reverse then List.rev xs else xs
      fun attach x y = if reverse then mk (y, x) else mk (x, y)
      val (source, target) = dest_eq (Thm.concl equality)
      val (left_source, right_source) = endpoints ()
      val adjacent = orient (parts_with_sources carrier left_source source)
      val constants = orient (parts_with_sources carrier right_source target)
      val (left_source, next, constant) =
        case (adjacent, constants) of
          ((head, occurrence) :: (next, _) :: _, (constant, _) :: _) =>
            (if Term.aconv head left then occurrence else unknown_source,
             next, constant)
        | _ => raise ERR "concat_cprop" "expected adjacent constants"
      val fixed = orient (literal_items carrier constant)
      val after = orient (literal_items carrier next)
      fun compatible (x :: xs) (y :: ys) =
            Term.aconv x y andalso compatible xs ys
        | compatible _ _ = true
      fun overlap shift rest =
        if compatible rest after then shift else overlap (shift + 1) (tl rest)
      val count =
        case fixed of
          _ :: rest => overlap 1 rest
        | [] => raise ERR "concat_cprop" "expected a nonempty edge literal"
      val canonical = edge_equality carrier reverse equality left constant
      val (_, target) = dest_eq (Thm.concl canonical)
      val (a, b) = dest target
      val rest = if reverse then a else b
      fun literal items = make_literal carrier (orient items)
      fun align d =
        let
          val prefix = literal (List.take (fixed, d))
          val suffix = literal (List.drop (fixed, d))
          val eq = prove_equation []
            (mk_eq (target, attach prefix (attach suffix rest)))
        in (prefix, Thm.TRANS canonical eq) end
      fun numeral n = intSyntax.term_of_int (Arbint.fromInt n)
      fun excludes shift =
        let
          val (prefix, eq) = align shift
          val length_eq = mk_eq (length carrier left, numeral shift)
          val cut = prove_equation [eq, Thm.ASSUME length_eq]
            (mk_eq (left, prefix))
          val absurd = prove_equation [canonical, cut] F
        in Thm.NOT_INTRO (Thm.DISCH length_eq absurd) end
      val (prefix, eq) = align count
      val enough = SmtSeqEquations.prove_length_bound
        (guard :: List.tabulate (count - 1, fn n => excludes (n + 1)))
        (intSyntax.mk_geq (length carrier left, length carrier prefix))
      val prefix_source =
        if #string carrier then AtomicProvenance
        else if count = 1 then unknown_source
        else ApplicationProvenance
          (concat_head carrier, List.tabulate (count, fn _ => unknown_source))
      val provenance = edge_result carrier reverse
        left_source prefix_source unknown_source
    in
      record_checked record provenance
        (apply (schema ConcatCprop carrier reverse) [eq, enough])
    end

  fun witness sort n id =
    let
      val ty = Term.type_of sort
      val carrier = carrier ty
      val _ = if intSyntax.is_int_literal n then ()
              else raise ERR "exists_string_length" "expected literal length"
      val law = schema ExistsStringLength carrier false
      val typed = if #string carrier then law else
        Thm.INST_TYPE
          [{redex = Type.alpha, residue = listSyntax.dest_list_type ty}] law
      val fact = intLib.ARITH_PROVE (intSyntax.mk_leq (zero, n))
    in Thm.MP (Drule.SPECL [n, id] typed) fact end

  fun ext fact =
    let
      val ty = Term.type_of (lhs (dest_neg (Thm.concl fact)))
    in apply (schema StringExt (carrier ty) false) [fact] end

  fun decomposition_subject
        [_, ApplicationProvenance (">=",
          [ApplicationProvenance (name, [source]), _])] =
        if name = "str.len" orelse name = "seq.len" then source
        else unknown_source
    | decomposition_subject _ = unknown_source

  fun unit_operand (ApplicationProvenance ("seq.unit", [operand])) = operand
    | unit_operand _ = unknown_source

  (* The guarded cases below are the bounds in programs.Strings.eo.
     Guard discharge uses only the ordinary facts about lengths. *)
  fun side take tm =
    let val (_, result) = strip_imp tm
    in take (intSyntax.dest_leq result) end

  val lower = side #2
  val upper = side #1

  fun bounds_for tm =
    let
      val (opn, _) = strip_comb tm
      fun named name tm =
        Term.is_const tm andalso #Name (Term.dest_thy_const tm) = name
      fun length_cases word =
        let val (head, _) = strip_comb word in
          if named "smtstr_substr" head then
            [(lower, str_extract_len_count_lower),
             (upper, str_extract_len_count_upper),
             (upper, str_extract_len_source_upper),
             (lower, str_extract_len_remaining_lower),
             (upper, str_extract_len_remaining_upper)]
          else if named "smt_seq_extract" head then
            [(lower, seq_extract_len_count_lower),
             (upper, seq_extract_len_count_upper),
             (upper, seq_extract_len_source_upper),
             (lower, seq_extract_len_remaining_lower),
             (upper, seq_extract_len_remaining_upper)]
          else if named "smtstr_replace" head then
            [(lower, str_replace_len_source_lower),
             (upper, str_replace_len_source_upper),
             (upper, str_replace_len_sum_upper),
             (lower, str_replace_len_diff_lower)]
          else if named "smt_seq_replace" head then
            [(lower, seq_replace_len_source_lower),
             (upper, seq_replace_len_source_upper),
             (upper, seq_replace_len_sum_upper),
             (lower, seq_replace_len_diff_lower)]
          else if named "smtstr_from_int" head then
            [(upper, str_from_int_len_positive_upper),
             (upper, str_from_int_len_upper),
             (lower, str_from_int_len_lower)]
          else []
        end
    in
      case Lib.total length_operand tm of
        SOME word => length_cases word
      | NONE =>
          if named "smtstr_indexof" opn then
            [(lower, str_indexof_lower), (upper, str_indexof_source_upper),
             (upper, str_indexof_remaining_upper)]
          else if named "smt_seq_indexof" opn then
            [(lower, seq_indexof_lower), (upper, seq_indexof_source_upper),
             (upper, seq_indexof_remaining_upper)]
          else if named "smtstr_to_int" opn then [(lower, str_to_int_lower)]
          else []
    end

  fun subterms root =
    let
      val terms = ref []
      val () = SmtResource.app_dag (fn tm => terms := tm :: !terms) root
    in !terms end

  fun literal_length tm =
    let
      val word = length_operand tm
      val (head, _) = strip_comb word
    in
      if Term.same_const head string_ctor andalso null (Term.free_vars word)
      then bossLib.EVAL tm
      else raise ERR "literal_length" "expected a String literal"
    end

  fun distinct_facts facts =
    let
      fun add (fact, (seen, out)) =
        let val tm = Thm.concl fact in
          if HOLset.member (seen, tm) then (seen, out)
          else (HOLset.add (seen, tm), fact :: out)
        end
    in
      List.rev (#2 (List.foldl add (HOLset.empty Term.compare, []) facts))
    end

  (* Keep lengths of shared words as arithmetic atoms. Each checked
     equation describes only one concatenation or list constructor. *)
  fun length_facts target =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val facts = ref []
      fun record th = facts := th :: !facts
      fun visit (kind : carrier) word =
        if SmtPointerTable.mark seen word then
          let
            val tm = length kind word
            fun equation law = record (Drule.PART_MATCH lhs law tm)
            val () = record (Drule.PART_MATCH lower
              (if #string kind then smtstringTheory.smtstr_len_nonnegative
               else seq_length_lower) tm)
          in
            case Lib.total (#dest kind) word of
              SOME (left, right) =>
                (equation (if #string kind then
                   smtstringTheory.smtstr_len_concat else seq_length_append);
                 visit kind left; visit kind right)
            | NONE =>
                if #string kind then Option.app record (Lib.total
                  literal_length tm)
                else
                  case Lib.total listSyntax.dest_cons word of
                    SOME (_, rest) =>
                      (equation seq_length_cons; visit kind rest)
                  | NONE =>
                      if listSyntax.is_null word then equation seq_length_nil
                      else ()
          end
        else ()
      fun inspect tm =
        case Lib.total length_operand tm of
          SOME word => visit (carrier (Term.type_of word)) word
        | NONE => ()
      val () = SmtResource.app_dag inspect target
    in !facts end

  val orient_order = SmtReplayCanon.dag_orientation_conv
    (Conv.REWR_CONV integerTheory.int_ge)

  fun prove_arithmetic solve facts goal =
    let
      val target = list_mk_imp (List.map Thm.concl facts, goal)
      val premises = distinct_facts (facts @ length_facts target)
      val formula = list_mk_imp (List.map Thm.concl premises, goal)
      val normalized = orient_order formula
      val proof = solve (rhs (Thm.concl normalized))
    in Drule.LIST_MP premises (Thm.EQ_MP (Thm.SYM normalized) proof) end

  fun solve_length tm =
    SmtArithProve.prove_projected_linear tm
    handle e as Feedback.HOL_ERR _ =>
      if Library.is_nonlinear tm then
        let
          fun scalar atom = Lib.can length_operand atom orelse
                            not (null (bounds_for atom))
        in Library.prove_abstracting_atoms SmtArithProve.prove
             (List.filter scalar (subterms tm)) tm end
      else raise e

  val prove_base = prove_arithmetic solve_length []
  val prove_with_bounds = prove_arithmetic solve_length

  fun length_bounds terms =
    let
      fun discharge theorem =
        if is_imp (Thm.concl theorem) then
          let val (guard, _) = dest_imp (Thm.concl theorem)
          in Thm.MP theorem (prove_base guard) end
        else theorem
      fun bound tm (pick, schema) =
        Lib.total (discharge o (fn law => Drule.PART_MATCH pick law tm))
          schema
    in List.concat (List.map (fn tm =>
         List.mapPartial (bound tm) (bounds_for tm)) terms) end

  fun nonnegative tm =
    let val (n, z) = intSyntax.dest_geq tm in
      if Term.aconv z zero then n
      else raise ERR "nonnegative" "expected comparison against zero"
    end

  fun arith_entail approximation equation =
    let
      val (left, right) = dest_eq equation
      val n = nonnegative left
      val terms = subterms equation
    in
      if approximation then
        let
          val m = nonnegative right
          val right_proof = prove_base right
          val relation = intSyntax.mk_geq (n, m)
          val relation_proof =
            prove_with_bounds (length_bounds terms) relation
          val left_proof = prove_with_bounds [relation_proof, right_proof] left
        in Thm.TRANS (Drule.EQT_INTRO left_proof)
             (Thm.SYM (Drule.EQT_INTRO right_proof))
        end
      else if Term.aconv right T then Drule.EQT_INTRO (prove_base left)
      else raise ERR "arith_entail" "expected equality to true"
    end

  val count_const = Term.prim_mk_const {Thy = "cpcString", Name = "cpc_count"}
  val rep_const = Term.prim_mk_const {Thy = "smtstring", Name = "smtstr_rep"}
  val string_contains =
    Term.prim_mk_const {Thy = "smtstring", Name = "smtstr_contains"}
  val seq_contains =
    Term.prim_mk_const {Thy = "rich_list", Name = "IS_SUBLIST"}

  fun word_parts ty root =
    let
      val found = ref []
      val () = SmtResource.app_dag (fn tm =>
        if Term.type_of tm = ty then found := tm :: !found else ()) root
    in !found end

  fun count_test x tm =
    let
      val (a, b) = dest_eq tm
      val () = if Term.aconv a x then ()
               else raise ERR "count_test" "expected a comparison with x"
    in
      if Term.aconv a b then Drule.EQT_INTRO (Thm.REFL a)
      else Drule.EQF_INTRO (SmtStepProve.prove [] (mk_neg tm))
    end

  val cond_rewrites = Conv.FIRST_CONV (List.map Conv.REWR_CONV
    (Drule.CONJUNCTS (Drule.SPEC_ALL boolTheory.COND_CLAUSES)))

  fun count_cond x =
    Conv.THENC
      (Conv.RATOR_CONV (Conv.RATOR_CONV (Conv.RAND_CONV (count_test x))),
       cond_rewrites)

  fun count_bounds (kind : carrier) x word =
    let
      val is_string = #string kind
      val items = if is_string then Term.mk_comb (rep_const, word) else word
      val tm = list_mk_icomb (count_const, [x, items])
      fun equation law = Drule.PART_MATCH lhs law tm
      fun bound law = Drule.PART_MATCH upper law tm
      fun operation () =
        let val (operator, _) = strip_comb word in
          case Lib.total Term.dest_thy_const operator of
            SOME {Thy = "smtstring", Name = "smtstr_substr", ...} =>
              [bound cpc_str_count_extract_upper]
          | SOME {Thy = "smtstring", Name = "smtstr_replace", ...} =>
              [bound cpc_str_count_replace_upper]
          | SOME {Thy = "HolSmt", Name = "smt_seq_extract", ...} =>
              [bound cpc_count_extract_upper]
          | SOME {Thy = "HolSmt", Name = "smt_seq_replace", ...} =>
              [bound cpc_count_replace_upper]
          | _ => []
        end
      val related =
        if Lib.can (#dest kind) word then
          [equation (if is_string then cpc_str_count_append
                     else cpc_count_append)]
        else if is_string then
          if Lib.can (literal_items kind) word then [bossLib.EVAL tm]
          else operation ()
        else if listSyntax.is_cons word then
          [Conv.CONV_RULE (Conv.RAND_CONV (Conv.LAND_CONV
             (Conv.TRY_CONV (count_cond x)))) (equation cpc_count_cons)]
        else if listSyntax.is_null word then [equation cpc_count_nil]
        else operation ()
    in Drule.PART_MATCH lower cpc_count_nonnegative tm :: related end

  fun multiset equation =
    let
      val (contains, falsity) = dest_eq equation
      val (operator, operands) = strip_comb contains
      val (haystack, needle) =
        case operands of
          [haystack, needle] => (haystack, needle)
        | _ => raise ERR "multiset" "expected a binary contains predicate"
      val ty = Term.type_of haystack
      val kind = carrier ty
      val is_string = #string kind
      val () = if Term.aconv falsity F andalso Term.same_const operator
          (if is_string then string_contains else seq_contains)
        then () else raise ERR "multiset" "expected contains = false"
      val parts = word_parts ty contains
      val needle_parts = word_parts ty needle
      fun items word =
        if is_string then
          (case Lib.total (literal_items kind) word of
             SOME xs => xs
           | NONE => [])
        else
          case Lib.total listSyntax.dest_cons word of
            SOME (item, _) => [item]
          | NONE => []
      fun collect (word, seen) =
        List.foldl (fn (x, xs) => HOLset.add (xs, x)) seen (items word)
      val candidates =
        HOLset.listItems (List.foldl collect
          (HOLset.empty Term.compare) needle_parts)
      val law = Drule.SPEC_ALL
        (if is_string then cpc_str_count_contains
         else Thm.INST_TYPE
           [{redex = Type.alpha, residue = listSyntax.dest_list_type ty}]
           cpc_count_contains)
      val (pattern, inequality) = dest_imp (Thm.concl law)
      val pattern_source = Term.rand (Term.rator pattern)
      val pattern_needle = Term.rand pattern
      val pattern_item = Term.rand (Term.rator
        (#1 (intSyntax.dest_leq inequality)))
      val assumption = Thm.ASSUME contains
      fun refute x =
        let
          val bound = Thm.MP (Thm.INST
            [{redex = pattern_item, residue = x},
             {redex = pattern_source, residue = haystack},
             {redex = pattern_needle, residue = needle}] law) assumption
          val facts = bound :: List.concat
            (List.map (count_bounds kind x) parts)
          val formula = list_mk_imp (List.map Thm.concl facts, F)
          fun is_count tm =
            case strip_comb tm of
              (head, [_, _]) => Term.same_const head count_const
            | _ => false
          fun solve scalar = SmtResource.or_else
            (fn () => SmtArithProve.prove_projected_linear scalar)
            (fn () => SmtArithProve.prove scalar)
          val proof = Library.prove_abstracting_atoms solve
            (List.filter is_count (subterms formula)) formula
        in Drule.LIST_MP facts proof end
      val absurd = Lib.tryfind refute candidates
    in Drule.EQF_INTRO (Thm.NOT_INTRO (Thm.DISCH contains absurd)) end

  fun overlap law equation =
    let
      val (_, operands) = strip_comb (lhs equation)
      val subject =
        case operands of
          s :: _ => carrier (Term.type_of s)
        | [] => raise ERR "overlap" "expected a contains, indexof or replace"
      val instance = Drule.PART_MATCH (#2 o dest_imp)
        (schema law subject false) equation
      val (condition, _) = dest_imp (Thm.concl instance)
      val () = if null (Term.free_vars condition) then ()
               else raise ERR "overlap" "expected literal overlap endpoints"
    in Thm.MP instance (Drule.EQT_ELIM (bossLib.EVAL condition)) end

  fun prove law {premise_sources, record_result} premises args =
    let
      fun endpoints () = concat_endpoints (premise_sources ())
    in
      case (law, premises, args) of
        (StringLengthNonEmpty, [fact], []) =>
          let
            val ty = Term.type_of (lhs (dest_neg (Thm.concl fact)))
          in apply (schema law (carrier ty) false) [fact] end
      | (ConcatEq, [equation], [rev]) =>
          concat_eq endpoints record_result equation (direction rev)
      | (ConcatCsplit, [equation, guard], [rev]) =>
          csplit endpoints record_result equation guard rev
      | (ConcatSplit, [equation, guard], [rev]) =>
          split law endpoints record_result equation guard rev
      | (ConcatLprop, [equation, guard], [rev]) =>
          split law endpoints record_result equation guard rev
      | (ConcatCprop, [equation, guard], [rev]) =>
          cprop endpoints record_result equation guard rev
      | (StringDecompose, [positive, bound], [rev]) =>
          let
            val (len, _) = intSyntax.dest_geq (Thm.concl bound)
            val carrier = carrier (Term.type_of (length_operand len))
            val positive = Conv.CONV_RULE
              (Conv.REWR_CONV integerTheory.int_ge) positive
            val split = EqualityProvenance
              (decomposition_subject (premise_sources ()),
               concat_node carrier unknown_source unknown_source)
            val provenance = ConjunctionProvenance
              (RecoveredConjunction, [split, unknown_source])
          in
            record_checked record_result provenance
              (apply (schema law carrier (direction rev)) [positive, bound])
          end
      | (ExistsStringLength, [], [sort, n, id]) => witness sort n id
      | (StringCodeInj, [], [t, s]) => Drule.SPECL [t, s] str_code_inj
      | (StringSeqUnitInj, [fact], []) =>
          let
            val (left, right) = endpoints ()
            val provenance = EqualityProvenance
              (unit_operand left, unit_operand right)
          in record_checked record_result provenance (apply seq_unit_inj [fact])
          end
      | (StringExt, [fact], []) => ext fact
      | (ArithStringPredEntail, [], [equation]) => arith_entail false equation
      | (ArithStringPredSafeApprox, [], [equation]) =>
          arith_entail true equation
      | (StringContainsMultisetSubset, [], [equation]) => multiset equation
      | (StringOverlapSplitContains, [], [equation]) =>
          overlap law equation
      | (StringOverlapEndpointsContains, [], [equation]) =>
          overlap law equation
      | (StringOverlapEndpointsIndexof, [], [equation]) =>
          overlap law equation
      | (StringOverlapEndpointsReplace, [], [equation]) =>
          overlap law equation
      | _ => raise ERR "prove" "unexpected premises or arguments"
    end
end
