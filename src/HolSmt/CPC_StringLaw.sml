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
    | schemas _ = []

  fun handles law = not (null (schemas law))
  fun theorems law = List.concat (schemas law)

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

  fun arity source = Option.map (List.length o #2) (concat_source source)

  (* The parser associates the outer argument list to the left. Source
     arity keeps explicitly nested operands opaque. *)
  fun components ({dest, empty, ...} : carrier) arity tm =
    let
      fun take 1 tm rest = tm :: rest
        | take count tm rest =
            let val (left, right) = dest tm
            in take (count - 1) left (right :: rest) end
      fun spine tm rest =
        case Lib.total dest tm of
          SOME (left, right) => spine left (right :: rest)
        | NONE => tm :: rest
    in
      case arity of
        SOME count => take count tm []
      | NONE => if Term.aconv tm empty then [] else spine tm []
    end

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

  (* Pair the outer terms with their source occurrences before stripping
     either edge. A remaining singleton can expose its own concat boundary. *)
  fun concat_occurrence (carrier as {dest, empty, ...} : carrier) source tm =
    case concat_source source of
      SOME (head, operands) =>
        let val terms = components carrier (SOME (List.length operands)) tm
        in (head, ListPair.zip (terms, operands)) end
    | NONE =>
        let val head = if #string carrier then "str.++" else "seq.++" in
          if Term.aconv tm empty then (head, [])
          else if Lib.can dest tm then
            raise ERR "concat_eq" "missing source concatenation operands"
          else (head, [(tm, source)])
        end

  fun concat_eq endpoints record equality reverse =
    let
      val (left, right) = dest_eq (Thm.concl equality)
      val carrier = carrier (Term.type_of left)
      val (left_source, right_source) = endpoints ()
      val (left_head, left_parts) = concat_occurrence carrier left_source left
      val (right_head, right_parts) =
        concat_occurrence carrier right_source right
      val orient = if reverse then List.rev else fn xs => xs
      fun strip (l as (a, _) :: xs, r as (b, _) :: ys) =
            if Term.aconv a b then strip (xs, ys) else (l, r)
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

  fun split law equality guard rev =
    let
      val (left, right) = length_pair
        (if law = ConcatSplit then dest_eq o dest_neg
         else intSyntax.dest_greater) guard
      val carrier = carrier (Term.type_of left)
      val reverse = direction rev
    in
      apply (schema law carrier reverse)
        [edge_equality carrier reverse equality left right, guard]
    end

  fun nonzero_length th = length_operand (lhs (dest_neg (Thm.concl th)))

  fun csplit endpoints equality guard rev =
    let
      val left = nonzero_length guard
      val carrier = carrier (Term.type_of left)
      val reverse = direction rev
      val right_word = rhs (Thm.concl equality)
      val pieces = components carrier (arity (#2 (endpoints ()))) right_word
      val right =
        case (if reverse then List.rev pieces else pieces) of
          first :: _ => first
        | [] => raise ERR "concat_csplit" "expected a singleton edge"
      val single = SmtSeqEquations.prove_length_bound []
        (mk_eq (length carrier right, one))
    in
      apply (schema ConcatCsplit carrier reverse)
        [edge_equality carrier reverse equality left right,
         Thm.CONJ guard single]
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

  fun cprop endpoints equality guard rev =
    let
      val left = nonzero_length guard
      val carrier = carrier (Term.type_of left)
      val {mk, dest, ...} = carrier
      val reverse = direction rev
      val orient = if reverse then List.rev else fn xs => xs
      fun attach x y = if reverse then mk (y, x) else mk (x, y)
      val (source, target) = dest_eq (Thm.concl equality)
      val (left_source, right_source) = endpoints ()
      val adjacent = orient (components carrier (arity left_source) source)
      val constants = orient (components carrier (arity right_source) target)
      val (next, constant) =
        case (adjacent, constants) of
          (_ :: next :: _, constant :: _) => (next, constant)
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
    in
      apply (schema ConcatCprop carrier reverse) [eq, enough]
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

  fun prove law {concat_endpoints, record_concat} premises args =
    case (law, premises, args) of
      (StringLengthNonEmpty, [fact], []) =>
        let
          val ty = Term.type_of (lhs (dest_neg (Thm.concl fact)))
        in apply (schema law (carrier ty) false) [fact] end
    | (ConcatEq, [equation], [rev]) =>
        concat_eq concat_endpoints record_concat equation (direction rev)
    | (ConcatCsplit, [equation, guard], [rev]) =>
        csplit concat_endpoints equation guard rev
    | (ConcatSplit, [equation, guard], [rev]) =>
        split law equation guard rev
    | (ConcatLprop, [equation, guard], [rev]) =>
        split law equation guard rev
    | (ConcatCprop, [equation, guard], [rev]) =>
        cprop concat_endpoints equation guard rev
    | (StringDecompose, [positive, bound], [rev]) =>
        let
          val (len, _) = intSyntax.dest_geq (Thm.concl bound)
          val carrier = carrier (Term.type_of (length_operand len))
          val positive = Conv.CONV_RULE
            (Conv.REWR_CONV integerTheory.int_ge) positive
        in apply (schema law carrier (direction rev)) [positive, bound] end
    | (ExistsStringLength, [], [sort, n, id]) => witness sort n id
    | (StringCodeInj, [], [t, s]) => Drule.SPECL [t, s] str_code_inj
    | (StringSeqUnitInj, [fact], []) => apply seq_unit_inj [fact]
    | (StringExt, [fact], []) => ext fact
    | _ => raise ERR "prove" "unexpected premises or arguments"
end
