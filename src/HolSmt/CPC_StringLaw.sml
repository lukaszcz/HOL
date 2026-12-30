(* Copyright (c) 2026 The HOL4 contributors. *)

structure CPC_StringLaw :> CPC_StringLaw =
struct
  open CPC_Proof boolSyntax CPC_Concat cpcStringTheory

  val ERR = Feedback.mk_HOL_ERR "CPC_StringLaw"
  val one = intSyntax.one_tm

  fun directed seq seq_rev str str_rev = [[seq, str], [seq_rev, str_rev]]

  fun schemas ConcatCsplit =
        directed seq_csplit seq_csplit_rev str_csplit str_csplit_rev
    | schemas ConcatSplit =
        directed seq_split seq_split_rev str_split str_split_rev
    | schemas ConcatLprop =
        directed seq_lprop seq_lprop_rev str_lprop str_lprop_rev
    | schemas StringDecompose =
        directed seq_decompose seq_decompose_rev str_decompose
          str_decompose_rev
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
    Drule.MATCH_MP (Rewrite.PURE_REWRITE_RULE [boolTheory.LET_THM] consequent)
      (Drule.LIST_CONJ facts)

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

  fun csplit arities equality guard rev =
    let
      val left = nonzero_length guard
      val carrier = carrier (Term.type_of left)
      val reverse = direction rev
      val right_word = rhs (Thm.concl equality)
      val pieces = components carrier (#2 (arities ())) right_word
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

  fun prove law arities premises args =
    case (law, premises, args) of
      (ConcatCsplit, [equation, guard], [rev]) =>
        csplit arities equation guard rev
    | (ConcatSplit, [equation, guard], [rev]) =>
        split law equation guard rev
    | (ConcatLprop, [equation, guard], [rev]) =>
        split law equation guard rev
    | (StringDecompose, [positive, bound], [rev]) =>
        let
          val (len, _) = intSyntax.dest_geq (Thm.concl bound)
          val carrier = carrier (Term.type_of (length_operand len))
          val positive = Conv.CONV_RULE
            (Conv.REWR_CONV integerTheory.int_ge) positive
        in apply (schema law carrier (direction rev)) [positive, bound] end
    | _ => raise ERR "prove" "unexpected premises or arguments"
end
