(* Copyright (c) 2026 The HOL4 developers. See COPYRIGHT for details. *)

(* A word given as an explicit list of its bits, [bitstring$v2w]. *)

structure SmtListedBits :> SmtListedBits =
struct

  open HolKernel

  (* GENLIST_CONV applies its callback inside the base equation too.
     Reduce generated element applications; preserve that equation. *)
  fun element dimension term =
    if Term.is_comb term andalso Term.is_abs (Term.rator term) then
      Conv.THENC (Thm.BETA_CONV,
        simpLib.SIMP_CONV
          (simpLib.++ (boolSimps.bool_ss, numSimps.ARITH_ss))
          [dimension]) term
    else raise Conv.UNCHANGED

  fun whole_word word =
    let
      val index = wordsSyntax.dest_word_type (Term.type_of word)
      val dimension = fcpLib.DIMINDEX (fcpLib.index_to_num index)
      val unpacked = bitstringSyntax.mk_w2v word
      val opening = Conv.REWR_CONV bitstringTheory.w2v_def unpacked
      val length = Conv.RAND_CONV (Conv.REWR_CONV dimension)
        (boolSyntax.rhs (Thm.concl opening))
      val expanded = listLib.GENLIST_CONV (element dimension)
        (boolSyntax.rhs (Thm.concl length))
      val bits = Thm.TRANS opening (Thm.TRANS length expanded)
      val identity = Drule.ISPEC word bitstringTheory.v2w_w2v
      val v2w = Term.rator (boolSyntax.lhs (Thm.concl identity))
    in
      Thm.TRANS (Thm.SYM (Thm.AP_TERM v2w bits)) identity
    end

  (* For one width: the variable of a whole-word law, or the variables of
     the listed bits, with the law over them. *)
  type schemas =
    {whole : (int, Term.term * Thm.thm) Redblackmap.dict ref,
     joined : (int, Term.term list * Thm.thm) Redblackmap.dict ref}

  fun new_schemas () : schemas =
    {whole = ref (Redblackmap.mkDict Int.compare),
     joined = ref (Redblackmap.mkDict Int.compare)}

  fun cached table width prove =
    case Redblackmap.peek (!table, width) of
      SOME schema => schema
    | NONE =>
        let val schema = prove ()
        in table := Redblackmap.insert (!table, width, schema); schema end

  fun word_type width =
    wordsSyntax.mk_word_type (fcpLib.index_type (Arbnum.fromInt width))

  (* [words], most significant first, concatenated as a balanced tree. *)
  fun concatenate [word] = word
    | concatenate words =
        let
          val half = List.length words div 2
          val word = wordsSyntax.mk_word_concat
            (concatenate (List.take (words, half)),
             concatenate (List.drop (words, half)))
        in
          Term.inst
            [wordsSyntax.dim_of word |->
               fcpLib.index_type (Arbnum.fromInt (List.length words))] word
        end

  fun joined_schema width =
    let
      val variables = List.tabulate (width, fn _ => Term.genvar Type.bool)
      val one = wordsSyntax.mk_wordii (1, 1)
      val zero = wordsSyntax.mk_wordii (0, 1)
      val listed = bitstringSyntax.mk_v2w
        (listSyntax.mk_list (variables, Type.bool),
         fcpLib.index_type (Arbnum.fromInt width))
      val joined = concatenate (List.map
        (fn variable => boolSyntax.mk_cond (variable, one, zero)) variables)
      val goal = boolSyntax.mk_eq (listed, joined)
      val law =
        case variables of
          (* a single bit is a conditional, which BBLAST_PROVE does not
             prove *)
          [variable] =>
            Tactical.prove (goal,
              Tactical.THEN (Tactic.BOOL_CASES_TAC variable,
                computeLib.EVAL_TAC))
        | _ => Library.contain_sat blastLib.BBLAST_PROVE goal
    in (variables, law) end

  (* The indices of the bits of a word of [width], most significant first. *)
  fun positions width =
    List.tabulate (width, fn i => numSyntax.term_of_int (width - 1 - i))

  (* The word of [bits], if they are all its bits in order. *)
  fun listed_word ty width bits =
    case Lib.total fcpSyntax.dest_fcp_index (List.last bits) of
      NONE => NONE
    | SOME (word, _) =>
        if Term.type_of word = ty andalso
           ListPair.allEq (fn (bit, i) =>
             Term.aconv bit (fcpSyntax.mk_fcp_index (word, i)))
             (bits, positions width)
        then SOME word else NONE

  fun conv (schemas : schemas) term =
    let
      val bits =
        case Lib.total (fst o listSyntax.dest_list o fst o
                        bitstringSyntax.dest_v2w) term of
          SOME (bits as _ :: _) => bits
        | _ => raise Conv.UNCHANGED
      val width = List.length bits
      val _ =
        if Lib.total wordsSyntax.size_of term = SOME (Arbnum.fromInt width)
        then () else raise Conv.UNCHANGED
    in
      case listed_word (Term.type_of term) width bits of
        SOME word =>
          let
            val (variable, law) = cached (#whole schemas) width (fn () =>
              let val variable = Term.genvar (word_type width)
              in (variable, whole_word variable) end)
          in
            Thm.INST [variable |-> word] law
          end
      | NONE =>
          let
            val (variables, law) = cached (#joined schemas) width
              (fn () => joined_schema width)
          in
            Thm.INST (ListPair.mapEq (op |->) (variables, bits)) law
          end
    end

end
