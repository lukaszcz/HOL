(* Copyright (c) 2009-2011 Tjark Weber. All rights reserved. *)

(* Proof reconstruction for Z3: parsing of Z3's proofs *)

structure Z3_ProofParser =
struct

  (* I tried to implement this parser in ML-Lex/ML-Yacc, but gave up
     on that -- mainly for two reasons: 1. The whole toolchain/build
     process gets more complicated. 2. Performance and memory usage of
     the generated parser were far from satisfactory (probably because
     my naive definition of the underlying grammar required the parser
     to maintain a large stack internally). *)

local

  local open HolSmtTheory smtstringz3Theory in end

  open Z3_Proof

  val ERR = Feedback.mk_HOL_ERR "Z3_ProofParser"
  val WARNING = Feedback.HOL_WARNING "Z3_ProofParser"

  (* Z3 numeral and bit-vector literal tokens. *)
  structure Literals =
  struct
    fun numeric token =
        let
          fun digits text = String.size text > 0 andalso
            List.all Char.isDigit (String.explode text)
          fun signed_integer text =
            if String.isPrefix "-" text then
              digits (String.extract (text, 1, NONE))
            else digits text
          val fields = String.fields (Lib.equal #"/") token
          val fraction =
            case fields of
              [numerator, denominator] =>
                signed_integer numerator andalso digits denominator
            | _ => false
          val negated = String.isPrefix "-" token andalso
            signed_integer token
        in
          if negated orelse fraction then
            let
              (* convert to a fraction, if it isn't already *)
              val n_fraction =
                if fraction then
                  token
                else
                  token ^ "/1"
              val (left, right) = Lib.pair_of_list
                (String.fields (Lib.equal #"/") n_fraction)
              val numerator = Arbint.fromString left
              val denominator = Arbint.fromString right
            in
              if denominator = Arbint.one then
                realSyntax.term_of_int numerator
              else
                realSyntax.mk_div (realSyntax.term_of_int numerator,
                  realSyntax.term_of_int denominator)
            end
          else
            SmtLib_Theories.decline "<z3_builtin_dict._>"
              "not a negated numeral or fraction"
        end

    fun word token =
        if String.size token > 2 andalso String.isPrefix "bv" token andalso
           Char.isDigit (String.sub (token, 2)) andalso
           String.isSubstring "[" token then
          let
            val args = String.extract (token, 2, NONE)
            val (value, args) =
              Lib.pair_of_list (String.fields (Lib.equal #"[") args)
            val (size, args) = Lib.pair_of_list (String.fields (Lib.equal #"]")
              args)
            val _ = args = "" orelse
              SmtLib_Theories.decline "<z3_builtin_dict._>"
                "not a bit-vector constant"
            val value = Library.parse_arbnum value
            val size = Library.parse_arbnum size
          in
            wordsSyntax.mk_word (value, size)
          end
        else
          SmtLib_Theories.decline "<z3_builtin_dict._>"
            "not a bit-vector constant"

  end

  (* Proof-local constructors over bounded schematic operands. *)
  structure Constructors =
  struct
    type callback = string -> Term.term list -> Term.term list -> Term.term
    val equality : callback = SmtLib_Theories.chainable
      (SmtLib_Theories.same_type_binary SmtRegLanProve.proof_equality)
    val xor = SmtLib_Theories.typed_binary Type.bool
      (boolSyntax.mk_neg o boolSyntax.mk_eq)
    val entries : (string * callback) list =
      [("iff", SmtLib_Theories.K_zero_two boolSyntax.mk_eq),
       ("implies", SmtLib_Theories.K_zero_two boolSyntax.mk_imp),
       ("~", SmtLib_Theories.K_zero_two boolSyntax.mk_eq),
       ("~", SmtLib_Theories.K_zero_one
         (SmtLib_Theories.typed_unary intSyntax.int_ty intSyntax.mk_negated)),
       ("~", SmtLib_Theories.K_zero_one
         (SmtLib_Theories.typed_unary realSyntax.real_ty
           realSyntax.mk_negated)),
       ("mkbv", SmtLib_Theories.K_zero_list (fn values =>
         bitstringSyntax.mk_v2w
           (listSyntax.mk_list (List.rev values, Type.bool),
            fcpSyntax.mk_int_numeric_type (List.length values)))),
       ("carry", SmtLib_Theories.K_zero_three (fn (a, b, c) =>
         boolSyntax.list_mk_disj [boolSyntax.mk_conj (a, b),
           boolSyntax.mk_conj (a, c), boolSyntax.mk_conj (b, c)])),
       ("xor3", SmtLib_Theories.K_zero_three (fn (a, b, c) =>
         xor (xor (a, b), c)))]
  end

  (* Type/index-only Z3 FP constructors. *)
  structure FpConstructors =
  struct
    fun z3_is_smtfp_type ty =
      let val {Thy, Tyop, ...} = Type.dest_thy_type ty
      in Thy = "smtfloat" andalso Tyop = "smtfp" end
      handle Feedback.HOL_ERR _ => false

    fun z3_is_rounding_type ty =
      Type.compare (ty, SmtLib_Theories.rounding_mode_ty) = EQUAL

    fun z3_expect_word_width name width tm =
      let
        val actual = fcpLib.index_to_num (wordsSyntax.dim_of tm)
      in
        if actual = Arbnum.fromInt width then ()
        else SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
          (Int.toString width ^ "-bit bit-vector expected")
      end
      handle Feedback.HOL_ERR _ =>
        SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
          (Int.toString width ^ "-bit bit-vector expected")

    fun z3_smtfp_packed_type x =
      let
        val {Thy, Tyop, Args, ...} =
          Type.dest_thy_type (Term.type_of x)
        val _ = Thy = "smtfloat" andalso Tyop = "smtfp" orelse
          SmtLib_Theories.decline "<z3_builtin_dict.bv_wrap>"
            "FloatingPoint or RoundingMode operand expected"
        val (significand_index, exponent_index) = Lib.pair_of_list Args
        val significand_width = fcpLib.index_to_num significand_index
        val exponent_width = fcpLib.index_to_num exponent_index
        val packed_width = Arbnum.plus1
          (Arbnum.+ (significand_width, exponent_width))
      in
        wordsSyntax.mk_word_type (fcpLib.index_type packed_width)
      end

    fun z3_positive_word_index name width =
      let
        fun invalid () =
          SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
            (name ^ ": positive numeric bit-vector width index expected")
      in
        ((let val value = SmtLib_Theories.natural_of_index width in
            if Arbnum.compare (value, Arbnum.zero) = GREATER then
              fcpLib.index_type value
            else invalid ()
          end)
         handle Interrupt => raise Interrupt
              | _ => invalid ())
      end

    fun z3_bv_wrap x =
      if z3_is_smtfp_type (Term.type_of x) then
        SmtLib_Theories.smtfloat_app_result "smtfp_pack_bv"
          (z3_smtfp_packed_type x) [x]
      else if z3_is_rounding_type (Term.type_of x) then
        SmtLib_Theories.smtfloat_app "smtfp_pack_rounding" [x]
      else
        SmtLib_Theories.decline "<z3_builtin_dict.bv_wrap>"
          "FloatingPoint or RoundingMode operand expected"

    fun z3_bv2rm name bits =
      let val _ = z3_expect_word_width name 3 bits in
        SmtLib_Theories.smtfloat_app "smtfp_unpack_rounding" [bits]
      end

    fun z3_fp_binary name hol_name (x, y) =
      if z3_is_smtfp_type (Term.type_of x) andalso
         Type.compare (Term.type_of x, Term.type_of y) = EQUAL then
        SmtLib_Theories.smtfloat_app hol_name [x, y]
      else
        SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
          "equal FloatingPoint operand sorts expected"

    fun z3_fp_to_bv_i name hol_name indices args =
      case (indices, args) of
        ([width], [mode, x]) =>
          if z3_is_rounding_type (Term.type_of mode) andalso
             z3_is_smtfp_type (Term.type_of x) then
            SmtLib_Theories.smtfloat_app_result hol_name
              (wordsSyntax.mk_word_type
                (z3_positive_word_index name width)) [mode, x]
          else
            SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
              "RoundingMode and FloatingPoint operands expected"
      | ([_], _) => SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
          "two arguments expected"
      | _ => SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
          "one bit-vector width index expected"

    fun z3_fp_to_real_i x =
      if z3_is_smtfp_type (Term.type_of x) then
        SmtLib_Theories.smtfloat_app "smtfp_to_real" [x]
      else
        SmtLib_Theories.decline "<z3_builtin_dict.fp.to_real_I>"
          "FloatingPoint operand expected"

    val z3_hi_fp_unspecified_diagnostic =
      "Z3_FPA2BV_HI_FP_UNSPECIFIED_UNSUPPORTED"

    fun z3_hi_fp_unspecified _ _ _ =
      (* Z3 4.11.2 source evidence: [hi_fp_unspecified] occurs only as the
         Boolean fpa2bv/fpa rewriter parameter in [*_rewriter_params.pyg] and
         is never declared by [fpa_decl_plugin] as an AST term.  The proof
         inventory for pinned Z3 4.11.2, 4.12.4, 4.13.0, 4.14.1 and 4.15.3 --
         all in-tree proof fixtures plus the HOLSMT_VALIDATION_DIR corpus --
         contains zero occurrences of the token as a proof term.  It therefore
         has no term type or HOL denotation to reconstruct.  Keep the exact
         token enumerated so it cannot fall through to the proof catch-all. *)
      SmtLib_Theories.decline "<z3_builtin_dict.hi_fp_unspecified>"
        (z3_hi_fp_unspecified_diagnostic ^
         ": Z3 configuration parameter is not a proof term")

    type callback = string -> Term.term list -> Term.term list -> Term.term
    val entries : (string * callback) list =
      [("bv_wrap", SmtLib_Theories.K_zero_one z3_bv_wrap),
       ("rm", SmtLib_Theories.K_zero_one (z3_bv2rm "rm")),
       ("bv2rm", SmtLib_Theories.K_zero_one (z3_bv2rm "bv2rm")),
       ("fp.min_i", SmtLib_Theories.K_zero_two
         (z3_fp_binary "fp.min_i" "smtfp_min")),
       ("fp.max_i", SmtLib_Theories.K_zero_two
         (z3_fp_binary "fp.max_i" "smtfp_max")),
       ("fp.to_ubv_I", fn _ => z3_fp_to_bv_i "fp.to_ubv_I" "smtfp_to_ubv"),
       ("fp.to_sbv_I", fn _ => z3_fp_to_bv_i "fp.to_sbv_I" "smtfp_to_sbv"),
       ("fp.to_real_I", SmtLib_Theories.K_zero_one z3_fp_to_real_i),
       ("hi_fp_unspecified", z3_hi_fp_unspecified)]

  end

  (***************************************************************************)
  (* auxiliary functions                                                     *)
  (***************************************************************************)

  (* Z3 writes proof references as @x followed by decimal digits.
     The lexical environment supplies the internal ID. *)
  fun proof_reference name =
    String.isPrefix "@x" name andalso size name > 2 andalso
    List.all Char.isDigit (String.explode (String.extract (name, 2, NONE)))

  (***************************************************************************)
  (* parsing Z3 proofterms as terms                                          *)
  (***************************************************************************)

  (* Z3 proofterms are essentially encoded in SMT-LIB term syntax, so
     we re-use the SMT-LIB parser. *)

  (* LegacyDecimal limitation: the Z3 proof format does not syntactically
     separate a rule's
     premise proofterms from its final conclusion term.  The parser therefore
     parses proofterms and conclusion terms through one SMT-LIB term grammar,
     encoding proofterms with a private HOL type variable. If a conclusion
     uses a Z3 rule name, the shared grammar can parse that name as a proof
     rule before replay sees the conclusion.

     A format-level fix would make premises an explicit list, e.g. by
     parenthesizing the premises before the conclusion.  That is an upstream
     Z3 change; the legacy HOL-term encoding cannot remove the ambiguity on
     its own. *)

  val pt_ty = Type.gen_tyvar ()
  val pt_list_ty = listSyntax.mk_list_type pt_ty
  val th_lemma_metadata_ty = listSyntax.mk_list_type stringSyntax.string_ty

  fun zero_prems name =
    SmtLib_Theories.K_zero_one (Lib.curry Term.mk_comb (Term.mk_var
      (name, Type.--> (Type.bool, pt_ty))))

  fun one_prem name =
    SmtLib_Theories.K_zero_two (Lib.uncurry (Lib.curry Term.mk_comb o
      Lib.curry Term.mk_comb (Term.mk_var (name, boolSyntax.list_mk_fun
      ([pt_ty, Type.bool], pt_ty)))))

  fun two_prems name =
  let
    val t = Term.mk_var (name,
      boolSyntax.list_mk_fun ([pt_ty, pt_ty, Type.bool], pt_ty))
  in
    SmtLib_Theories.K_zero_three (fn (p1, p2, concl) =>
      Term.list_mk_comb (t, [p1, p2, concl]))
  end

  fun list_prems name =
    SmtLib_Theories.K_zero_list (Lib.uncurry (Lib.curry Term.mk_comb o
      (Lib.curry Term.mk_comb (Term.mk_var (name, boolSyntax.list_mk_fun
      ([pt_list_ty, Type.bool], pt_ty))))) o
      Lib.apfst (Lib.C (Lib.curry listSyntax.mk_list) pt_ty) o Lib.front_last)

  fun th_lemma_normalize_index_string s =
  let
    val n = String.size s
    fun all_digits_until limit i =
      i >= limit orelse
      (Char.isDigit (String.sub (s, i)) andalso
       all_digits_until limit (i + 1))
    val int_suffix =
      n > 1 andalso String.sub (s, n - 1) = #"i" andalso
      (all_digits_until (n - 1) 0 orelse
       (n > 2 andalso
        (String.sub (s, 0) = #"-" orelse String.sub (s, 0) = #"~") andalso
        all_digits_until (n - 1) 1))
  in
    if int_suffix then String.substring (s, 0, n - 1) else s
  end

  fun th_lemma_index_to_string tm =
    th_lemma_normalize_index_string (Arbint.toString (intSyntax.int_of_term tm))
    handle Feedback.HOL_ERR _ =>
      th_lemma_normalize_index_string (Lib.fst (Term.dest_var tm))
      handle Feedback.HOL_ERR _ =>
        th_lemma_normalize_index_string (Library.term_to_string tm)

  fun th_lemma_metadata_of_index_terms indices =
    case List.map th_lemma_index_to_string indices of
      theory :: subkind :: rest =>
        mk_th_lemma_metadata (theory, SOME subkind, rest)
    | theory :: [] =>
        mk_th_lemma_metadata (theory, NONE, [])
    | [] =>
        raise ERR "th_lemma_metadata_of_index_terms"
          "th-lemma rule has no theory index"

  fun th_lemma_metadata_term ({theory, subkind, indices}
      : th_lemma_metadata) =
    listSyntax.mk_list
      (List.map stringSyntax.fromMLstring
        (theory :: Option.getOpt (subkind, "") :: indices),
       stringSyntax.string_ty)

  fun tagged_application (make_head, result_type) args =
    let
      val rule_type = boolSyntax.list_mk_fun
        (List.map Term.type_of args, result_type)
    in Term.list_mk_comb (make_head rule_type, args) end

  fun proof_rule_term name =
    tagged_application (fn ty => Term.mk_var (name, ty), pt_ty)

  fun rule_conclusion name args =
    case args of
      [] => raise ERR "rule_conclusion"
        ("missing Boolean conclusion for Z3 proof rule '" ^ name ^ "'")
    | _ => Lib.front_last args

  fun checked_rule_conclusion name conclusion =
    if Term.type_of conclusion = Type.bool then conclusion
    else raise ERR "rule_conclusion"
      ("Z3 proof rule '" ^ name ^ "' conclusion is not Boolean")

  fun build_unregistered name premise conclusion args =
    let
      val (prems, final) = rule_conclusion name args
      val concl = checked_rule_conclusion name (conclusion final)
    in proof_rule_term name (List.map premise prems @ [concl]) end

  fun unregistered_rule name = build_unregistered name Lib.I Lib.I

  fun th_lemma_prems name metadata prems =
  let
    val (pts, concl) = Lib.front_last prems
    val t = Term.mk_var (name, boolSyntax.list_mk_fun
      ([th_lemma_metadata_ty, pt_list_ty, Type.bool], pt_ty))
  in
    Term.list_mk_comb (t, [th_lemma_metadata_term metadata,
      listSyntax.mk_list (pts, pt_ty), concl])
  end
  handle error as Feedback.HOL_ERR _ =>
    if Option.isSome (lookup_rule name) then raise error
    else unregistered_rule name prems

  fun list_args_zero_prems name =
    SmtLib_Theories.K_list_one (fn indices => fn term =>
      let
        val arg_types = List.map Term.type_of indices
        val fn_type = arg_types @ [Type.bool]
        val t = Term.mk_var (name, boolSyntax.list_mk_fun (fn_type, pt_ty))
        val args = indices @ [term]
      in
        Term.list_mk_comb (t, args)
      end)

  (* This function is used only to allow some symbols used as indices in indexed
     identifiers to be parsed (as terms) without the parser erroring out due to
     not having the symbols in the term dictionary. *)
  fun builtin_name name =
    SmtLib_Theories.K_zero_zero (Term.mk_var (name, Type.alpha))

  fun z3_leftassoc name make args =
    case args of
      first :: second :: rest =>
        List.foldl (fn (next, result) => make (result, next))
          (make (first, second)) rest
    | _ => SmtLib_Theories.decline ("<z3_builtin_dict." ^ name ^ ">")
        "at least two arguments expected"

  (***************************************************************************)
  (* Z3-internal Unicode-string symbols                                      *)
  (***************************************************************************)

  structure Seq = SmtLib_Theories.Seq_Extensions
  val z3_string_ty = SmtLib_Theories.UnicodeStrings.string_ty
  val z3_char_width = Arbnum.fromInt 18
  val z3_char_index_ty = fcpLib.index_type z3_char_width
  val z3_char_ty = wordsSyntax.mk_word_type z3_char_index_ty
  val z3_char_result_terms = ThreadCell.new (fn () => ([] : Term.term list))

  fun is_z3_char c =
    (case Lib.total boolSyntax.dest_cond c of
       SOME (_, then_tm, else_tm) =>
         is_z3_char then_tm andalso is_z3_char else_tm
     | NONE =>
         (case Lib.total boolSyntax.strip_comb c of
            SOME (head, _) =>
              List.exists (Term.aconv head) (!(z3_char_result_terms ()))
          | NONE => false))

  fun z3_char_to_num c = wordsSyntax.mk_w2n c

  fun z3_char_to_int c =
    if Type.compare (Term.type_of c, z3_char_ty) = EQUAL then
      Term.mk_comb (intSyntax.int_injection, z3_char_to_num c)
    else
      SmtLib_Theories.decline "<z3_string_dict.char.to_int>"
        "expected one Char argument"

  fun z3_num_to_char n =
    wordsSyntax.mk_n2w (n, z3_char_index_ty)

  fun z3_string_const name =
    Term.prim_mk_const {Thy = "smtstringz3", Name = name}

  fun z3_string_app name args =
    Term.list_mk_comb (z3_string_const name, args)

  val smtstring_app = SmtLib_Theories.smtstring_app
  val holsmt_app = Seq.holsmt_app
  val is_z3_string = Seq.is_string

  fun z3_result_type ty =
    case Lib.total Type.dom_rng ty of
      SOME (_, range) => z3_result_type range
    | NONE => ty

  fun z3_natural tm =
    numSyntax.mk_numeral (Arbint.toNat (intSyntax.int_of_term tm))

  fun z3_seq_unit_inv s =
    if is_z3_string s then
      z3_num_to_char (z3_string_app "seq_unit_inv" [s])
    else
      holsmt_app "smt_seq_nth" [s, intSyntax.zero_tm]

  fun z3_seq_pre (s, i) =
    if is_z3_string s then
      let
        val length = smtstring_app "smtstr_len" [s]
        val invalid = boolSyntax.mk_disj
          (intSyntax.mk_less (i, intSyntax.zero_tm),
           intSyntax.mk_less (length, i))
      in
        boolSyntax.mk_cond (invalid, s,
          smtstring_app "smtstr_substr" [s, intSyntax.zero_tm, i])
      end
    else
      let
        val index = intSyntax.mk_Num i
        val invalid = boolSyntax.mk_disj
          (intSyntax.mk_less (i, intSyntax.zero_tm),
           numSyntax.mk_less (listSyntax.mk_length s, index))
      in
        boolSyntax.mk_cond (invalid, s, listSyntax.mk_take (index, s))
      end

  fun z3_seq_post (s, i) =
    if is_z3_string s then
      let val length = smtstring_app "smtstr_len" [s] in
        boolSyntax.mk_cond (intSyntax.mk_leq (i, intSyntax.zero_tm), s,
          smtstring_app "smtstr_substr" [s, i, length])
      end
    else
      boolSyntax.mk_cond (intSyntax.mk_leq (i, intSyntax.zero_tm), s,
        listSyntax.mk_drop (intSyntax.mk_Num i, s))

  fun z3_same_index expected actual =
    Term.same_const expected actual orelse Term.aconv expected actual

  fun z3_indexed_unary name make =
    let val marker = z3_string_const name
    in
      fn _ => fn indices => fn args =>
        case (indices, args) of
          ([], []) => marker
        | ([], [x]) => make x
        | ([index], [x]) =>
            if z3_same_index marker index then make x
            else SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
              "unexpected self index"
        | _ => SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
            "at most one self index and one argument expected"
    end

  fun z3_indexed_binary name make =
    let val marker = z3_string_const name
    in
      fn _ => fn indices => fn args =>
        case (indices, args) of
          ([], []) => marker
        | ([], [x, y]) => make (x, y)
        | ([index], [x, y]) =>
            if z3_same_index marker index then make (x, y)
            else SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
              "unexpected self index"
        | _ => SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
            "at most one self index and two arguments expected"
    end

  fun z3_indexed_unary_marker name make =
    let val marker = Term.mk_var (name, Type.alpha)
    in
      fn _ => fn indices => fn args =>
        case (indices, args) of
          ([], []) => marker
        | ([index], [x]) =>
            if Term.is_var index andalso
               Lib.fst (Term.dest_var index) = name then make x
            else SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
              "unexpected self index"
        | _ => SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
            "one self index and one argument expected"
    end

  fun z3_indexed_binary_marker name make =
    let val marker = Term.mk_var (name, Type.alpha)
    in
      fn _ => fn indices => fn args =>
        case (indices, args) of
          ([], []) => marker
        | ([], [x, y]) => make (x, y)
        | ([index], [x, y]) =>
            if z3_same_index marker index then make (x, y)
            else SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
              "unexpected self index"
        | _ => SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
          "at most one self index and two arguments expected"
    end

  fun z3_string_witness_specs version =
    let
      val common =
        ["seq.prefix.c", "seq.prefix.d", "seq.prefix.x",
         "seq.prefix.y", "seq.prefix.z",
         "str.<.c", "str.<.d", "str.<.x", "str.<.y", "str.<.z"]
      val names =
        case version of
          "4.11.2" => common
        | "4.12.4" => common @ ["seq.p.suffix"]
        | "4.13.0" => common @ ["seq.p.suffix"]
        | "4.14.1" => common @ ["seq.p.suffix"]
        | "4.15.3" => common @ ["seq.p.suffix"]
        | _ => raise ERR "z3_string_witness_specs"
            ("no pinned string-proof inventory for Z3 " ^ version)
      fun result_ty name =
        if String.isSuffix ".c" name orelse String.isSuffix ".d" name then
          z3_char_ty
        else z3_string_ty
      fun witness name =
        let
          val ty = boolSyntax.list_mk_fun
            ([z3_string_ty, z3_string_ty], result_ty name)
        in
          (name, Term.mk_var (name, ty))
        end
    in
      List.map witness names
    end

  fun z3_string_witness_entry (name, witness) =
    (name, fn _ => fn indices => fn args =>
      case (indices, args) of
        ([], []) => witness
      | ([index], [x, y]) =>
          if Term.aconv index witness then
            Term.list_mk_comb (witness, [x, y])
          else
            SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
              "unexpected self index"
      | _ => SmtLib_Theories.decline ("<z3_string_dict." ^ name ^ ">")
          "one self index and two arguments expected")

  fun z3_bits2char bits =
    let
      val zero = wordsSyntax.mk_word (Arbnum.zero, z3_char_width)
      fun add_bit ([], 18, sum) = sum
        | add_bit (bit :: rest, index, sum) =
            let
              val weight = wordsSyntax.mk_word
                (Arbnum.pow (Arbnum.two, Arbnum.fromInt index),
                 z3_char_width)
              val contribution =
                boolSyntax.mk_cond (bit, weight, zero)
            in
              add_bit (rest, index + 1,
                wordsSyntax.mk_word_or (sum, contribution))
            end
        | add_bit _ = SmtLib_Theories.decline "<z3_string_dict.bits2char>"
            "exactly 18 Boolean arguments expected"
    in
      add_bit (bits, 0, zero)
    end

  (* Z3 treats String as (Seq Char), but `Char` and `(_ BitVec 18)` have
     the same HOL representation.  The parser preserves the lexical Char
     spelling long enough to select the separate `Seq Char` dictionary entry. *)
  fun z3_sequence_ty element = SmtLib_Theories.sequence_ty element

  val z3_string_seq_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "smtstr", Args = []}

  (* The legacy Z3 proof grammar represents the sort annotation in
     `(as seq.empty (Seq Int))` as a term-shaped index.  These markers are
     consumed only by the proof-local `seq.empty` entry below; they preserve
     the element type without admitting a term-level Seq sort. *)
  val z3_int_sort_marker = intSyntax.zero_tm
  val z3_char_sort_marker = z3_num_to_char numSyntax.zero_tm

  fun z3_seq_sort_marker element =
    if Term.aconv element z3_char_sort_marker then z3_char_sort_marker
    else listSyntax.mk_nil (Term.type_of element)

  fun z3_seq_type_marker element =
    Term.mk_var ("z3_seq_type_marker", element)

  fun z3_seq_empty marker =
    if Term.aconv marker z3_char_sort_marker then
      SmtLib_String_Literal.mk_string_term ""
    else
      case Lib.total listSyntax.dest_list_type (Term.type_of marker) of
        SOME element => listSyntax.mk_nil element
      | NONE => SmtLib_Theories.decline "<z3_string_dict.seq.empty>"
          "expected a Seq sort marker"

  val z3_empty_marker = listSyntax.mk_nil intSyntax.int_ty

  fun z3_as_seq_empty (empty, marker) =
    if Term.aconv empty z3_empty_marker then z3_seq_empty marker
    else SmtLib_Theories.decline "<z3_string_dict.as>" "not a seq.empty annotation"

  fun z3_char_type _ indices args =
    if List.null indices andalso List.null args then
      z3_char_ty
    else SmtLib_Theories.decline "<z3_string_tydict.Char>" "no arguments expected"

  val z3_string_tydict = Library.dict_from_list [
    ("String", SmtLib_Theories.K_zero_zero z3_string_ty),
    ("Char", z3_char_type),
    ("Seq", SmtLib_Theories.K_zero_one z3_sequence_ty),
    ("Seq Char", SmtLib_Theories.K_zero_one (fn _ => z3_string_seq_ty))
  ]

  fun z3_string_tmdict version =
    let
      val string_witnesses = z3_string_witness_specs version
      val entries = [
        ("_", SmtLib_Theories.zero_zero (fn token =>
          case SmtLib_Parser.proof_string_token token of
            SOME value =>
              (SmtLib_String_Literal.mk_string_term value
               handle SmtLib_String_Literal.InvalidStringLiteral detail =>
                 SmtLib_Theories.decline "<z3_string_dict._>" detail)
          | NONE => SmtLib_Theories.decline "<z3_string_dict._>"
              "not a proof string literal")),
        ("re.diff", SmtLib_Theories.K_zero_two (fn (x, y) =>
          if Library.same_const
              (Term.prim_mk_const
                {Thy = "smtstring", Name = "reglan_all"}) x then
            (* Z3 canonicalizes re.diff re.all R to re.comp R in proofs.
               Keep that proof-local alias canonical without changing the
               ordinary SMT-LIB surface dictionary. *)
            Term.list_mk_comb
              (Term.prim_mk_const
                {Thy = "smtstring", Name = "reglan_comp"}, [y])
          else
            Term.list_mk_comb
              (Term.prim_mk_const
                {Thy = "smtstring", Name = "reglan_diff"}, [x, y]))),
        ("Char", fn _ => fn indices => fn args =>
          case (indices, args) of
            ([code], []) => z3_num_to_char (z3_natural code)
          | ([], []) => z3_char_sort_marker
          | _ => SmtLib_Theories.decline "<z3_string_dict.Char>"
              "one code-point index or a sort marker expected"),
        ("Int", SmtLib_Theories.K_zero_zero z3_int_sort_marker),
        ("Seq", SmtLib_Theories.K_zero_one z3_seq_sort_marker),
        ("seq.empty", fn _ => fn indices => fn args =>
          case (indices, args) of
            ([], []) => z3_empty_marker
          | ([marker], []) => z3_seq_empty marker
          | ([], [marker]) => z3_seq_empty marker
          | _ => SmtLib_Theories.decline "<z3_string_dict.seq.empty>"
              "one Seq sort annotation and no arguments expected"),
        ("as", SmtLib_Theories.K_zero_two z3_as_seq_empty),
        (* These aliases keep Z3's public (Seq Char) surface on the same
           smtstr carrier as String, rather than falling through to the
           generic list builders. *)
        ("seq.++", SmtLib_Theories.K_zero_two Seq.concat),
        ("seq.len", SmtLib_Theories.K_zero_one Seq.len),
        ("seq.extract", SmtLib_Theories.K_zero_three Seq.extract),
        ("seq.at", SmtLib_Theories.K_zero_two Seq.at_index),
        ("seq.nth", SmtLib_Theories.K_zero_two
          (fn (s, i) => if is_z3_string s then z3_num_to_char
             (z3_string_app "seq_nth_i" [s, intSyntax.mk_Num i])
           else holsmt_app "smt_seq_nth" [s, i])),
        ("seq.contains", SmtLib_Theories.K_zero_two Seq.contains),
        ("seq.indexof", SmtLib_Theories.K_zero_three Seq.indexof),
        ("seq.replace", SmtLib_Theories.K_zero_three Seq.replace),
        ("seq.prefixof", SmtLib_Theories.K_zero_two Seq.prefixof),
        ("seq.suffixof", SmtLib_Theories.K_zero_two Seq.suffixof),
        ("seq.unit", SmtLib_Theories.K_zero_one
          (fn c => if Type.compare (Term.type_of c, z3_char_ty) = EQUAL
                      orelse is_z3_char c then
             z3_string_app "seq_unit" [z3_char_to_num c]
           else listSyntax.mk_cons
             (c, listSyntax.mk_nil (Term.type_of c)))),
        ("seq.unit-inv", z3_indexed_unary_marker "seq.unit-inv"
          z3_seq_unit_inv),
        (* Z3 exposes these internal helpers in Seq proof certificates.  They
           have String-specific meanings only on the smtstr carrier; for a
           genuine Seq A certificate, reconstruct their native list forms.
           The nth_i/tail uses are guarded by Z3's in-range branch, while
           nth_u is deliberately the existing totalized Seq access. *)
        ("seq.nth_i", SmtLib_Theories.K_zero_two
          (fn (s, i) => if is_z3_string s then z3_num_to_char
             (z3_string_app "seq_nth_i" [s, intSyntax.mk_Num i])
           else listSyntax.mk_el (intSyntax.mk_Num i, s))),
        ("seq.nth_u", SmtLib_Theories.K_zero_two
          (fn (s, i) => if is_z3_string s then z3_num_to_char
             (z3_string_app "seq_nth_i" [s, intSyntax.mk_Num i])
           else holsmt_app "smt_seq_nth" [s, i])),
        ("seq.pre", z3_indexed_binary_marker "seq_pre" z3_seq_pre),
        ("seq.post", z3_indexed_binary_marker "seq_post" z3_seq_post),
        ("seq.tail", z3_indexed_binary "seq_tail"
          (fn (s, i) => if is_z3_string s then z3_string_app "seq_tail"
             [s, intSyntax.mk_Num i]
           else listSyntax.mk_drop
             (numSyntax.mk_plus (intSyntax.mk_Num i,
               numSyntax.mk_numeral Arbnum.one), s))),
        ("seq.eq",  z3_indexed_binary "seq_eq"
          (fn (s, t) => if is_z3_string s then z3_string_app "seq_eq" [s, t]
           else boolSyntax.mk_eq (s, t))),
        ("seq.stoi", z3_indexed_binary "seq_stoi"
          (fn (s, i) => z3_string_app "seq_stoi"
            [s, z3_natural i])),
        ("seq.digit2int", z3_indexed_unary "seq_digit2int"
          (fn c => z3_string_app "seq_digit2int"
            [z3_char_to_num c])),
        ("seq.digit", SmtLib_Theories.K_zero_one
          (fn c => z3_string_app "seq_digit" [z3_char_to_num c])),
        ("char.is_digit", SmtLib_Theories.K_zero_one
          (fn c => z3_string_app "char_is_digit"
            [z3_char_to_num c])),
        ("char.to_int", SmtLib_Theories.K_zero_one z3_char_to_int),
        ("char.<=", SmtLib_Theories.K_zero_two
          (fn (c, d) => numSyntax.mk_leq
            (z3_char_to_num c, z3_char_to_num d))),
        ("bits2char", fn _ => fn indices => fn args =>
          case (indices, args) of
            ([], []) => Term.mk_var ("bits2char", Type.alpha)
          | ([marker], bits) =>
              if Term.is_var marker andalso
                 Lib.fst (Term.dest_var marker) = "bits2char" then
                z3_bits2char bits
              else
                SmtLib_Theories.decline "<z3_string_dict.bits2char>"
                  "unexpected self index"
          | _ => SmtLib_Theories.decline "<z3_string_dict.bits2char>"
              "one self index and 18 arguments expected"),
        ("char.bit", fn _ => fn indices => fn args =>
          case (indices, args) of
            ([marker, bit], [c]) =>
              if Term.is_var marker andalso
                 Lib.fst (Term.dest_var marker) = "char.bit" then
                z3_string_app "char_bit"
                  [z3_natural bit, z3_char_to_num c]
              else
                SmtLib_Theories.decline "<z3_string_dict.char.bit>"
                  "unexpected self index"
          | ([], []) => Term.mk_var ("char.bit", Type.alpha)
          | _ => SmtLib_Theories.decline "<z3_string_dict.char.bit>"
              "self index, bit index, and one argument expected"),
        ("aut.accept", fn _ => fn indices => fn args =>
          case (indices, args) of
            ([marker], [s, state, re]) =>
              if Term.is_var marker andalso
                 Lib.fst (Term.dest_var marker) = "aut.accept" then
                z3_string_app "aut_accept"
                  [s, z3_natural state, re]
              else
                SmtLib_Theories.decline "<z3_string_dict.aut.accept>"
                  "unexpected self index"
          | ([], []) => Term.mk_var ("aut.accept", Type.alpha)
          | _ => SmtLib_Theories.decline "<z3_string_dict.aut.accept>"
              "one self index and three arguments expected")
      ]
    in
      Library.dict_from_list
        (entries @ List.map z3_string_witness_entry string_witnesses)
    end

  fun proof_rule_builtin (rule : proof_rule) =
    let
      val names = rule_names rule
      fun builtin name =
        case #premise_shape rule of
          ZeroPremises => SOME (name, zero_prems name)
        | OnePremise => SOME (name, one_prem name)
        | TwoPremises => SOME (name, two_prems name)
        | ListPremises => SOME (name, list_prems name)
        | TermArguments => SOME (name, list_args_zero_prems name)
    in
      if #name rule = "proof-bind" orelse #name rule = "rewrite" orelse
         String.isPrefix "th-lemma-" (#name rule) then []
      else List.mapPartial builtin names
    end

  val proof_rule_builtin_entries =
    List.concat (List.map proof_rule_builtin proof_rule_registry)

  val z3_builtin_dict = Library.dict_from_list
    (proof_rule_builtin_entries @ Constructors.entries @
     FpConstructors.entries @ [
    (* Z3 may retain the SMT-LIB Reals_Ints predicate in proof conclusions.
       Keep it available even when the translation-local inverse dictionary
       recorded the asserted application as a nullary term. *)
    ("is_int", SmtLib_Theories.K_zero_one intrealSyntax.mk_is_int),
    ("Char", fn _ => fn indices => fn args =>
      case (indices, args) of
        ([code], []) => z3_num_to_char (z3_natural code)
      | _ => SmtLib_Theories.decline "<z3_builtin_dict.Char>"
          "one character code index expected"),
    (* the following names are used as `(_ th-lemma ...)` indices. *)
    ("arith",           builtin_name "arith"),
    ("array",           builtin_name "array"),
    ("assign-bounds",   builtin_name "assign-bounds"),
    ("basic",           builtin_name "basic"),
    ("bit-blast",       builtin_name "bit-blast"),
    ("bv",              builtin_name "bv"),
    ("char",            builtin_name "char"),
    ("datatype",        builtin_name "datatype"),
    ("datatypes",       builtin_name "datatypes"),
    ("dt",              builtin_name "dt"),
    ("eq-propagate",    builtin_name "eq-propagate"),
    ("extensionality",  builtin_name "extensionality"),
    ("farkas",          builtin_name "farkas"),
    ("floating-point",  builtin_name "floating-point"),
    ("fp",              builtin_name "fp"),
    ("fpa",             builtin_name "fpa"),
    ("gomory-cut",      builtin_name "gomory-cut"),
    ("nla",             builtin_name "nla"),
    ("nia",             builtin_name "nia"),
    ("nonlinear",       builtin_name "nonlinear"),
    ("nonlinear-arith", builtin_name "nonlinear-arith"),
    ("nra",             builtin_name "nra"),
    ("re",              builtin_name "re"),
    ("regex",           builtin_name "regex"),
    ("regexp",          builtin_name "regexp"),
    ("seq",             builtin_name "seq"),
    ("sequence",        builtin_name "sequence"),
    ("sequences",       builtin_name "sequences"),
    ("str",             builtin_name "str"),
    ("string",          builtin_name "string"),
    ("strings",         builtin_name "strings"),
    (* Keep the lambda operand intact until [proofterm_maker] separates its
       bound variables from its proofterm body.  The marker is assigned the
       result type :'pt so it can occur among an enclosing rule's premises. *)
    ("proof-bind", SmtLib_Theories.K_zero_one (fn operand =>
      Term.mk_comb (Term.mk_var ("proof-bind",
        Type.--> (Term.type_of operand, pt_ty)), operand))),
    (* in `rewrite` proof rules, we currently ignore the indices (if they exist) *)
    ("rewrite",         (fn token => fn indices => fn prems =>
      zero_prems "rewrite" token [] prems)),
    ("th-lemma",        SmtLib_Theories.list_list (fn token => fn indices =>
      fn prems =>
        let
          (* Parsing this rule: (_ |th-lemma| arith farkas 1 1 1)
             The vertical bars have already been eliminated in the tokenizer, so
             we're already matching "th-lemma".

             The indices will be passed as [``arith``, ``farkas``, ``1``, ``1``,
             ``1``].  Preserve them as theory/subkind/proof indices so replay
             dispatch and diagnostics can report the exact indexed rule.

             We'll change the name of the rule to "th-lemma-<theory>" which will
             later hook into the theory-specific rule processing. *)
          val metadata = th_lemma_metadata_of_index_terms indices
          val theory_str = #theory metadata
          val name = "th-lemma-" ^ theory_str
        in
          th_lemma_prems name metadata prems
        end)),
    ("trans",           two_prems "trans"),
    ("select-store",    builtin_name "select-store"),
    ("triangle-eq",     builtin_name "triangle-eq"),

    (* Z3 proof dialect shims, keyed to a rule inventory measured over the
       4.11.2, 4.12.4, 4.13.0, 4.14.1, and 4.15.3 proof corpora:

       token/function        4.x corpus status                 decision
       iff                  not observed as a proof token      keep
       implies              not observed as a proof token      keep
       ~, binary            not observed as a proof token      keep
       ~, unary Int/Real    not observed as a proof token      keep
       _, negative/fraction not observed as a proof token      keep

       These are not proof rules; they let proof-local Z3 terms parse even
       when Z3 prints non-SMT-LIB spellings inside proofs.  The inventory did
       not show a corpus-dead extra shim to drop in those proofs, so all of
       them are kept. *)
    (* iff/implies use the shared proof constructor packet. *)
    (* fpa2bv uses Z3's n-ary extension of otherwise binary BV operators. *)
    ("concat", SmtLib_Theories.K_zero_list
      (z3_leftassoc "concat" wordsSyntax.mk_word_concat)),
    ("bvadd", SmtLib_Theories.K_zero_list
      (z3_leftassoc "bvadd" wordsSyntax.mk_word_add)),
    ("bvor", SmtLib_Theories.K_zero_list
      (z3_leftassoc "bvor" wordsSyntax.mk_word_or)),
    ("bvredand", SmtLib_Theories.K_zero_one wordsSyntax.mk_reduce_and),
    ("bvredor", SmtLib_Theories.K_zero_one wordsSyntax.mk_reduce_or),
    (* Complete Z3 4.x fpa2bv proof-term family.  [rm] is Z3 4.11.2's
       declaration spelling for its BV-to-rounding-mode operator;
       [bv2rm] is retained as the family spelling used by proof inventories. *)
    (* hi_fp_unspecified retains its shared explicit diagnostic entry. *)
    (* Z3's symbolic fp.to_real bridge contains its internal real-power
       operator.  HOL's ordinary [pow] has a natural exponent, so preserve
       this proof-local operator without assigning it the wrong semantics. *)
    ("^", SmtLib_Theories.K_zero_two (fn (base, exponent) =>
      Term.list_mk_comb
        (Term.mk_var ("z3_real_pow", boolSyntax.list_mk_fun
          ([realSyntax.real_ty, realSyntax.real_ty], realSyntax.real_ty)),
         [base, exponent]))),
    (* Equality/Int/Real ~ overloads use the shared constructor packet. *)
    ("_", SmtLib_Theories.zero_zero Literals.numeric),
    ("_", SmtLib_Theories.zero_zero Literals.word),
    (* The shared mkbv recipe reverses Z3's LSB-first argument list. *)
    (* extract[m:n] t *)
    ("_", SmtLib_Theories.zero_one (fn token =>
      if String.isPrefix "extract[" token then
        let
          val args = String.extract (token, 8, NONE)
          val (m, args) = Lib.pair_of_list (String.fields (Lib.equal #":") args)
          val (n, args) = Lib.pair_of_list (String.fields (Lib.equal #"]") args)
          val _ = args = "" orelse
            SmtLib_Theories.decline "<z3_builtin_dict._>" "not extract[m:n]"
          val m = Library.parse_arbnum m
          val n = Library.parse_arbnum n
          val index_type = fcpLib.index_type (Arbnum.plus1 (Arbnum.- (m, n)))
          val m = numSyntax.mk_numeral m
          val n = numSyntax.mk_numeral n
        in
          fn t => wordsSyntax.mk_word_extract (m, n, t, index_type)
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not extract[m:n]")),
    (* (_ extractm n) t *)
    ("_", SmtLib_Theories.one_one (fn token => fn n_tm =>
      if String.isPrefix "extract" token then
        let
          val m_str = String.extract (token, 7, NONE)
          val m = Library.parse_arbnum m_str
          val n = Arbint.toNat (intSyntax.int_of_term n_tm)
          val index_type = fcpLib.index_type (Arbnum.plus1 (Arbnum.- (m, n)))
          val (m, n) = Lib.pair_map numSyntax.mk_numeral (m, n)
        in
          fn t => wordsSyntax.mk_word_extract (m, n, t, index_type)
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not extract<m> n")),
    (* Z3's bv*_i operators are its bv* with the SMT-LIB zero-divisor
       results (bv_decl_plugin.h); bvudiv0 t is bvudiv t 0, all ones under
       Z3's default hi_div0 (bv_rewriter.cpp) *)
    ("bvudiv_i", SmtLib_Theories.K_zero_two
      (SmtLib_Theories.mk_smt_bv "smt_bvudiv")),
    ("bvurem_i", SmtLib_Theories.K_zero_two wordsSyntax.mk_word_mod),
    ("bvsmod_i", SmtLib_Theories.K_zero_two
      (SmtLib_Theories.mk_smt_bv "smt_bvsmod")),
    (* bvudiv0 t *)
    ("bvudiv0", SmtLib_Theories.K_zero_one (fn t =>
      let
        val zero = wordsSyntax.mk_n2w (numSyntax.zero_tm, wordsSyntax.dim_of t)
      in
        SmtLib_Theories.mk_smt_bv "smt_bvudiv" (t, zero)
      end)),
    (* bvurem0 t *)
    ("bvurem0", SmtLib_Theories.K_zero_one (fn t =>
      let
        val zero = wordsSyntax.mk_n2w (numSyntax.zero_tm, wordsSyntax.dim_of t)
      in
        wordsSyntax.mk_word_mod (t, zero)
      end)),
    (* In [(_ map f) ...], Z3 treats the lifted function as an index rather
       than as an applied term.  The recorded Set slice uses Boolean [and],
       [or], and [not]; the Bag slice uses Int addition.  Preserve precisely
       those observed typed operators for the checked pointwise lowering. *)
    ("+", SmtLib_Theories.zero_zero (fn token =>
      if token = "+" then intSyntax.plus_tm
      else SmtLib_Theories.decline "<z3_builtin_dict.+>" "not an Int addition")),
    (* Z3 proofs write the empty conjunction and disjunction as a bare [and]
       and [or], e.g. when rewriting an equation between equal constants of a
       datatype.  The same atoms name the functions of an array map, below. *)
    ("and", SmtLib_Theories.K_zero_zero boolSyntax.T),
    ("or", SmtLib_Theories.K_zero_zero boolSyntax.F),
    ("not", SmtLib_Theories.zero_zero (fn token =>
      if token = "not" then boolSyntax.negation
      else SmtLib_Theories.decline "<z3_builtin_dict.not>" "not a Boolean negation")),
    (* Z3 proofs write a single conjunct or disjunct as a unary [and] or
       [or], e.g. when rewriting an equation between applications of a
       one-field datatype constructor.  SMT-LIB requires at least two
       arguments, so only proofs accept the unary form, which means its
       argument. *)
    ("and", SmtLib_Theories.K_zero_one
      (SmtLib_Theories.typed_unary Type.bool Lib.I)),
    ("or", SmtLib_Theories.K_zero_one
      (SmtLib_Theories.typed_unary Type.bool Lib.I)),
    (* Likewise, Z3 proofs can write a sum of one term as a unary [+],
       e.g. [(+ 2)] when arithmetic rewriting leaves one summand; it means
       its argument. *)
    ("+", SmtLib_Theories.K_zero_one
      (SmtLib_Theories.typed_unary intSyntax.int_ty Lib.I)),
    ("+", SmtLib_Theories.K_zero_one
      (SmtLib_Theories.typed_unary realSyntax.real_ty Lib.I)),
    (* Z3 represents a binary function, such as seq.foldl's step, as a
       lambda over two indices, and its proofs select from it with both at
       once, e.g. [(select f 0 7)].  SMT-LIB's select takes one index; this
       means selecting with each index in turn. *)
    ("select", SmtLib_Theories.K_zero_list (fn args =>
      case args of
        array :: index :: (indices as _ :: _) =>
          List.foldl (fn (i, f) => SmtLib_Theories.typed_comb (f, i))
            array (index :: indices)
      | _ => SmtLib_Theories.decline "<z3_builtin_dict.select>"
          "not a select with several indices")),
    (* Z3's ArraysEx [(_ map f) a b] denotes the pointwise lift of [f].
       It is not part of SMT-LIB's ArraysEx dictionary, but Z3 emits it for
       the Int-array representation of bags.  Reconstructing the lambda is
       checked by ordinary beta/update replay; accepting only its indexed
       spelling keeps arbitrary proof-local indexed identifiers on the
       existing fallback path. *)
    ("_", fn token => fn indices => fn arrays =>
      let
        val _ = token = "map" orelse
          SmtLib_Theories.decline "<z3_builtin_dict._>" "not an array map"
        val f =
          case indices of
            [f] =>
              if Term.aconv f boolSyntax.T then boolSyntax.conjunction
              else if Term.aconv f boolSyntax.F then boolSyntax.disjunction
              else f
          | _ => SmtLib_Theories.decline "<z3_builtin_dict._>" "map needs one function"
        val first =
          case arrays of
            first :: _ => first
          | [] => SmtLib_Theories.decline "<z3_builtin_dict._>" "map needs arrays"
        val (domain, _) = Type.dom_rng (Term.type_of first)
        val x = Term.variant
          (List.concat (List.map Term.free_vars (f :: arrays)))
          (Term.mk_var ("array_map_x", domain))
        (* A nested map is often immediately selected by its parent map.
           Contract that beta redex while parsing, so the recorded Set
           lowering [(_ map and) a ((_ map not) b)] reaches replay as the
           pointwise [a x /\ ~b x] proposition rather than an opaque lambda
           application. *)
        val has_update = SmtResource.exists_subterm
          combinSyntax.is_update_comb
        fun select array =
          case Lib.total Term.dest_abs array of
            SOME (variable, body) =>
              (* Keep a map over a store as an explicit application.  Z3's
                 following monotonicity step supplies exactly the equality
                 between these functions; contracting just one side would
                 obscure that checked congruence. *)
              if has_update body then Term.mk_comb (array, x)
              else Term.subst [{redex = variable, residue = x}] body
          | NONE => Term.mk_comb (array, x)
        val selections = List.map select arrays
      in
        Term.mk_abs (x, Term.list_mk_comb (f, selections))
      end),
    (* Z3 prints both legacy array_extArray[m:n] and indexed
       `(_ array-ext 0)` spellings across the pinned proof corpus. *)
    ("_", fn token => fn indices => fn args =>
      let
        val legacy = String.isPrefix "array_ext" token
        val indexed = token = "array-ext" andalso
          (case indices of
             [index] => intSyntax.int_of_term index = Arbint.zero
           | _ => false)
          handle Feedback.HOL_ERR _ => false
        val _ = if (legacy andalso List.null indices) orelse indexed then ()
          else SmtLib_Theories.decline "<z3_builtin_dict._>" "not array_ext..."
      in
        SmtLib_Theories.two_args (fn (t1, t2) =>
          Term.mk_comb (boolSyntax.mk_icomb
            (Term.prim_mk_const {Thy="HolSmt", Name="array_ext"}, t1), t2))
          args
      end),
    (* repeatn t *)
    ("_", SmtLib_Theories.zero_one (fn token =>
      if String.isPrefix "repeat" token then
        let
          val n = Library.parse_arbnum (String.extract (token, 6, NONE))
          val n = numSyntax.mk_numeral n
        in
          fn t => wordsSyntax.mk_word_replicate (n, t)
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not repeat<n>")),
    (* zero_extendn t *)
    ("_", SmtLib_Theories.zero_one (fn token =>
      if String.isPrefix "zero_extend" token then
        let
          val n = Library.parse_arbnum (String.extract (token, 11, NONE))
        in
          fn t => wordsSyntax.mk_w2w (t, fcpLib.index_type
            (Arbnum.+ (fcpLib.index_to_num (wordsSyntax.dim_of t), n)))
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not zero_extend<n>")),
    (* sign_extendn t *)
    ("_", SmtLib_Theories.zero_one (fn token =>
      if String.isPrefix "sign_extend" token then
        let
          val n = Library.parse_arbnum (String.extract (token, 11, NONE))
        in
          fn t => wordsSyntax.mk_sw2sw (t, fcpLib.index_type
            (Arbnum.+ (fcpLib.index_to_num (wordsSyntax.dim_of t), n)))
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not sign_extend<n>")),
    (* rotate_leftn t *)
    ("_", SmtLib_Theories.zero_one (fn token =>
      if String.isPrefix "rotate_left" token then
        let
          val n = Library.parse_arbnum (String.extract (token, 11, NONE))
          val n = numSyntax.mk_numeral n
        in
          fn t => wordsSyntax.mk_word_rol (t, n)
        end
      else
        SmtLib_Theories.decline "<z3_builtin_dict._>" "not rotate_left<n>"))
  ])

  (***************************************************************************)
  (* turning terms into Z3 proofterms                                        *)
  (***************************************************************************)

  val zero_prems_pt = SmtLib_Theories.one_arg

  (* A proof lambda is only a binding annotation. Keeping the variables
     and body open avoids constructing an abstraction over the proof DAG. *)
  val proof_lambda_ty = Type.gen_tyvar ()

  fun proof_lambda ([], body) = body
    | proof_lambda (variables, body) =
        tagged_application (fn ty => Term.mk_var ("proof-lambda", ty),
          proof_lambda_ty) (variables @ [body])

  fun strip_proof_lambda term =
    let
      fun strip variables term =
        if Term.type_of term = proof_lambda_ty then
          let val (bound, body) =
            Lib.front_last (Lib.snd (boolSyntax.strip_comb term))
          in strip (List.revAppend (bound, variables)) body end
        else (List.rev variables, term)
    in strip [] term end

  fun require_proof t =
    if Term.type_of t = pt_ty then ()
    else raise ERR "proofterm_of_term" "expected a proof-typed term"

  (* Keep binder annotations visible to the rules that consume them. *)
  fun share_proof (reference, bind) save (PROOF_BIND (vars, body)) =
        bind (vars, reference (save body))
    | share_proof (reference, _) save pt = reference (save pt)

  val share_as_proof = share_proof (ID, PROOF_BIND)

  (* A nullary, numeric variable of the private proof sort is an internal
     reference. Parsed rule applications always carry a conclusion. *)
  fun reference_term id = Term.mk_var (Int.toString id, pt_ty)
  val share_as_term = share_proof (reference_term, fn (vars, body) =>
    proof_rule_term "proof-bind" [proof_lambda (vars, body)])

  fun proofterm_decoder lookup_reference =
  let
  fun proofterm_of_term_for accepts_bind t =
  let
    val (hd, args) = boolSyntax.strip_comb t
    val name = Lib.fst (Term.dest_var hd)
      handle Feedback.HOL_ERR holerr =>
        raise ERR "proofterm_of_term"
          ("local proof subterm <" ^ Library.term_to_string t ^
           "> does not encode a Z3 proofterm: " ^ Feedback.message_of holerr)
    (* Z3 also emits `proof-bind` where no rule looks at the variables it
       binds.  There the wrapper carries no semantic content, so erase it
       instead of rejecting a proof Z3 actually produced. *)
    fun checked pt =
      case pt of
        PROOF_BIND (_, body) => if accepts_bind then pt else body
      | _ => pt
    fun apply_rule () =
      case lookup_rule name of
        SOME rule => checked (proofterm_maker (#replay_handler rule) args)
      | NONE => unknown_proofterm name args
  in
    (if List.null args then
       (case Int.fromString name of
          SOME id => ID id
        | NONE =>
            (case lookup_reference hd of
               SOME pt => checked pt
             | NONE => apply_rule ()))
     else apply_rule ())
    handle Feedback.HOL_ERR holerr =>
      raise ERR "proofterm_of_term"
        ("malformed Z3 proof rule '" ^ name ^ "' in local proof subterm <" ^
         Library.term_to_string t ^ ">: " ^ Feedback.message_of holerr)
  end

  and unknown_proofterm name args =
    let
      val (args, concl) = Lib.front_last args
      fun premises arg =
        let val ty = Term.type_of arg in
          if ty = pt_ty then [arg]
          else if ty = pt_list_ty then Lib.fst (listSyntax.dest_list arg)
          else []
        end
      val pts = List.map (proofterm_of_term_for false)
        (List.concat (List.map premises args))
    in UNKNOWN_RULE (name, pts, concl) end

  and one_prem_pt accepts_bind f =
    SmtLib_Theories.two_args
      (f o Lib.apfst (proofterm_of_term_for accepts_bind))

  and two_prems_pt accepts_bind f =
    SmtLib_Theories.three_args (fn (t1, t2, t3) =>
      f (proofterm_of_term_for accepts_bind t1,
         proofterm_of_term_for accepts_bind t2, t3))

  and list_prems_pt accepts_bind f =
    SmtLib_Theories.two_args (f o Lib.apfst
      (List.map (proofterm_of_term_for accepts_bind) o Lib.fst o
       listSyntax.dest_list))

  and proof_bind_pt args = SmtLib_Theories.one_arg (fn operand =>
    let
      val (vars, body) = strip_proof_lambda operand
      val pt =
        if Term.type_of body = pt_ty then proofterm_of_term_for false body
        else raise ERR "proof_bind_pt"
          "unsupported proof-bind shape: body is not a proofterm"
    in if List.null vars then pt else PROOF_BIND (vars, pt) end) args

  and th_lemma_metadata_of_term metadata_tm =
    case List.map stringSyntax.fromHOLstring
        (Lib.fst (listSyntax.dest_list metadata_tm)) of
      theory :: "" :: indices =>
        mk_th_lemma_metadata (theory, NONE, indices)
    | theory :: subkind :: indices =>
        mk_th_lemma_metadata (theory, SOME subkind, indices)
    | _ =>
        raise ERR "th_lemma_metadata_of_term"
          "malformed th-lemma metadata term"

  and th_lemma_prems_pt accepts_bind f =
    SmtLib_Theories.three_args (fn (metadata_tm, pts_tm, concl) =>
      f (th_lemma_metadata_of_term metadata_tm,
         List.map (proofterm_of_term_for accepts_bind)
          (Lib.fst (listSyntax.dest_list pts_tm)),
         concl))

  (* The `accepts_bind` flag records whether a rule consumes the variables a
     Z3 `proof-bind` premise binds; only nnf-neg, nnf-pos, and quant-intro
     do.  Everywhere else the wrapper is erased. *)
  and proofterm_maker "and_elim" =
        one_prem_pt false AND_ELIM
    | proofterm_maker "apply_def" =
        one_prem_pt false APPLY_DEF
    | proofterm_maker "asserted" = zero_prems_pt ASSERTED
    | proofterm_maker "commutativity" = zero_prems_pt COMMUTATIVITY
    | proofterm_maker "def_axiom" = zero_prems_pt DEF_AXIOM
    | proofterm_maker "elim_unused" = zero_prems_pt ELIM_UNUSED
    | proofterm_maker "hypothesis" = zero_prems_pt HYPOTHESIS
    | proofterm_maker "iff_false" =
        one_prem_pt false IFF_FALSE
    | proofterm_maker "iff_true" =
        one_prem_pt false IFF_TRUE
    | proofterm_maker "intro_def" = zero_prems_pt INTRO_DEF
    | proofterm_maker "lemma" =
        one_prem_pt false LEMMA
    | proofterm_maker "monotonicity" =
        list_prems_pt false MONOTONICITY
    | proofterm_maker "mp" = two_prems_pt false MP
    | proofterm_maker "mp_eq" = two_prems_pt false MP_EQ
    | proofterm_maker "nnf_neg" =
        list_prems_pt true NNF_NEG
    | proofterm_maker "nnf_pos" =
        list_prems_pt true NNF_POS
    | proofterm_maker "not_or_elim" =
        one_prem_pt false NOT_OR_ELIM
    | proofterm_maker "proof_bind" = proof_bind_pt
    | proofterm_maker "quant_inst" =
        QUANT_INST o Lib.front_last
    | proofterm_maker "quant_intro" =
        one_prem_pt true QUANT_INTRO
    | proofterm_maker "refl" = zero_prems_pt REFL
    | proofterm_maker "rewrite" = zero_prems_pt REWRITE
    | proofterm_maker "skolem" = zero_prems_pt SKOLEM
    | proofterm_maker "symm" = one_prem_pt false SYMM
    | proofterm_maker "th_lemma[arith]" =
        th_lemma_prems_pt false TH_LEMMA_ARITH
    | proofterm_maker "th_lemma[array]" =
        th_lemma_prems_pt false TH_LEMMA_ARRAY
    | proofterm_maker "th_lemma[basic]" =
        th_lemma_prems_pt false TH_LEMMA_BASIC
    | proofterm_maker "th_lemma[bv]" =
        th_lemma_prems_pt false TH_LEMMA_BV
    | proofterm_maker "th_lemma[datatype]" =
        th_lemma_prems_pt false TH_LEMMA_DATATYPE
    | proofterm_maker "th_lemma[seq]" =
        th_lemma_prems_pt false TH_LEMMA_SEQ
    | proofterm_maker "th_lemma[char]" =
        th_lemma_prems_pt false TH_LEMMA_CHAR
    | proofterm_maker "th_lemma[advanced]" =
        th_lemma_prems_pt false TH_LEMMA_ADVANCED
    | proofterm_maker "trans" = two_prems_pt false TRANS
    | proofterm_maker "trans_star" =
        list_prems_pt false TRANS_STAR
    | proofterm_maker "true_axiom" = zero_prems_pt TRUE_AXIOM
    | proofterm_maker "unit_resolution" =
        list_prems_pt false UNIT_RESOLUTION
    | proofterm_maker handler =
        raise ERR "proofterm_maker"
          ("Z3 proof rule registry has no parser wrapper for replay handler '" ^
           handler ^ "'")

  in fn accepts_bind => fn term =>
       (require_proof term; proofterm_of_term_for accepts_bind term)
  end


  (***************************************************************************)
  (* discovering FloatingPoint bit-decomposition rewrites                    *)
  (***************************************************************************)

  fun is_k_skolem version tm =
    Term.is_var tm andalso
    let
      val name = Lib.fst (Term.dest_var tm)
      val {prefix, ...} = fp_skolem_naming version
      val n = String.size name
      val prefix_size = String.size prefix
      fun digits i =
        i >= n orelse
        (Char.isDigit (String.sub (name, i)) andalso digits (i + 1))
    in
      n > prefix_size andalso String.isPrefix prefix name andalso
      digits prefix_size
    end

  fun dest_smtfp_bits tm =
  let
    val (head, args) = boolSyntax.strip_comb tm
    val {Thy, Name, ...} = Term.dest_thy_const head
  in
    if Thy = "smtfloat" andalso Name = "smtfp_bits" then
      case args of
        [sign, exponent, significand] => (sign, exponent, significand)
      | _ => raise ERR "dest_smtfp_bits" "three fields expected"
    else
      raise ERR "dest_smtfp_bits" "smtfp_bits expected"
  end

  fun bit_decomposition_of_rewrite mentions_fp version vars equation =
    let
      fun decomposition_shape () =
        let
          val (fp_var, fields) = boolSyntax.dest_eq equation
        in
          if not (mentions_fp (Term.type_of fp_var)) then NONE
          else
            let
              val (sign, exponent, significand) = dest_smtfp_bits fields
              fun extract_source field =
                let val (_, _, source, _) = wordsSyntax.dest_word_extract field
                in source end
              val bv_var = extract_source sign
              val high = extract_source exponent
              val low = extract_source significand
            in
              if Term.aconv bv_var high andalso Term.aconv bv_var low then
                SOME (fp_var, bv_var)
              else NONE
            end
        end
    in
      case Lib.total decomposition_shape () of
        SOME (SOME (fp_var, bv_var)) =>
          let
            (* This registry lookup deliberately sits outside the shape
               probe: once a private fpa2bv decomposition is recognized, a
               new Z3 anchor must declare its naming contract explicitly. *)
            val _ = is_k_skolem version bv_var orelse
              raise ERR "bit_decomposition_of_rewrite"
                ("fpa2bv skolem does not match the naming contract for " ^
                 "Z3 anchor " ^ version)
            val _ = HOLset.member (vars, bv_var) orelse
              raise ERR "bit_decomposition_of_rewrite"
                "undeclared k! skolem"
          in
            SOME {fp_var = fp_var, bv_var = bv_var, equation = equation}
          end
      | _ => NONE
    end

  fun discover_bit_decompositions proof =
  let
    val vars = proof_vars proof
    val version = proof_version proof
    val mentions_fp = SmtFpProve.new_type_mentions_fp ()
    val equations = ref (Redblackmap.mkDict Term.compare)
    fun add_decomposition (decomposition : bit_decomposition) decompositions =
      let
        val {bv_var, equation, ...} = decomposition
        val seen = Option.getOpt (Redblackmap.peek (!equations, bv_var), [])
      in
        if List.exists (fn saved => Term.aconv saved equation) seen then
          decompositions
        else
          (equations := Redblackmap.insert
             (!equations, bv_var, equation :: seen);
           decomposition :: decompositions)
      end
    fun collect (pt, decompositions) =
      (case pt of
        PROOF_BIND (_, body) => collect (body, decompositions)
      | _ =>
      let
        val decompositions =
          case pt of
            REWRITE equation =>
              (case bit_decomposition_of_rewrite
                  mentions_fp version vars equation of
                 SOME decomposition =>
                   add_decomposition decomposition decompositions
               | NONE => decompositions)
          | _ => decompositions
      in
        List.foldl collect decompositions (proofterm_premises pt)
      end)
    val decompositions = Redblackmap.foldl
      (fn (_, pt, found) => collect (pt, found)) [] (proof_steps proof)
  in
    update_proof_bit_decompositions proof (List.rev decompositions)
  end

  val extend_proof = append_proof_step

  (* Z3's proof dialect permits verbatim lambda terms in let bindings.  Keep
     the ordinary SMT-LIB term parser conservative, but enable genuine binder
     parsing for the two proof-term entry points below. *)
  (* Provisional applications carry no authority on their own. The second
     sort records independent proof evidence among the premises. *)
  val provisional_ty = Type.gen_tyvar ()
  val evidenced_ty = Type.gen_tyvar ()

  fun provisional ty = ty = provisional_ty orelse ty = evidenced_ty

  fun check_proof_binding name term =
    if proof_reference name then require_proof term else ()

  fun bind_value name term dict =
    Redblackmap.insert (dict, name, [SmtLib_Theories.K_zero_zero term])

  fun z3_mk_let_bindings ((_, dict), bindings) =
    List.foldl (fn ((name, variable, _), dict) =>
      bind_value name variable dict) dict bindings

  type provisional_rule = {name : string, diagnostic : exn}

  val pending_lambda_ty = Type.gen_tyvar ()

  type pending_lambda = {
    diagnostic : exn,
    proof : Term.term Susp.susp,
    used : bool ref
  }

  fun term_parser hold_proof =
    let
      val pending = ref
        (NONE : (Term.term, provisional_rule) Redblackmap.dict option)

      val lambdas = ref
        (Redblackmap.mkDict Term.compare : (Term.term, pending_lambda)
          Redblackmap.dict)
      val lambda_checks = ref ([] : (exn * bool ref) list)

      fun is_pending term =
        let val ty = Term.type_of term
        in provisional ty orelse ty = pending_lambda_ty end

      fun evidence term =
        let val ty = Term.type_of term in
          ty = pt_ty orelse ty = pt_list_ty orelse ty = evidenced_ty
        end

      fun delay_rule name diagnostic prems args =
        let
          val result = if List.exists evidence prems then evidenced_ty
            else provisional_ty
          val rules = case !pending of
            SOME rules => rules
          | NONE => Redblackmap.mkDict Term.compare
          fun save ty =
            let
              val head = Term.genvar ty
              val _ = pending := SOME (Redblackmap.insert
                (rules, head, {name = name, diagnostic = diagnostic}))
            in head end
        in tagged_application (save, result) args end

      fun provisional_rule rules term =
        let val (head, args) = boolSyntax.strip_comb term
        in (Redblackmap.find (valOf rules, head), args) end

      fun lambda_entry term = Redblackmap.find (!lambdas, term)

      (* Ordinary premises never admit a provisional body under a lambda.
         Only the explicit proof-bind operand can resolve that body. *)
      fun resolve rules admit term =
        let val ty = Term.type_of term in
          if ty = pending_lambda_ty then raise #diagnostic (lambda_entry term)
          else if provisional ty then
            let val ({name, diagnostic}, args) = provisional_rule rules term in
              if not admit then raise diagnostic
              else build_unregistered name
                (resolve rules true) (resolve rules false) args
            end
          else term
        end

      fun admit_binder rules term =
        if Term.type_of term = pending_lambda_ty then
          let
            val {proof, used, ...} = lambda_entry term
            val resolved = Susp.force proof
          in used := true; resolved end
        else resolve rules true term

      fun bind_proof_lambda (variables, body) =
        if List.null variables then body
        else
          let
            val body =
              if Term.type_of body = pt_ty andalso not (Term.is_var body)
              then hold_proof body else body
          in proof_lambda (variables, body) end

      fun mk_lambda (variables, body) =
        let val ty = Term.type_of body in
          if ty = pt_ty orelse ty = proof_lambda_ty then
            bind_proof_lambda (variables, body)
          else if not (is_pending body) then Term.list_mk_abs (variables, body)
          else
            let
              val rules = !pending
              val diagnostic =
                if ty = pending_lambda_ty then #diagnostic (lambda_entry body)
                else #diagnostic (Lib.fst (provisional_rule rules body))
              val proof = Susp.delay (fn () =>
                bind_proof_lambda (variables, admit_binder rules body))
              val used = ref false
              val marker = Term.genvar pending_lambda_ty
              val _ = lambdas := Redblackmap.insert (!lambdas, marker,
                {diagnostic = diagnostic, proof = proof, used = used})
              val _ = lambda_checks := (diagnostic, used) :: !lambda_checks
            in marker end
        end

      fun reject_pending_lambda term =
        if Term.type_of term = pending_lambda_ty then
          raise #diagnostic (lambda_entry term)
        else ()

      fun bind_let (dict, bindings) =
        let
          fun bind ((name, rhs), dict) =
            let
              val value =
                if Term.type_of rhs = pt_ty then hold_proof rhs
                else (if proof_reference name then
                        (reject_pending_lambda rhs; require_proof rhs)
                      else (); rhs)
            in bind_value name value dict end
        in List.foldl bind dict bindings end

      fun admitted_rule name args =
        if not (Option.isSome (!pending)) andalso
           List.null (!lambda_checks) then
          unregistered_rule name args
        else build_unregistered name
          (resolve (!pending) true) (resolve (!pending) false) args

      fun unknown position name diagnostic args =
        if List.null args andalso proof_reference name then NONE
        else
          let
            fun premises [] = []
              | premises args = Lib.fst (Lib.front_last args)
          in
            case position of
              SmtLib_Parser.ProofRoot => SOME (admitted_rule name args)
            | SmtLib_Parser.LetRhs key =>
                if proof_reference key orelse
                   List.exists evidence (premises args) then
                  SOME (admitted_rule name args)
                else NONE
            | SmtLib_Parser.Operand =>
                SOME (delay_rule name diagnostic (premises args) args)
            | SmtLib_Parser.OrdinaryTerm => NONE
          end

      fun apply_operator head terms apply args =
        let val rules = !pending in
          if (not (Option.isSome rules) andalso List.null (!lambda_checks))
             orelse not (List.exists is_pending args) then apply args
          else
            let
              fun reject_pending () =
                List.app (ignore o resolve rules false) args
              fun ordinary () = (reject_pending (); apply args)
              fun proof_operands () =
                let
                  val (prems, final) = Lib.front_last args
                  val concl = resolve rules false final
                in apply (List.map (resolve rules true) prems @ [concl]) end
              fun unresolved () =
                let val term = apply args in
                  if is_pending term orelse Term.type_of term = pt_ty then term
                  else (reject_pending (); term)
                end
            in
              case head of
                SOME "proof-bind" => apply (List.map (admit_binder rules) args)
              | SOME "th-lemma" => proof_operands ()
              | SOME name =>
                  (case lookup_rule name of
                     SOME rule =>
                       (case #premise_shape rule of
                          ZeroPremises => ordinary ()
                        | TermArguments => ordinary ()
                        | _ => proof_operands ())
                   | NONE =>
                       if Redblackmap.inDomain (terms, name) then ordinary ()
                       else unresolved ())
              | NONE => ordinary ()
            end
        end

      val cfg : SmtLib_Parser.parser_cfg = {
        mk_let_bindings = z3_mk_let_bindings,
        mk_let = SmtLib_Parser.smtlib_mk_let,
        bind_let = SOME bind_let,
        lambda_body_position = fn _ => SmtLib_Parser.Operand,
        mk_lambda = mk_lambda,
        mk_bound_var = Term.genvar o Lib.snd,
        lookup_binder_list = fn _ => NONE,
        record_binder_block = fn _ => (),
        parse_term_head = fn _ => fn _ => fn _ => NONE,
        unknown_term_head = unknown,
        apply_operator = SOME apply_operator,
        symbol_key = SmtLib_Parser.proof_symbol_text,
        type_symbol_key = Lib.I,
        parse_choice = false,
        parse_lambda = true,
        sort_operand = fn _ => NONE
      }
      fun parse position get_token dicts =
        let
          val _ = pending := NONE
          val term = SmtLib_Parser.parse_term_at cfg position get_token dicts
          val _ =
            case position of
              SmtLib_Parser.ProofRoot => reject_pending_lambda term
            | SmtLib_Parser.LetRhs name =>
                if proof_reference name then reject_pending_lambda term else ()
            | _ => ()
        in term end

      fun finish () =
        case List.find (fn (_, used) => not (!used)) (List.rev (!lambda_checks))
          of NONE => () | SOME (diagnostic, _) => raise diagnostic
    in (parse, finish) end

  fun parse_proof_term parse_term head get_token state =
    parse_term SmtLib_Parser.ProofRoot get_token state
    handle Feedback.HOL_ERR holerr =>
      if Feedback.top_structure_of holerr = "SmtLib_Parser" andalso
         Feedback.top_function_of holerr =
           SmtLib_Parser.unknown_symbol_origin then
        raise Feedback.HOL_ERR holerr
      else
        raise ERR "parse_proof_expression"
          ("proof rule '" ^ head ^ "' term parse failed: " ^
           Feedback.message_of holerr)

  (* Parse the legacy proof wrapper.  Keep the parser local to this module:
     proof definitions extend the term dictionary and proof graph as they are
     encountered, while the public entry points below only expose completed
     proofs. *)
  type parse_session = {
    graph : proof ref,
    decode : bool -> Term.term -> proofterm,
    parse_term : SmtLib_Parser.term_position -> (unit -> string) ->
      SmtLib_Parser.dicts -> Term.term
  }

  (* Keep solver IDs where possible. Private IDs for scoped bindings
     are negative, leaving the positive namespace for source references. *)
  fun supplied_id name =
    if proof_reference name then
      (Int.fromString (String.extract (name, 2, NONE))
       handle Overflow => NONE)
    else NONE

  fun save_step graph preferred pt =
    let
      val steps = proof_steps (!graph)
      fun fresh () = ~ (Redblackmap.numItems steps + 1)
      val id = case preferred of
        SOME id =>
          if id > 0 andalso not (Redblackmap.inDomain (steps, id)) then id
          else fresh ()
      | NONE => fresh ()
    in
      graph := extend_proof (!graph) (id, pt);
      id
    end

  fun parse_definitions ({graph, decode, parse_term} : parse_session)
      get_token (tydict, tmdict) =
    let
      fun bind dict =
        case get_token () of
          ")" => dict
        | token =>
            let
              val _ = Library.expect_token "(" token
              val name = get_token ()
              val term = parse_term (SmtLib_Parser.LetRhs name)
                get_token (tydict, tmdict)
              val _ = Library.expect_token ")" (get_token ())
              val value =
                if Term.type_of term = pt_ty then
                  share_as_term (save_step graph (supplied_id name))
                    (decode true term)
                else (check_proof_binding name term; term)
            in bind (bind_value name value dict) end
    in
      Library.expect_token "(" (get_token ());
      bind tmdict
    end

  fun parse_proof_expression (session as {graph, decode, parse_term}
      : parse_session)
      get_token (tydict, tmdict) rpars =
    let
      val first = get_token ()
      val (head, prefix) =
        if first = "(" then
          let val head = get_token () in (head, ["(", head]) end
        else (first, [first])
    in
      if first = "(" andalso head = "let" then
        let val tmdict = parse_definitions session get_token (tydict, tmdict)
        in parse_proof_expression session get_token (tydict, tmdict) (rpars + 1)
        end
      else
        let
          val get_token' = Library.undo_look_ahead prefix get_token
          val term =
            parse_proof_term parse_term head get_token' (tydict, tmdict)
          val pt = decode false term
          val _ = graph := extend_proof (!graph) (0, pt)
        in
          Lib.funpow rpars (fn () => Library.expect_token ")" (get_token ())) ()
        end
    end

  fun parse_proof_decl (session as {graph, ...} : parse_session)
      get_token (tydict, tmdict) rpars =
    let
      val _ = Library.expect_token "(" (get_token ())
      val head = get_token ()
    in
      if head = "proof" then
        parse_proof_expression session get_token (tydict, tmdict) (rpars + 1)
      else if head = "set-logic" then
        (get_token (); Library.expect_token ")" (get_token ());
         parse_proof_decl session get_token (tydict, tmdict) rpars)
      else if head = "declare-fun" then
        let
          val (term, tmdict) = SmtLib_Parser.parse_declare_fun get_token
            (tydict, tmdict)
          val _ = graph := update_proof_vars (!graph)
            (HOLset.add (proof_vars (!graph), term))
        in
          parse_proof_decl session get_token (tydict, tmdict) rpars
        end
      else if head = "error" then
        (get_token (); Library.expect_token ")" (get_token ());
         parse_proof_decl session get_token (tydict, tmdict) rpars)
      else
        parse_proof_expression session
          (Library.undo_look_ahead ["(", head] get_token)
          (tydict, tmdict) rpars
    end

  fun parse_proof session get_token dicts =
    let
      val _ = Library.expect_token "(" (get_token ())
      val _ = Library.expect_token "(" (get_token ())
    in
      parse_proof_decl session (Library.undo_look_ahead ["("] get_token)
        dicts 1
    end

  (***************************************************************************)
  (* parser for the ordinary Z3 release proof dialect *)
  fun parse_legacy_stream_with_version
    ((tydict, tmdict): SmtLib_Parser.dicts)
    (version : string) (instream : TextIO.instream) : proof =
  let
    (* Select the tested dialect for version-specific proof symbols. *)
    val z3_version = resolve_version version
    val _ = z3_char_result_terms () := []
    val string_witnesses = z3_string_witness_specs z3_version
    val _ = z3_char_result_terms () :=
      List.mapPartial (fn (_, witness) =>
        if Type.compare (z3_result_type (Term.type_of witness), z3_char_ty) =
           EQUAL then SOME witness else NONE) string_witnesses
    val tydict = Library.union_dict tydict z3_string_tydict
    (* Z3 writes generated sort names (such as [t0]) in the legacy
       term-shaped Seq annotations.  Give each declared proof sort a local
       marker so [(as seq.empty (Seq t0))] does not try to read [t0] as a
       numeral. *)
    val sort_markers : Term.term SmtLib_Parser.dict = Library.dict_from_list
      (List.mapPartial (fn (name,
          parsefns : Type.hol_type SmtLib_Parser.parse_fn list) =>
        case List.mapPartial (fn parsefn =>
          Lib.total (fn () => parsefn name [] []) ()) parsefns of
          ty :: _ => SOME (name, SmtLib_Theories.K_zero_zero
            (z3_seq_type_marker ty))
        | [] => NONE) (Redblackmap.listItems tydict))
    (* A sort and a term may share a name.  The marker is needed only as a
       legacy Seq annotation fallback, so never let it shadow a declared
       term at an ordinary term position. *)
    val tmdict = Library.union_dict sort_markers tmdict
    val tmdict = Library.union_dict tmdict
      (z3_string_tmdict z3_version)
    (* union of user-declared names and Z3's inference rule names *)
    val tmdict = Library.union_dict tmdict z3_builtin_dict
    (* Z3 4.11.2 reads seq.foldli but prints this historical name. *)
    val tmdict =
      case Redblackmap.peek (tmdict, "seq.foldli") of
        SOME parsers =>
          if z3_version = "4.11.2" then
            Redblackmap.insert (tmdict, "seq.fold_leftli", parsers)
          else tmdict
      | NONE => tmdict
    (* Proof equality on RegLan is extensional.  The source dictionary is
       deliberately unchanged, as HOL regex constructor equality is not
       language equivalence. *)
    val tmdict = Library.extend_dict
      (("=", Constructors.equality),
       tmdict)
    (* parse the stream *)
    val _ = if Library.trace() > 1 then
        Feedback.HOL_MESG "HolSmtLib: parsing Z3 proof"
      else ()
    val get_token = SmtLib_Parser.make_proof_stream_tokenizer instream
    val initial_proof = update_proof_vars
      (empty_proof_with_dialect version z3_version)
      (List.foldl
        (fn ((_, witness), vars) => HOLset.add (vars, witness))
        Term.empty_tmset string_witnesses)
    val graph = ref initial_proof
    val scoped = ref (Redblackmap.mkDict Term.compare)
    val decode = proofterm_decoder (fn variable =>
      Option.map Susp.force (Redblackmap.peek (!scoped, variable)))
    fun hold_proof rhs =
      let
        val variable = Term.genvar pt_ty
        val proof = Susp.delay (fn () =>
          share_as_proof (save_step graph NONE) (decode true rhs))
        val _ = scoped := Redblackmap.insert (!scoped, variable, proof)
      in variable end
    val (parse_term, finish) = term_parser hold_proof
    val session = {graph = graph, decode = decode, parse_term = parse_term}
    val _ = parse_proof session get_token (tydict, tmdict)
    val _ = finish ()
    val proof = discover_bit_decompositions (!graph)
    val _ = if Library.trace () > 0 then
        (WARNING "parse_stream" ("ignoring token '" ^ get_token () ^
          "' (and perhaps others) after proof")
           handle Feedback.HOL_ERR _ => ())
      else ()
  in
    proof
  end

  fun parse_stream_with_version ((tydict, tmdict): SmtLib_Parser.dicts)
    (z3_version : string) (instream : TextIO.instream) : proof =
    parse_legacy_stream_with_version (tydict, tmdict) z3_version instream

  fun parse_stream dicts instream =
    parse_stream_with_version dicts unknown_z3_version instream

  (* Function 'parse_file' parses Z3's response to the SMT2
     (get-proof) command (for an unsatisfiable problem, with proofs
     enabled in Z3 4.x, i.e., using options
     "proof=true pp.simplify_implies=false").  'parse_file' takes three
     arguments: two dictionaries mapping names of types and terms (namely those
     declared in the SMT-LIB benchmark) to lists of parsing functions
     (cf. 'SmtLib_Parser.parse_file'); and the name of the proof
     file. *)

  fun parse_file_with_version dicts (z3_version : string)
    (path : string) : proof =
  let
    val instream = TextIO.openIn path
  in
    parse_stream_with_version dicts z3_version instream
      before TextIO.closeIn instream
  end

  fun parse_file dicts path =
    parse_file_with_version dicts unknown_z3_version path

in
  val parse_stream_with_version = parse_stream_with_version
  val parse_stream = parse_stream
  val parse_file = parse_file
end  (* local *)

end
