(* Copyright (c) 2009-2011 Tjark Weber. All rights reserved. *)

(* Translation of HOL terms into SMT-LIB 2 format *)

structure SmtLib = struct

datatype logic_features = LogicFeatures of {
  quantifiers : bool,
  uninterpreted : bool,
  arrays : bool,
  bitvectors : bool,
  integers : bool,
  reals : bool,
  floating_point : bool,
  strings : bool,
  sequences : bool,
  sets : bool,
  bags : bool,
  datatypes : bool,
  nonlinear : bool,
  higher_order : bool
}

datatype encoding_mode =
    NativeSMTLIB
  | ConservativeEmbedding

datatype ho_dialect = Standard27 | Z3LambdaArray

datatype standard27_apply_operator = ApplyUnderscore | ApplyAt

datatype regime = FirstOrder | HigherOrder of ho_dialect

datatype translation_record =
    RegimeSelection of {regime : regime, reason : string}
  | LogicSelection of {logic : string, reason : string,
                       features : logic_features}
  | TypeDeclaration of {hol_type : Type.hol_type, smt_name : string,
                        declaration : string}
  | DatatypeDeclaration of {hol_types : Type.hol_type list,
                            smt_names : string list, declaration : string}
  | TermDeclaration of {hol_term : Term.term, arity : int,
                        smt_name : string, domain_sorts : string list,
                        range_sort : string, declaration : string}
  | EncodedSymbol of {hol_term : Term.term, smt_symbol : string,
                      arity : int}
  | HOLTheoryEncoding of {feature : string, smt_theory : string,
                          mode : encoding_mode, parse : bool,
                          typecheck : bool, translate : bool,
                          notes : string,
                          proof_obligation : string}

(* A proved HOL definition attached to the exact EncodedSymbol record that
   caused the corresponding SMT operator to be emitted in one translation.
   Replay consumers must obtain these through [translation_definitions], not
   from a constant-name inventory: the record is the per-run provenance key. *)
datatype emitted_definition = EmittedDefinition of {
  emitted_symbol : translation_record,
  replay_head : Term.term,
  unfolding : Thm.thm
}

type generated_array_definition = {
  name : string,
  arity : int,
  binders : string list,
  sorts : string list * string,
  body : SmtLib_OutputFragments.doc
}

type translation = {
  logic : string,
  regime : regime,
  tydict : (Type.hol_type, string) Redblackmap.dict,
  tmdict : (Term.term * int, string) Redblackmap.dict,
  bag_array_sorts :
    (Term.term * int -> (string list * string) option) option,
  generated_array_definitions : generated_array_definition list,
  only_native_sets : unit -> bool,
  (* Built lazily.  Diagnostics and checked replay force this through
     [translation_records] and [translation_definitions], respectively. *)
  records : unit -> translation_record list,
  (* Original indices left out by [drop_untranslatable_assumptions]. *)
  dropped : int list
}

type logic_selection_policy = {
  features : logic_features,
  inferred_logic : string,
  reason : string
} -> {logic : string, reason : string} option

(* The per-theory emitters register the exact stock HOL head that implements
   an SMT operator, together with every solver/version that accepts it.  The
   check deliberately ignores unregistered heads: this infrastructure lands
   before the Seq/Set/Bag emitters, and ordinary pre-existing translations
   must retain their behaviour. *)
type operator_availability = {
  hol_head : Term.term,
  operator : string,
  solver : string,
  versions : string list
}

val operator_availabilities = ref ([] : operator_availability list)

fun register_operator_availability availability =
  operator_availabilities := availability :: !operator_availabilities

fun check_operator_availability_unless ignore occurs {solver, version} =
  let
    val target_series = Susp.delay (fn () =>
      Option.mapPartial Library.version_series version)
    fun available ({solver = registered_solver, versions, ...}
                   : operator_availability) =
      solver = registered_solver andalso
      (case Susp.force target_series of
         NONE => false
       | SOME series => List.exists (fn registered =>
           Library.version_series registered = SOME series) versions)
    fun check ({hol_head, operator, ...} : operator_availability) =
      if not (ignore hol_head) andalso occurs hol_head andalso
         not (List.exists (fn entry as
           {hol_head = candidate, operator = candidate_name, ...} =>
             Term.same_const hol_head candidate andalso
             operator = candidate_name andalso available entry)
           (!operator_availabilities)) then
        raise Feedback.mk_HOL_ERR "SmtLib" "check_goal_operator_availability"
          ("SMT-LIB operator '" ^ operator ^ "' is unavailable for solver '" ^
           solver ^ "'" ^
           (case version of NONE => "" | SOME v => " at version '" ^ v ^ "'"))
      else
        ()
  in
    List.app check (!operator_availabilities)
  end

local

  (* For successful proof reconstruction, it is important that the
     translation implemented in SmtLib_{Theories,Logics}.sml is an
     inverse of the translation implemented in this file. *)

  val ERR = Feedback.mk_HOL_ERR "SmtLib"
  val WARNING = Feedback.HOL_WARNING "SmtLib"

  (* A silenced warning's text is still built, and a text that prints a term
     or type costs more than translating it: the printer rebuilds its grammar
     tables on every call.  Build such a text only when HOL_WARNING uses it. *)
  fun printed_warning function message =
    if !Feedback.WARNINGs_as_ERRs orelse !Feedback.emit_WARNING then
      WARNING function (message ())
    else ()

  val reglan_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "reglan", Args = []}
  val smtstr_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "smtstr", Args = []}
  val smtfp_ty =
    Type.mk_thy_type {
      Thy = "smtfloat", Tyop = "smtfp", Args = [Type.alpha, Type.beta]}
  val smt_rounding_ty =
    Type.mk_thy_type {
      Thy = "smtfloat", Tyop = "smt_rounding", Args = []}

  fun smtstring_const name =
    Term.prim_mk_const {Thy = "smtstring", Name = name}

  fun numeric_type_width ty = fcpSyntax.dest_numeric_type ty

  fun smtfp_format ty =
    let
      val {Thy, Tyop, Args, ...} = Type.dest_thy_type ty
      val (significand_ty, exponent_ty) =
        case Args of
          [significand_ty, exponent_ty] =>
            (significand_ty, exponent_ty)
        | _ => raise ERR "smtfp_format" "smtfp must have two type arguments"
      val _ =
        if Thy = "smtfloat" andalso Tyop = "smtfp" then ()
        else raise ERR "smtfp_format" "not an smtfp type"
      val eb = numeric_type_width exponent_ty
      val sb = Arbnum.plus1 (numeric_type_width significand_ty)
      val two = Arbnum.fromInt 2
      val _ =
        if Arbnum.compare (eb, two) = LESS then
          raise ERR "smtfp_format"
            "exponent width eb must be at least 2"
        else
          ()
      val _ =
        if Arbnum.compare (sb, two) = LESS then
          raise ERR "smtfp_format"
            "significand width sb must be at least 2"
        else
          ()
    in
      (eb, sb)
    end

  fun smtfp_sort ty =
    let val (eb, sb) = smtfp_format ty in
      "(_ FloatingPoint " ^ Arbnum.toString eb ^ " " ^
      Arbnum.toString sb ^ ")"
    end

  (* (HOL type, a function that maps the type to its SMT-LIB sort name) *)
  val builtin_types = List.foldl
    (fn ((ty, x), net) => TypeNet.insert (net, ty, x)) TypeNet.empty [
    (Type.bool, Lib.K "Bool"),
    (intSyntax.int_ty, Lib.K "Int"),
    (realSyntax.real_ty, Lib.K "Real"),
    (* HOL's own :string (a char list) is deliberately absent: string content
       reaches SMT-LIB only through the str_inj images that
       HOL_STRING_TO_SMT_CONV produces, and those have type smtstr. *)
    (smtstr_ty, Lib.K "String"),
    (reglan_ty, Lib.K "RegLan"),
    (* The canonical-NaN subtype has exactly the SMT FloatingPoint universe.
       Raw binary_ieee float records deliberately have no entry here. *)
    (smtfp_ty, smtfp_sort),
    (smt_rounding_ty, Lib.K "RoundingMode"),
    (* bit-vector types *)
    (wordsSyntax.mk_word_type Type.alpha, fn ty =>
      "(_ BitVec " ^ Arbnum.toString
        (fcpSyntax.dest_numeric_type (wordsSyntax.dest_word_type ty)) ^ ")")
   ]

  fun apfst_K value input = Lib.apfst (Lib.K value) input
  val int_emod_tm = Term.prim_mk_const {Thy="integer", Name="emod"}
  val str_inj_tm = smtstring_const "str_inj"
  val string_project_tm = smtstring_const "smtstr_project"
  val smtfp_intro_tm =
    Term.prim_mk_const {Thy = "smtfloat", Name = "smtfp_intro"}
  val smtstr_char_tm = smtstring_const "smtstr_char"
  val smtstr_concat_tm = smtstring_const "smtstr_concat"
  val smtstr_suffixof_tm = smtstring_const "smtstr_suffixof"
  val smtstr_contains_tm = smtstring_const "smtstr_contains"
  val smtstr_prefixof_tm = smtstring_const "smtstr_prefixof"
  val smtstr_lt_tm = smtstring_const "smtstr_lt"
  val smtstr_le_tm = smtstring_const "smtstr_le"

  fun smtfloat_const name =
    Term.prim_mk_const {Thy = "smtfloat", Name = name}

  type native_fp_info = {
    hol_name : string,
    smt_name : string
  }

  val native_fp_infos : native_fp_info list = [
    {hol_name = "RNE", smt_name = "roundNearestTiesToEven"},
    {hol_name = "RNA", smt_name = "roundNearestTiesToAway"},
    {hol_name = "RTP", smt_name = "roundTowardPositive"},
    {hol_name = "RTN", smt_name = "roundTowardNegative"},
    {hol_name = "RTZ", smt_name = "roundTowardZero"},
    {hol_name = "smtfp_bits", smt_name = "fp"},
    {hol_name = "smtfp_add", smt_name = "fp.add"},
    {hol_name = "smtfp_sub", smt_name = "fp.sub"},
    {hol_name = "smtfp_mul", smt_name = "fp.mul"},
    {hol_name = "smtfp_div", smt_name = "fp.div"},
    {hol_name = "smtfp_fma", smt_name = "fp.fma"},
    {hol_name = "smtfp_sqrt", smt_name = "fp.sqrt"},
    {hol_name = "smtfp_round_to_integral",
     smt_name = "fp.roundToIntegral"},
    {hol_name = "smtfp_rem", smt_name = "fp.rem"},
    {hol_name = "smtfp_min", smt_name = "fp.min"},
    {hol_name = "smtfp_max", smt_name = "fp.max"},
    {hol_name = "smtfp_abs", smt_name = "fp.abs"},
    {hol_name = "smtfp_neg", smt_name = "fp.neg"},
    {hol_name = "smtfp_le", smt_name = "fp.leq"},
    {hol_name = "smtfp_lt", smt_name = "fp.lt"},
    {hol_name = "smtfp_ge", smt_name = "fp.geq"},
    {hol_name = "smtfp_gt", smt_name = "fp.gt"},
    {hol_name = "smtfp_eq", smt_name = "fp.eq"},
    {hol_name = "smtfp_is_normal", smt_name = "fp.isNormal"},
    {hol_name = "smtfp_is_subnormal", smt_name = "fp.isSubnormal"},
    {hol_name = "smtfp_is_zero", smt_name = "fp.isZero"},
    {hol_name = "smtfp_is_infinite", smt_name = "fp.isInfinite"},
    {hol_name = "smtfp_is_nan", smt_name = "fp.isNaN"},
    {hol_name = "smtfp_is_negative", smt_name = "fp.isNegative"},
    {hol_name = "smtfp_is_positive", smt_name = "fp.isPositive"},
    {hol_name = "smtfp_to_real", smt_name = "fp.to_real"}
  ]

  val native_fp_special_infos : native_fp_info list = [
    {hol_name = "smtfp_pzero", smt_name = "+zero"},
    {hol_name = "smtfp_nzero", smt_name = "-zero"},
    {hol_name = "smtfp_pinf", smt_name = "+oo"},
    {hol_name = "smtfp_ninf", smt_name = "-oo"},
    {hol_name = "smtfp_nan", smt_name = "NaN"}
  ]

  val native_fp_conversion_names = [
    "smtfp_from_ieee_bv", "smtfp_to_fp", "smtfp_from_real",
    "smtfp_from_sbv", "smtfp_from_ubv", "smtfp_to_ubv",
    "smtfp_to_sbv"
  ]

  val native_fp_names =
    List.map #hol_name (native_fp_infos @ native_fp_special_infos) @
    native_fp_conversion_names

  type native_string_info = {
    hol_name : string,
    smt_name : string
  }

  val native_string_infos : native_string_info list = [
    {hol_name = "smtstr_concat", smt_name = "str.++"},
    {hol_name = "smtstr_len", smt_name = "str.len"},
    {hol_name = "smtstr_substr", smt_name = "str.substr"},
    {hol_name = "smtstr_update", smt_name = "str.update"},
    {hol_name = "smtstr_rev", smt_name = "str.rev"},
    {hol_name = "smtstr_at", smt_name = "str.at"},
    {hol_name = "smtstr_prefixof", smt_name = "str.prefixof"},
    {hol_name = "smtstr_suffixof", smt_name = "str.suffixof"},
    {hol_name = "smtstr_contains", smt_name = "str.contains"},
    {hol_name = "smtstr_indexof", smt_name = "str.indexof"},
    {hol_name = "smtstr_lt", smt_name = "str.<"},
    {hol_name = "smtstr_le", smt_name = "str.<="},
    {hol_name = "smtstr_char", smt_name = "char"},
    {hol_name = "smtstr_replace", smt_name = "str.replace"},
    {hol_name = "smtstr_replace_all", smt_name = "str.replace_all"},
    {hol_name = "smtstr_replace_re", smt_name = "str.replace_re"},
    {hol_name = "smtstr_replace_re_all", smt_name = "str.replace_re_all"},
    {hol_name = "smtstr_is_digit", smt_name = "str.is_digit"},
    {hol_name = "smtstr_to_code", smt_name = "str.to_code"},
    {hol_name = "smtstr_from_code", smt_name = "str.from_code"},
    {hol_name = "smtstr_to_int", smt_name = "str.to_int"},
    {hol_name = "smtstr_from_int", smt_name = "str.from_int"},
    {hol_name = "smtstr_to_lower", smt_name = "str.to_lower"},
    {hol_name = "smtstr_to_upper", smt_name = "str.to_upper"},
    {hol_name = "smtstr_indexof_re", smt_name = "str.indexof_re"},
    {hol_name = "reglan_to_re", smt_name = "str.to_re"},
    {hol_name = "smt_in_re", smt_name = "str.in_re"},
    {hol_name = "reglan_none", smt_name = "re.none"},
    {hol_name = "reglan_all", smt_name = "re.all"},
    {hol_name = "reglan_allchar", smt_name = "re.allchar"},
    {hol_name = "reglan_concat", smt_name = "re.++"},
    {hol_name = "reglan_union", smt_name = "re.union"},
    {hol_name = "reglan_inter", smt_name = "re.inter"},
    {hol_name = "reglan_diff", smt_name = "re.diff"},
    {hol_name = "reglan_comp", smt_name = "re.comp"},
    {hol_name = "reglan_star", smt_name = "re.*"},
    {hol_name = "reglan_plus", smt_name = "re.+"},
    {hol_name = "reglan_opt", smt_name = "re.opt"},
    {hol_name = "reglan_range", smt_name = "re.range"},
    {hol_name = "reglan_power", smt_name = "re.^"},
    {hol_name = "reglan_loop", smt_name = "re.loop"},
    (* SMT-LIB's equality of regular expressions is equality of languages *)
    {hol_name = "reglan_equiv", smt_name = "="}
  ]

  fun native_string_info tm =
    if Term.is_const tm then
      let
        val {Thy, Name, ...} = Term.dest_thy_const tm
      in
        if Thy = "smtstring" then
          List.find
            (fn {hol_name, ...} : native_string_info =>
              hol_name = Name)
            native_string_infos
        else
          NONE
      end
    else
      NONE

  fun is_native_string_const tm = Option.isSome (native_string_info tm)

  (* Recursive failures must bypass the recognizer exception cascade: once a
     term's shape is known, an error in its body is the real diagnostic. *)
  exception NestedTranslation of exn

  fun numeral_string function_name tm =
    Arbnum.toString (numSyntax.dest_numeral tm)
    handle Feedback.HOL_ERR _ =>
      raise ERR function_name "expected a numeral index"

  fun hexadecimal_string function_name tm =
    let
      val value = numSyntax.dest_numeral tm
        handle Feedback.HOL_ERR _ =>
          raise ERR function_name "expected a numeral character index"
    in
      SmtLib_String_Literal.hex_num
        (SmtLib_String_Literal.check_code_point "character index" value)
      handle SmtLib_String_Literal.InvalidCodePoint detail =>
        raise ERR function_name detail
    end

  fun indexed_char_encoding (_, args) =
    SmtLib_Theories.one_arg
      (fn code =>
        ("(_ char #x" ^
         hexadecimal_string "<builtin_symbols.smtstr_char>" code ^ ")", [])
        handle e as Feedback.HOL_ERR _ => raise NestedTranslation e) args

  fun indexed_power_encoding (_, args) =
    SmtLib_Theories.two_args
      (fn (regex, power) =>
        ("(_ re.^ " ^ numeral_string "<builtin_symbols.reglan_power>" power ^
         ")", [regex])) args

  fun indexed_loop_encoding (_, args) =
    let val index = numeral_string "<builtin_symbols.reglan_loop>"
    in
      SmtLib_Theories.three_args
        (fn (regex, lower, upper) =>
          ("(_ re.loop " ^ index lower ^ " " ^ index upper ^ ")", [regex]))
        args
    end

  fun dest_injected_string tm =
    let
      val (inject, string) = Term.dest_comb tm
      val _ =
        if Term.same_const inject str_inj_tm then ()
        else raise ERR "dest_injected_string" "not str_inj"
    in
      string
    end

  fun is_injected_string tm = Portable.can dest_injected_string tm

  fun dest_injected_float tm =
    let
      val (inject, float) = Term.dest_comb tm
      val _ =
        if Term.same_const inject smtfp_intro_tm then ()
        else raise ERR "dest_injected_float" "not smtfp_intro"
    in
      float
    end

  fun is_injected_float tm = Portable.can dest_injected_float tm

  fun injected_string_operator tm =
    if Term.same_const tm smtstr_concat_tm then "str.++"
    else if Term.same_const tm smtstr_prefixof_tm then "str.prefixof"
    else if Term.same_const tm smtstr_suffixof_tm then "str.suffixof"
    else if Term.same_const tm smtstr_contains_tm then "str.contains"
    else if Term.same_const tm smtstr_lt_tm then "str.<"
    else if Term.same_const tm smtstr_le_tm then "str.<="
    else raise ERR "injected_string_operator" "not an injection operator"

  fun dest_injected_string_operation tm =
    let
      val (rator, rands) = boolSyntax.strip_comb tm
      val name = injected_string_operator rator
      val _ =
        if List.length rands = 2 then ()
        else raise ERR "dest_injected_string_operation" "wrong arity"
    in
      (name, rands)
    end

  fun is_injected_string_expression tm =
    is_injected_string tm orelse
    (case Portable.total dest_injected_string_operation tm of
       SOME ("str.++", rands) => List.all is_injected_string_expression rands
     | _ => false)

  fun is_injected_string_operation tm =
    case Portable.total dest_injected_string_operation tm of
      SOME (_, rands) => List.all is_injected_string_expression rands
    | NONE => false

  fun dest_parsed_bag_literal tm =
    let
      val (bound, body) = Term.dest_abs tm
      val (cond_head, cond_args) = boolSyntax.strip_comb body
      val (test, count, otherwise) =
        if Library.same_const cond_head boolSyntax.conditional then
          case cond_args of
            [test, count, otherwise] => (test, count, otherwise)
          | _ => raise ERR "dest_parsed_bag_literal"
            "wrong conditional arity"
        else
          raise ERR "dest_parsed_bag_literal" "not a conditional"
      val (eq_head, eq_args) = boolSyntax.strip_comb test
      val (left, element) =
        if Library.same_const eq_head boolSyntax.equality then
          case eq_args of [left, element] => (left, element)
          | _ => raise ERR "dest_parsed_bag_literal" "wrong equality arity"
        else
          raise ERR "dest_parsed_bag_literal" "not an equality"
      val _ = if Term.aconv bound left then ()
              else raise ERR "dest_parsed_bag_literal" "wrong binder"
      val (count_head, count_args) = boolSyntax.strip_comb count
      val integer_count =
        if Library.same_const count_head boolSyntax.conditional then
          (case count_args of
             [nonnegative, nat_count, zero] =>
               let
                 val _ = if intSyntax.is_Num nat_count then ()
                         else raise ERR "dest_parsed_bag_literal"
                           "not an integer count"
                 val integer_count = intSyntax.dest_Num nat_count
                 val (lower, upper) = intSyntax.dest_leq nonnegative
                 val _ =
                   if Term.aconv lower intSyntax.zero_tm andalso
                      Term.aconv upper integer_count andalso
                      Term.aconv zero numSyntax.zero_tm then ()
                   else raise ERR "dest_parsed_bag_literal"
                     "wrong count clamp"
               in integer_count end
           | _ => raise ERR "dest_parsed_bag_literal" "wrong count arity")
        else if numSyntax.is_numeral count then
          Term.mk_comb (intSyntax.int_injection, count)
        else
          raise ERR "dest_parsed_bag_literal" "not a count"
      val _ =
        if Term.free_in bound element orelse
           Term.free_in bound integer_count orelse
           not (Term.aconv otherwise numSyntax.zero_tm) then
          raise ERR "dest_parsed_bag_literal"
            "literal element or count depends on binder"
        else ()
    in
      (element, integer_count)
    end

  fun is_parsed_bag_literal tm =
    Portable.can dest_parsed_bag_literal tm

  fun native_string_literal tm =
    let
      val (constructor, representation) = Term.dest_comb tm
      val injected = Library.same_const str_inj_tm constructor
      val _ = if injected orelse
          Library.same_const (smtstring_const "SmtStr") constructor then ()
        else raise ERR "native_string_literal" "not an SMT String"
      val (elements, element_ty) = listSyntax.dest_list representation
      fun code_point element =
        let val numeral = numSyntax.dest_numeral element in
          Arbnum.toInt
            (SmtLib_String_Literal.check_code_point "code point" numeral)
          handle SmtLib_String_Literal.InvalidCodePoint detail =>
            raise ERR "native_string_literal" detail
        end
      fun hol_character element =
        let
          val (head, value) = Term.dest_comb element
          val _ = if Library.same_const stringSyntax.chr_tm head then ()
            else raise ERR "native_string_literal" "not a HOL character"
          val code = numSyntax.dest_numeral value
        in
          if Arbnum.< (code, Arbnum.fromInt 256) then Arbnum.toInt code
          else raise ERR "native_string_literal" "HOL character out of range"
        end
      val code_points =
        if injected andalso
           Type.compare (element_ty, stringSyntax.char_ty) = EQUAL then
          List.map hol_character elements
        else if Library.same_const (smtstring_const "SmtStr") constructor
            andalso Type.compare (element_ty, numSyntax.num) = EQUAL then
          List.map code_point elements
        else raise ERR "native_string_literal" "not an SMT String literal"
    in
      "\"" ^ SmtLib_String_Literal.encode_string_literal code_points ^ "\""
    end

  fun literal_int_divides_mod_eq (divisor, dividend) =
    if intSyntax.is_int_literal divisor andalso
       Arbint.> (intSyntax.int_of_term divisor, Arbint.zero) then
      [Term.list_mk_comb (int_emod_tm, [dividend, divisor]),
       intSyntax.term_of_int Arbint.zero]
    else
      raise ERR "<builtin_symbols.int_divides>"
        "not a positive literal divisor"

  (* returns true iff 'ty' is a word type that is not fixed-width *)
  fun is_non_numeric_word_type ty =
    not (fcpSyntax.is_numeric_type (wordsSyntax.dest_word_type ty))
      handle Feedback.HOL_ERR _ => false

  (* make sure that all word types in 't' are of fixed width; return 's' *)
  fun apfst_fixed_width s =
    Lib.apfst (fn t =>
      let
        val ty = Term.type_of t
        val (domtys, rngty) =
          boolSyntax.strip_fun ty
      in
        if List.exists is_non_numeric_word_type (rngty :: domtys) then
          raise ERR ("<builtin_symbols." ^ s ^ ">")
            "not a fixed-width word type"
        else
          s
      end)

  val smt_bv2nat_tm = Term.prim_mk_const {Thy="HolSmt", Name="smt_bv2nat"}
  val smt_int2bv_tm = Term.prim_mk_const {Thy="HolSmt", Name="smt_int2bv"}

  (* (HOL term, a function that maps a pair (rator, rands) to an
     SMT-LIB symbol and a list of remaining (still-to-be-encoded)
     argument terms) *)
  type builtin_encoding =
    (Term.term * Term.term list) -> (string * Term.term list)

  val builtin_symbol_encodings =
  let
    val one_arg = SmtLib_Theories.one_arg
    val two_args = SmtLib_Theories.two_args
    val three_args = SmtLib_Theories.three_args
    (* Native smtstringTheory UnicodeStrings and RegLan surface, derived from
       'native_string_infos' so that the SMT name of an operator is recorded
       in one table only. *)
    val native_string_encodings :
        (Term.term * builtin_encoding) list =
      List.map
        (fn {hol_name, smt_name} : native_string_info =>
          (smtstring_const hol_name,
           case hol_name of
             "smtstr_char" => indexed_char_encoding
           | "reglan_power" => indexed_power_encoding
           | "reglan_loop" => indexed_loop_encoding
           | _ => apfst_K smt_name))
        native_string_infos

    fun instantiated_result_type tm =
      Lib.snd (boolSyntax.strip_fun (Term.type_of tm))

    fun numeric_word_dimension tm =
      fcpSyntax.dest_numeric_type (wordsSyntax.dim_of tm)

    fun numeric_word_type_width ty =
      numeric_type_width (wordsSyntax.dest_word_type ty)

    fun indexed_fp_name operator tm =
      let val ty = instantiated_result_type tm
          val (eb, sb) = smtfp_format ty
      in
        "(_ " ^ operator ^ " " ^ Arbnum.toString eb ^ " " ^
        Arbnum.toString sb ^ ")"
      end

    fun fp_special_encoding name (tm, args) =
      if List.null args then
        (indexed_fp_name name tm, [])
      else
        raise ERR "fp_special_encoding"
          "floating-point special takes no arguments"

    fun fp_target_encoding operator (tm, args) =
      (indexed_fp_name operator tm, args)

    fun fp_to_bv_encoding operator (tm, args) =
      let
        val result_ty = instantiated_result_type tm
        val width = numeric_word_type_width result_ty
      in
        ("(_ " ^ operator ^ " " ^ Arbnum.toString width ^ ")", args)
      end

    val native_fp_encodings :
        (Term.term * builtin_encoding) list =
      List.map
        (fn {hol_name, smt_name} : native_fp_info =>
          (smtfloat_const hol_name, apfst_K smt_name))
        native_fp_infos @
      List.map
        (fn {hol_name, smt_name} : native_fp_info =>
          (smtfloat_const hol_name, fp_special_encoding smt_name))
        native_fp_special_infos @ [
      (smtfloat_const "smtfp_from_ieee_bv", fp_target_encoding "to_fp"),
      (smtfloat_const "smtfp_to_fp", fp_target_encoding "to_fp"),
      (smtfloat_const "smtfp_from_real", fp_target_encoding "to_fp"),
      (smtfloat_const "smtfp_from_sbv", fp_target_encoding "to_fp"),
      (smtfloat_const "smtfp_from_ubv",
        fp_target_encoding "to_fp_unsigned"),
      (smtfloat_const "smtfp_to_ubv", fp_to_bv_encoding "fp.to_ubv"),
      (smtfloat_const "smtfp_to_sbv", fp_to_bv_encoding "fp.to_sbv")
    ]

    val builtin_symbol_encodings = [
      (* Core *)
      (boolSyntax.T, apfst_K "true"),
      (boolSyntax.F, apfst_K "false"),
      (boolSyntax.negation, apfst_K "not"),
      (boolSyntax.implication, apfst_K "=>"),
      (boolSyntax.conjunction, apfst_K "and"),
      (boolSyntax.disjunction, apfst_K "or"),
      (Term.prim_mk_const {Thy="HolSmt", Name="xor"}, apfst_K "xor"),
      (boolSyntax.equality, apfst_K "="),
      (* The parser represents SMT-LIB Core.distinct as ALL_DISTINCT over a
         HOL list.  The list is only an internal n-ary encoding: emit its
         elements as the direct SMT-LIB arguments rather than translating the
         wrapper as a datatype value.  SMT-LIB requires at least two arguments;
         the corresponding shorter HOL lists are vacuously distinct. *)
      (listSyntax.all_distinct_tm, fn (_, ts) =>
        one_arg (fn list_tm =>
          case Lib.fst (listSyntax.dest_list list_tm) of
            elements as _ :: _ :: _ => ("distinct", elements)
          | _ => ("true", [])) ts),
      (boolSyntax.conditional, apfst_K "ite"),
      (* UnicodeStrings symbols are reached only through the smtstr operators
         appended from 'native_string_encodings'.  Encoding HOL's STRCAT and
         friends directly would emit str.* applied to arguments whose sort is
         no longer String (see 'builtin_types'). *)
      (* Reals_Ints *)
      (* numerals (excluding 'intSyntax.negate_tm') *)
      (Term.mk_var ("x", intSyntax.int_ty), Lib.apfst (fn tm =>
        if intSyntax.is_int_literal tm andalso
           not (intSyntax.is_negated tm) then
          let
            val i = intSyntax.int_of_term tm
            val s = Arbint.toString (Arbint.abs i)
            val s = String.substring (s, 0, String.size s - 1)
          in
            if Arbint.< (i, Arbint.zero) then
              "(- " ^ s ^ ")"
            else
              s
          end
        else
          raise ERR "<builtin_symbols.x:int>"
            "not a numeral (negated?)")),
      (intSyntax.negate_tm, apfst_K "-"),
      (intSyntax.Num_tm, apfst_K "abs"),
      (intSyntax.minus_tm, apfst_K "-"),
      (intSyntax.plus_tm, apfst_K "+"),
      (intSyntax.mult_tm, apfst_K "*"),
      (Term.prim_mk_const {Thy="integer", Name="ediv"}, apfst_K "div"),
      (Term.prim_mk_const {Thy="integer", Name="emod"}, apfst_K "mod"),
      (intSyntax.absval_tm, apfst_K "abs"),
      (intSyntax.divides_tm, fn (_, ts) =>
        two_args (fn (divisor, dividend) =>
          ("=", literal_int_divides_mod_eq (divisor, dividend))) ts),
      (intSyntax.leq_tm, apfst_K "<="),
      (intSyntax.less_tm, apfst_K "<"),
      (intSyntax.geq_tm, apfst_K ">="),
      (intSyntax.greater_tm, apfst_K ">"),
      (* decimals (excluding 'realSyntax.negate_tm') *)
      (Term.mk_var ("x", realSyntax.real_ty), Lib.apfst (fn tm =>
        if realSyntax.is_real_literal tm andalso
           not (realSyntax.is_negated tm)
            then
          let
            val i = realSyntax.int_of_term tm
            val s = Arbint.toString (Arbint.abs i)
            val s = String.substring (s, 0, String.size s - 1)
            val s = s ^ ".0"
          in
            if Arbint.< (i, Arbint.zero) then
              "(- " ^ s ^ ")"
            else
              s
          end
        else
          raise ERR "<builtin_symbols.x:real>"
            "not a decimal (negated?)")),
      (realSyntax.negate_tm, apfst_K "-"),
      (realSyntax.minus_tm, apfst_K "-"),
      (realSyntax.plus_tm, apfst_K "+"),
      (realSyntax.mult_tm, apfst_K "*"),
      (Term.prim_mk_const {Thy="HolSmt", Name="smt_rdiv"}, apfst_K "/"),
      (realSyntax.leq_tm, apfst_K "<="),
      (realSyntax.less_tm, apfst_K "<"),
      (realSyntax.geq_tm, apfst_K ">="),
      (realSyntax.greater_tm, apfst_K ">"),
      (intrealSyntax.real_of_int_tm, apfst_K "to_real"),
      (intrealSyntax.INT_FLOOR_tm, apfst_K "to_int"),
      (* SMT-LIB has no ceiling operator, but HOL's integer ceiling has the
         closed-form definition ceil r = -floor (-r).  Encode that expression
         directly instead of introducing a quantified defining axiom. *)
      (intrealSyntax.INT_CEILING_tm, fn (_, ts) =>
        one_arg (fn r =>
          ("-", [Term.mk_comb
            (intrealSyntax.INT_FLOOR_tm,
             Term.mk_comb
               (realSyntax.negate_tm, r))])) ts),
      (intrealSyntax.is_int_tm, apfst_K "is_int"),
      (* bit-vector constants *)
      (Term.mk_var ("x", wordsSyntax.mk_word_type Type.alpha),
       Lib.apfst (fn tm =>
        if wordsSyntax.is_word_literal tm then
          let
            val value = wordsSyntax.dest_word_literal tm
            val width = numeric_word_dimension tm
          in
            "(_ bv" ^ Arbnum.toString value ^ " " ^ Arbnum.toString width ^ ")"
          end
        else
          raise ERR "<builtin_symbols.x:'a word>"
            "not a word literal")),
      (wordsSyntax.word_concat_tm, fn (t, ts) =>
        two_args (fn (w1, w2) =>
          let
            (* make sure that the result in HOL has the expected width *)
            val dim1 = numeric_word_dimension w1
            val dim2 = numeric_word_dimension w2
            val rngty = instantiated_result_type t
            val rngdim = numeric_word_type_width rngty
            val _ = if rngdim = Arbnum.+ (dim1, dim2) then
                ()
              else (
                if Library.trace () > 0 then
                  WARNING "translate_term" "word_concat: wrong result type"
                else
                  ();
                raise ERR
                  "<builtin_symbols.word_concat_tm>" "wrong result type"
              )
          in
            ("concat", ts)
          end) ts),
      (wordsSyntax.word_extract_tm, fn (t, ts) =>
        three_args (fn (i, j, w) =>
          let
            (* make sure that j <= i < dim(w) *)
            val i = numSyntax.dest_numeral i
            val j = numSyntax.dest_numeral j
            val dim = numeric_word_dimension w
            val _ = if Arbnum.<= (j, i) then
                ()
              else (
                if Library.trace () > 0 then
                  WARNING "translate_term"
                    "word_extract: second index larger than first"
                else
                  ();
                raise ERR
                  "<builtin_symbols.word_extract_tm>"
                  "second index larger than first"
              )
            val _ = if Arbnum.< (i, dim) then
                ()
              else (
                if Library.trace () > 0 then
                  WARNING "translate_term"
                    "word_extract: first index too large"
                else
                  ();
                raise ERR
                  "<builtin_symbols.word_extract_tm>"
                  "first index too large"
              )
            (* make sure that the result in HOL has the expected width *)
            val rngty = instantiated_result_type t
            val rngdim = numeric_word_type_width rngty
            val _ = if rngdim = Arbnum.+ (Arbnum.- (i, j), Arbnum.one) then
                ()
              else (
                if Library.trace () > 0 then
                  WARNING "translate_term" "word_extract: wrong result type"
                else
                  ();
                raise ERR
                  "<builtin_symbols.word_extract_tm>" "wrong result type"
              )
          in
            ("(_ extract " ^ Arbnum.toString i ^ " " ^ Arbnum.toString j ^ ")",
              [w])
          end) ts),
      (wordsSyntax.word_1comp_tm, apfst_fixed_width "bvnot"),
      (wordsSyntax.word_and_tm, apfst_fixed_width "bvand"),
      (wordsSyntax.word_or_tm, apfst_fixed_width "bvor"),
      (wordsSyntax.word_nand_tm, apfst_fixed_width "bvnand"),
      (wordsSyntax.word_nor_tm, apfst_fixed_width "bvnor"),
      (wordsSyntax.word_xor_tm, apfst_fixed_width "bvxor"),
      (wordsSyntax.word_xnor_tm, apfst_fixed_width "bvxnor"),
      (wordsSyntax.word_2comp_tm, apfst_fixed_width "bvneg"),
      (wordsSyntax.word_compare_tm, apfst_fixed_width "bvcomp"),
      (wordsSyntax.word_add_tm, apfst_fixed_width "bvadd"),
      (wordsSyntax.word_sub_tm, apfst_fixed_width "bvsub"),
      (wordsSyntax.word_mul_tm, apfst_fixed_width "bvmul"),
      (* word_quot, word_div and word_smod differ from bvsdiv, bvudiv and
         bvsmod at a zero divisor; WORD_SIMP_TAC rewrites them to these *)
      (Term.prim_mk_const {Thy="HolSmt", Name="smt_bvsdiv"},
        apfst_fixed_width "bvsdiv"),
      (wordsSyntax.word_rem_tm, apfst_fixed_width "bvsrem"),
      (Term.prim_mk_const {Thy="HolSmt", Name="smt_bvsmod"},
        apfst_fixed_width "bvsmod"),
      (Term.prim_mk_const {Thy="HolSmt", Name="smt_bvudiv"},
        apfst_fixed_width "bvudiv"),
      (smt_bv2nat_tm, apfst_fixed_width "bv2nat"),
      (smt_int2bv_tm, fn (t, ts) =>
        ("(_ int2bv " ^
         Arbnum.toString
           (numeric_word_type_width (instantiated_result_type t)) ^ ")",
         ts)),
      (wordsSyntax.word_mod_tm, apfst_fixed_width "bvurem"),
      (* shift operations with two bit-vector arguments; the corresponding HOL
         shift operations that take a numeral as their second argument are not
         supported in SMT-LIB *)
      (wordsSyntax.word_lsl_bv_tm, apfst_fixed_width "bvshl"),
      (wordsSyntax.word_lsr_bv_tm, apfst_fixed_width "bvlshr"),
      (wordsSyntax.word_asr_bv_tm, apfst_fixed_width "bvashr"),
      (wordsSyntax.word_replicate_tm, fn (t, ts) =>
        two_args (fn (n, w) =>
          let
            val n = numSyntax.dest_numeral n
            (* make sure that the result in HOL has the expected width *)
            val dim = numeric_word_dimension w
            val rngty = instantiated_result_type t
            val rngdim = numeric_word_type_width rngty
            val _ = if rngdim = Arbnum.* (n, dim) then
                ()
              else (
                if Library.trace () > 0 then
                  WARNING "translate_term" "word_replicate: wrong result type"
                else
                  ();
                raise ERR
                  "<builtin_symbols.word_replicate_tm>"
                  "wrong result type"
              )
          in
            ("(_ repeat " ^ Arbnum.toString n ^ ")", [w])
          end) ts),
      (wordsSyntax.w2w_tm, fn (t, ts) =>
        one_arg (fn w =>
          let
            (* make sure that the result in HOL is at least as long as 'w' *)
            val dim = numeric_word_dimension w
            val rngty = instantiated_result_type t
            val rngdim = numeric_word_type_width rngty
            val _ = if Arbnum.>= (rngdim, dim) then
                ()
              else (
                if Library.trace () > 0 then
                  WARNING "translate_term" "w2w: result type too short"
                else
                  ();
                raise ERR
                  "<builtin_symbols.w2w_tm>" "result type too short"
              )
            val n = Arbnum.- (rngdim, dim)
          in
            ("(_ zero_extend " ^ Arbnum.toString n ^ ")", [w])
          end) ts),
      (wordsSyntax.sw2sw_tm, fn (t, ts) =>
        one_arg (fn w =>
          let
            (* make sure that the result in HOL is at least as long as 'w' *)
            val dim = numeric_word_dimension w
            val rngty = instantiated_result_type t
            val rngdim = numeric_word_type_width rngty
            val _ = if Arbnum.>= (rngdim, dim) then
                ()
              else (
                if Library.trace () > 0 then
                  WARNING "translate_term" "sw2sw: result type too short"
                else
                  ();
                raise ERR
                  "<builtin_symbols.sw2sw_tm>" "result type too short"
              )
            val n = Arbnum.- (rngdim, dim)
          in
            ("(_ sign_extend " ^ Arbnum.toString n ^ ")", [w])
          end) ts),
      (* rotation by a numeral; the corresponding HOL rotation operations that
         take two bit-vector arguments are not supported in SMT-LIB *)
      (wordsSyntax.word_rol_tm, fn (t, ts) =>
        (
          apfst_fixed_width "rotate_left" (t, ());
          two_args (fn (w, n) =>
            ("(_ rotate_left " ^ Arbnum.toString (numSyntax.dest_numeral n)
              ^ ")", [w])) ts
        )),
      (wordsSyntax.word_ror_tm, fn (t, ts) =>
        (
          apfst_fixed_width "rotate_right" (t, ());
          two_args (fn (w, n) =>
            ("(_ rotate_right " ^
           Arbnum.toString (numSyntax.dest_numeral n)
              ^ ")", [w])) ts
        )),
      (wordsSyntax.word_lo_tm, apfst_fixed_width "bvult"),
      (wordsSyntax.word_ls_tm, apfst_fixed_width "bvule"),
      (wordsSyntax.word_hi_tm, apfst_fixed_width "bvugt"),
      (wordsSyntax.word_hs_tm, apfst_fixed_width "bvuge"),
      (wordsSyntax.word_lt_tm, apfst_fixed_width "bvslt"),
      (wordsSyntax.word_le_tm, apfst_fixed_width "bvsle"),
      (wordsSyntax.word_gt_tm, apfst_fixed_width "bvsgt"),
      (wordsSyntax.word_ge_tm, apfst_fixed_width "bvsge")
    ] @ native_fp_encodings @ native_string_encodings

  in builtin_symbol_encodings end

  val builtin_symbols =
    List.foldl (Lib.uncurry Net.insert) Net.empty builtin_symbol_encodings

  (* The (theory, name) pairs of the constant-headed builtin symbols, so that
     `has_ranked_semantics` can test membership in O(log n) rather than
     scanning `builtin_symbol_encodings` with `Term.same_const` per node. *)
  val builtin_const_names =
    List.foldl
      (fn ((builtin, _), acc) =>
        if Term.is_const builtin then
          let val {Thy, Name, ...} = Term.dest_thy_const builtin
          in Redblackset.add (acc, (Thy, Name)) end
        else acc)
      (Redblackset.empty (Lib.pair_compare (String.compare, String.compare)))
      builtin_symbol_encodings

  (* The declared arity of a constant depends only on its (theory, name), and
     'translate_term' asks for the same rator up to four times per application
     node; cache the symbol-table lookup and the type traversal. *)
  val declared_const_arities = ThreadCell.new (fn () => (Redblackmap.mkDict
    (Lib.pair_compare (String.compare, String.compare)) :
      (string * string, int) Redblackmap.dict))

  fun declared_const_arity c =
    let
      val {Thy, Name, ...} = Term.dest_thy_const c
    in
      case Redblackmap.peek (!(declared_const_arities ()), (Thy, Name)) of
        SOME arity => arity
      | NONE =>
        let
          val generic = Term.prim_mk_const {Thy = Thy, Name = Name}
          val (doms, _) = boolSyntax.strip_fun (Term.type_of generic)
          val arity = List.length doms
        in
          declared_const_arities () :=
            Redblackmap.insert
              (!(declared_const_arities ()), (Thy, Name), arity);
          arity
        end
    end

  (* SMT-LIB type and function names are uniformly generated as "tN"
     and "vN", respectively, where N is a number. Prefixes must be
     distinct. *)

  val ty_prefix = "t"  (* for types *)
  val tm_prefix = "v"  (* for terms *)
  val bv_prefix = "b"  (* for bound variables *)

  fun first_success f [] = NONE
    | first_success f (x :: xs) =
      SOME (f x) handle _ => first_success f xs

  fun has_type_builtin ty =
    Option.isSome (first_success (fn (_, f) => f ty)
      (TypeNet.match (builtin_types, ty)))

  fun is_function_type ty = Lib.can Type.dom_rng ty

  (* A list type is recursive when its element type leads back to the list
     itself through datatype constructor fields or function types, as in
     tree = Leaf | Node of tree list. *)
  fun is_recursive_list_type ty =
    let
      fun constructor_doms ty = List.concat (List.map
        (Lib.fst o boolSyntax.strip_fun o Term.type_of o
         TypeBasePure.cinst ty) (TypeBase.constructors_of ty))
        handle Feedback.HOL_ERR _ => []
      fun reaches _ [] = false
        | reaches seen (t :: ts) =
          if Type.compare (t, ty) = EQUAL then true
          else if HOLset.member (seen, t) orelse has_type_builtin t then
            reaches seen ts
          else
            let
              val seen = HOLset.add (seen, t)
              val pending = if is_function_type t then
                  let val (dom, rng) = Type.dom_rng t
                  in dom :: rng :: ts end
                else constructor_doms t @ ts
            in reaches seen pending end
    in
      reaches (HOLset.empty Type.compare) [listSyntax.dest_list_type ty]
    end

  (* Lists are the native model of SMT sequences, except for HOL strings and
     recursive lists.  Strings must retain Phase 4's str_inj/smtstr route
     rather than being silently reclassified as arbitrary (Seq Char) content.
     Recursive lists stay algebraic datatypes: a datatype recursing through
     Seq is nested-recursive, which cvc5 rejects. *)
  fun seq_reglan_element ty =
    case Lib.total Type.dest_thy_type ty of
      SOME {Thy = "HolSmt", Tyop = "smtseq_reglan", Args = [elem]} =>
        SOME elem
    | _ => NONE

  fun is_native_sequence_type ty =
    listSyntax.is_list_type ty andalso
    Type.compare (ty, stringSyntax.string_ty) <> EQUAL andalso
    not (is_recursive_list_type ty)

  (* Whether a list operator's type applies it at a recursive list type,
     which keeps it off the Seq model. *)
  fun has_recursive_list_signature ty =
    let val (doms, rng) = boolSyntax.strip_fun ty in
      List.exists (fn ty => listSyntax.is_list_type ty andalso
        is_recursive_list_type ty) (rng :: doms)
    end

  fun native_sequence_signature nth ty =
    if nth then is_native_sequence_type (Lib.fst (Type.dom_rng ty))
    else not (has_recursive_list_signature ty)

  (* Checked Seq replay is introduced by TASK_18.  Until then, proof
     requests retain the old datatype encoding while oracle emission uses the
     native surface. *)
  val current_native_sequence_emission = ThreadCell.new (fn () => true)

  (* Some collection encodings introduce quantifiers which have no HOL binder
     in the source goal.  Every such emitter must construct its SMT-LIB forall
     through this helper, so logic selection and solver command policy observe
     the syntax that was actually emitted. *)
  val current_generated_forall_emissions = ThreadCell.new (fn () => 0)

  (* Output constructors are pure: they preserve byte order and do not
     render child documents. Sorts and symbol names remain plain strings. *)
  fun render_output document =
    let
      val reversed = ref []
      val _ = SmtLib_OutputFragments.render
        (fn fragment => reversed := fragment :: !reversed) document
    in String.concat (List.rev (!reversed)) end

  fun output_generated_forall declarations body =
    (current_generated_forall_emissions () :=
       !(current_generated_forall_emissions ()) + 1;
     SmtLib_OutputFragments.concat
       [SmtLib_OutputFragments.text
          ("(forall (" ^ String.concatWith " " declarations ^ ") "),
        body, SmtLib_OutputFragments.text ")"])

  (* Snapshot a translation-context cell now; the returned thunk puts it
     back.  Each cell then costs one list entry rather than a declaration,
     a save and a restore that must be kept in step. *)
  fun save_cell r = let val saved = !r in fn () => r := saved end

  fun restore_cells restorers = List.app (fn f => f ()) restorers

  (* exported below *)
  val drop_untranslatable_assumptions : bool Thread_Data.var =
    Thread_Data.var ()

  fun dropping_untranslatable () =
    Thread_Data.get drop_untranslatable_assumptions = SOME true

  fun sequence_element_type tm =
    if is_native_sequence_type (Term.type_of tm) then
      listSyntax.dest_list_type (Term.type_of tm)
    else
      raise ERR "sequence_element_type" "not a native sequence term"

  fun smt_sort_of_type regime tydict ty =
    if !(current_native_sequence_emission ()) andalso
       is_native_sequence_type ty then
      "(Seq " ^ smt_sort_of_type regime tydict
        (listSyntax.dest_list_type ty) ^ ")"
    else if Option.isSome (seq_reglan_element ty) then
      "(RegEx (Seq " ^ smt_sort_of_type regime tydict
        (valOf (seq_reglan_element ty)) ^ "))"
    else if is_function_type ty then
      (case regime of
         HigherOrder Standard27 =>
           let
             val (doms, rng) = boolSyntax.strip_fun ty
             val names = List.map (smt_sort_of_type regime tydict)
               (doms @ [rng])
           in
             "(-> " ^ String.concatWith " " names ^ ")"
           end
       | _ =>
           let
             val (dom, rng) = Type.dom_rng ty
           in
             "(Array " ^ smt_sort_of_type regime tydict dom ^ " " ^
             smt_sort_of_type regime tydict rng ^ ")"
           end)
    else
      case first_success (fn (_, f) => f ty)
          (TypeNet.match (builtin_types, ty)) of
        SOME name => name
      | NONE => Redblackmap.find (tydict, ty)

  (* structural term/type helpers shared via Library (see Library.sml) *)
  val type_contains = Library.type_contains_pure
  val type_contains_word = Library.type_contains_word
  val type_contains_int = Library.type_contains_int
  val type_contains_real = Library.type_contains_real
  fun type_has_name thy tyop ty =
    let val {Thy, Tyop, ...} = Type.dest_thy_type ty in
      Thy = thy andalso Tyop = tyop
    end
    handle Feedback.HOL_ERR _ => false
  fun type_is_smtfp ty =
    type_has_name "smtfloat" "smtfp" ty orelse
    type_has_name "smtfloat" "smt_rounding" ty
  fun type_is_binary_ieee_float ty =
    type_has_name "binary_ieee" "float" ty
  fun type_contains_fp ty =
    Library.type_contains_pure_with
      (fn ty => #2 (Type.dest_type ty) handle Feedback.HOL_ERR _ => [])
      type_is_smtfp ty
  (* smtstr only, which is exactly the set of types that 'builtin_types' maps
     to the SMT-LIB String sort; HOL's :string is an ordinary HOL type here. *)
  val type_contains_string = Library.type_contains_string

  fun type_contains_function ty =
    type_contains is_function_type ty

  val same_const = Library.same_const

  (* Simple, paired and parallel lets.  A function binding keeps its
     abstraction as the bound value: `let f x = e` binds f to a lambda.
     Only HOL_ERR triggers a fallback; any other exception propagates. *)
  fun dest_carrier_let term =
    let
      fun not_a_let () = Feedback.mk_HOL_ERR "pairSyntax" "dest_anylet"
        "not a \"let\"-term"
      fun peel [] body = ([],body)
        | peel (value :: values) function =
            let
              val (pattern,rest) = pairSyntax.dest_pabs function
              val (bindings,body) = peel values rest
            in ((pattern,value) :: bindings,body) end
      fun split_pair value =
        case Lib.total pairSyntax.dest_pair value of
          SOME components => components
        | NONE =>
            let
              val (left_ty,right_ty) =
                pairSyntax.dest_prod (Term.type_of value)
              val left = Term.genvar left_ty
              val right = Term.genvar right_ty
              fun select variable =
                pairSyntax.mk_pair_case {pairtm = value,
                  ftm = Term.list_mk_abs ([left,right],variable)}
            in (select left,select right) end
      fun flatten ((pattern,value), bindings) =
        if Term.is_var pattern then (pattern,value) :: bindings
        else
          let
            val (left,right) = pairSyntax.dest_pair pattern
            val (first,second) = split_pair value
          in flatten ((left,first), flatten ((right,second), bindings)) end
      fun parallel current values =
        let val (function,value) = boolSyntax.dest_let current
        in if boolSyntax.is_let function then
            parallel function (value :: values)
          else peel (value :: values) function
        end
    in
      let
        val (bindings,body) = parallel term []
      in (List.foldr flatten [] bindings,body) end
      handle Feedback.HOL_ERR _ => raise not_a_let ()
    end

  (* HOL represents a set as an ordinary predicate, so the outbound boundary
     records set *terms*, rather than treating every `a -> bool` as a Set.
     The context is installed for one translation only. It lets cvc5 print
     its finite-set sort without changing unrelated predicate sorts. *)
  datatype set_backend = Z3Set | CVC5NativeSet | CVC5ArraySet

  val current_set_backend = ThreadCell.new (fn () => Z3Set)
  val empty_marked_terms = Redblackset.empty Term.compare
  val current_set_terms = ThreadCell.new (fn () => empty_marked_terms)
  val current_raw_num_terms = ThreadCell.new (fn () => empty_marked_terms)
  val empty_collection_function_arguments :
      (Term.term, (int, Term.term) Redblackmap.dict) Redblackmap.dict =
    Redblackmap.mkDict Term.compare
  val current_collection_function_arguments =
    ThreadCell.new (fn () => empty_collection_function_arguments)

  fun index_collection_function_arguments arguments =
    let
      fun add ((function, index, argument), functions) =
        let
          val positions = case Redblackmap.peek (functions, function) of
              SOME positions => positions
            | NONE => Redblackmap.mkDict Int.compare
        in
          Redblackmap.insert (functions, function,
            Redblackmap.insert (positions, index, argument))
        end
    in
      (* Earlier arguments take precedence for each function and position. *)
      List.foldr add empty_collection_function_arguments arguments
    end

  fun contextual_collection_argument function index =
    case Redblackmap.peek
           (!(current_collection_function_arguments ()), function) of
      SOME positions => Redblackmap.peek (positions, index)
    | NONE => NONE

  val empty_contextual_signatures =
    SmtLib_CollectionApplicationAnalysis.empty_contextual_signatures
  structure CollectionApplications = SmtLib_CollectionApplicationAnalysis
  val current_contextual_signatures =
    ThreadCell.new (fn () => empty_contextual_signatures)

  fun contextual_signature_argument function index =
    case CollectionApplications.contextual_argument
      (!(current_contextual_signatures ())) function index of
      SOME arg => SOME arg
    | NONE => contextual_collection_argument function index

  fun contextual_signature_result function index =
    CollectionApplications.contextual_result
      (!(current_contextual_signatures ())) function index

  fun contextual_signature_limits function =
    CollectionApplications.contextual_limits
      (!(current_contextual_signatures ())) function

  val native_set_heads = [
    pred_setSyntax.in_tm, pred_setSyntax.insert_tm, pred_setSyntax.delete_tm,
    pred_setSyntax.union_tm, pred_setSyntax.inter_tm, pred_setSyntax.diff_tm,
    pred_setSyntax.compl_tm, pred_setSyntax.subset_tm, pred_setSyntax.empty_tm,
    pred_setSyntax.univ_tm, pred_setSyntax.card_tm
  ]

  fun is_native_set_head tm =
    List.exists (fn head => same_const head tm) native_set_heads

  fun is_set_type tm =
    pred_setSyntax.is_set_type (Term.type_of tm)
    handle Feedback.HOL_ERR _ => false

  fun set_element_type tm =
    if is_set_type tm then Lib.fst (Type.dom_rng (Term.type_of tm))
    else raise ERR "set_element_type" "not a set-valued term"

  fun mem_aconv tm = List.exists (Term.aconv tm)

  (* Record only terms at set-typed positions.  Recording all arguments of
     INSERT, for example, incorrectly declares its element as a Set. *)
  fun classify_set_marker (tm, rator) =
    let val same_head = same_const rator in
      if same_head pred_setSyntax.in_tm then
        SmtLib_CollectionMarkers.Membership
      else if same_head pred_setSyntax.card_tm orelse
              same_head pred_setSyntax.finite_tm then
        SmtLib_CollectionMarkers.UnaryObservation
      else if same_head pred_setSyntax.insert_tm then
        SmtLib_CollectionMarkers.Insert
      else if same_head pred_setSyntax.delete_tm then
        SmtLib_CollectionMarkers.Delete
      else if same_head pred_setSyntax.union_tm orelse
              same_head pred_setSyntax.inter_tm orelse
              same_head pred_setSyntax.diff_tm then
        SmtLib_CollectionMarkers.BinaryConstruction
      else if same_head pred_setSyntax.compl_tm then
        SmtLib_CollectionMarkers.UnaryConstruction
      else if same_head pred_setSyntax.subset_tm then
        SmtLib_CollectionMarkers.Inclusion
      else if pred_setSyntax.is_empty tm orelse pred_setSyntax.is_univ tm then
        SmtLib_CollectionMarkers.Literal
      else if same_head boolSyntax.equality then
        SmtLib_CollectionMarkers.Equality {seed = true}
      else if same_head combinSyntax.update_tm then
        SmtLib_CollectionMarkers.Update
      else SmtLib_CollectionMarkers.Other
    end

  fun parsed_bag_literal_children dialect tm =
    if dialect = Standard27 then
      Option.map (fn (element, count) => [element, count])
        (Lib.total dest_parsed_bag_literal tm)
    else NONE

  (* The abstraction in a lexical LET is binding syntax. Walk its actual
     body, even when the abstraction itself looks like a parsed literal. *)
  fun collection_let_children tm =
    if boolSyntax.is_let tm then
      Option.map (fn (bindings,body) => body :: List.map Lib.snd bindings)
        (Lib.total dest_carrier_let tm)
    else NONE

  fun collection_abstraction_children dialect tm =
    let val body = Term.body tm in
      Option.getOpt (parsed_bag_literal_children dialect tm, [body])
    end

  fun collection_special_children dialect tm =
    case if dialect = Standard27 then collection_let_children tm else NONE of
      SOME children => children
    | NONE => collection_abstraction_children dialect tm

  fun set_marker_operations dialect : SmtLib_CollectionMarkers.operations =
    {special_children = collection_special_children dialect,
     dest_let = dest_carrier_let,
     is_collection_type = is_set_type,
     classify = classify_set_marker}

  fun collect_native_set_terms operations =
    SmtLib_CollectionMarkers.collect operations
      {propagate_bindings = true, visit_prefix = false}

  fun is_marked_set_term tm = Redblackset.member (!(current_set_terms ()), tm)

  fun is_marked_raw_number tm =
    Redblackset.member (!(current_raw_num_terms ()), tm)

  val finite_element_type = Library.finite_element_type

  (* Bags are likewise functions in HOL, but their integer-valued array
     representation must remain distinct from arbitrary functions. *)
  datatype bag_backend = Z3ArrayBag | CVC5NativeBag | CVC5ArrayBag

  val current_bag_backend = ThreadCell.new (fn () => Z3ArrayBag)
  val current_bag_terms = ThreadCell.new (fn () => empty_marked_terms)

  fun bag_const name = Term.prim_mk_const {Thy = "bag", Name = name}

  val bag_in_tm = bag_const "BAG_IN"
  val bag_merge_tm = bag_const "BAG_MERGE"
  val bag_inter_tm = bag_const "BAG_INTER"
  val finite_bag_tm = bag_const "FINITE_BAG"

  val native_bag_heads = [
    bag_in_tm, bagSyntax.BAG_INSERT_tm, bagSyntax.BAG_UNION_tm,
    bagSyntax.BAG_DIFF_tm, bag_merge_tm, bag_inter_tm,
    bagSyntax.SUB_BAG_tm, bagSyntax.BAG_CARD_tm, bagSyntax.EMPTY_BAG_tm
  ]

  fun is_native_bag_head tm =
    List.exists (fn head => same_const head tm) native_bag_heads

  fun is_bag_type tm = bagSyntax.is_bag_ty (Term.type_of tm)

  fun bag_element_type tm =
    if is_bag_type tm then bagSyntax.base_type tm
    else raise ERR "bag_element_type" "not a bag-valued term"

  fun datatype_case_head head =
    Term.is_const head andalso
    not (same_const head boolSyntax.conditional) andalso
    (case Lib.total Type.dom_rng (Term.type_of head) of
       NONE => false
     | SOME (domain,_) =>
         case TypeBase.fetch domain of
           SOME info => same_const head (TypeBasePure.case_const_of info)
         | NONE => false)
    handle Feedback.HOL_ERR _ => false

  fun bag_literal_results definite scoped inventory =
    let
      val lets = Susp.delay (fn () =>
        List.foldl (fn (tm, values) =>
          if not (boolSyntax.is_let tm) then values
          else case Lib.total dest_carrier_let tm of
              NONE => values
            | SOME (bindings, _) =>
                List.foldl (fn ((var, value), values) =>
                  Redblackmap.insert (values, var, value)) values bindings)
          (Redblackmap.mkDict Term.compare) (Susp.force inventory))
      val results = ref (Redblackmap.mkDict Term.compare)
      fun literal current =
        if Term.is_abs current then is_parsed_bag_literal current
        else if Term.is_var current then
          scoped andalso (case Redblackmap.peek (!results, current) of
              SOME result => result
            | NONE =>
                let
                  val result =
                    case Redblackmap.peek (Susp.force lets, current) of
                      SOME value => literal value
                    | NONE => false
                in
                  results := Redblackmap.insert (!results, current, result);
                  result
                end)
        else if not (Term.is_comb current) then false
        else case Lib.total boolSyntax.dest_cond current of
          SOME (_, left, right) =>
            if definite then literal left andalso literal right
            else literal left orelse literal right
        | NONE =>
            case Lib.total dest_carrier_let current of
              SOME (_, body) => literal body
            | NONE => false
    in literal end

  fun classify_bag_marker dialect has_bag_literal_result (tm, rator) =
    let val same_head = same_const rator in
      if same_head bag_in_tm then
        SmtLib_CollectionMarkers.Membership
      else if same_head bagSyntax.BAG_CARD_tm orelse
              same_head finite_bag_tm then
        SmtLib_CollectionMarkers.UnaryObservation
      else if same_head bagSyntax.BAG_INSERT_tm then
        SmtLib_CollectionMarkers.Insert
      else if same_head bagSyntax.BAG_UNION_tm orelse
              same_head bagSyntax.BAG_DIFF_tm orelse
              same_head bag_merge_tm orelse same_head bag_inter_tm
      then SmtLib_CollectionMarkers.BinaryConstruction
      else if same_head bagSyntax.SUB_BAG_tm then
        SmtLib_CollectionMarkers.Inclusion
      (* Z3 emits parsed bag literals as arrays with an Int range. *)
      else if bagSyntax.is_empty tm orelse
              (dialect = Z3LambdaArray andalso Term.is_abs tm andalso
               is_parsed_bag_literal tm) then
        SmtLib_CollectionMarkers.Literal
      else if same_head boolSyntax.equality then
        SmtLib_CollectionMarkers.Equality {seed =
          dialect = Standard27 andalso
          (case Lib.total boolSyntax.dest_eq tm of
             SOME (left, right) =>
               is_bag_type left andalso
               (has_bag_literal_result left orelse has_bag_literal_result right)
           | NONE => false)}
      else if same_head combinSyntax.update_tm then
        SmtLib_CollectionMarkers.Update
      else SmtLib_CollectionMarkers.Other
    end

  fun bag_marker_operations dialect literal_result :
      SmtLib_CollectionMarkers.operations =
    {special_children = collection_special_children dialect,
     dest_let = dest_carrier_let,
     is_collection_type = is_bag_type,
     classify = classify_bag_marker dialect literal_result}

  fun collect_bag_markers operations =
    SmtLib_CollectionMarkers.collect operations
      {propagate_bindings = false, visit_prefix = true}
  (* Native cvc5 bags emit every bag literal as a Bag, wherever it occurs. *)
  fun is_marked_bag_term tm =
    Redblackset.member (!(current_bag_terms ()), tm) orelse
    (!(current_bag_backend ()) = CVC5NativeBag andalso
     is_parsed_bag_literal tm)

  fun unary_argument head tm =
    if Term.is_comb tm andalso same_const head (Term.rator tm) then
      SOME (Term.rand tm)
    else NONE

  val finite_set_hypothesis = unary_argument pred_setSyntax.finite_tm
  val finite_bag_hypothesis = unary_argument finite_bag_tm

  (* Inspect only the last two arguments, even on long application spines. *)
  fun binary_application tm =
    if Term.is_comb tm andalso Term.is_comb (Term.rator tm) then
      let val (operator,right) = Term.dest_comb tm
          val (head,left) = Term.dest_comb operator
      in SOME (head,left,right) end
    else NONE

  fun backend_selection_parts memoize has_evidence =
    let
      fun native_set tm = memoize "native-set" [] tm (fn () =>
        Term.is_var tm orelse pred_setSyntax.is_empty tm orelse
        pred_setSyntax.is_univ tm orelse
        (case binary_application tm of
           SOME (head,left,right) =>
             if same_const head pred_setSyntax.insert_tm then native_set right
             else if same_const head pred_setSyntax.delete_tm then
               native_set left
             else (same_const head pred_setSyntax.union_tm orelse
                   same_const head pred_setSyntax.inter_tm orelse
                   same_const head pred_setSyntax.diff_tm orelse
                   Option.isSome (unary_argument boolSyntax.conditional head))
                  andalso native_set left andalso native_set right
         | NONE => (case unary_argument pred_setSyntax.compl_tm tm of
             SOME set => native_set set | NONE => false)))
      fun finite_set evidence tm =
        memoize "finite-set" [evidence] tm (fn () =>
          finite_element_type (set_element_type tm) orelse
          has_evidence tm evidence orelse pred_setSyntax.is_empty tm orelse
          (case binary_application tm of
             SOME (head,left,right) =>
               if same_const head pred_setSyntax.insert_tm then
                 finite_set evidence right
               else if same_const head pred_setSyntax.delete_tm orelse
                       same_const head pred_setSyntax.diff_tm then
                 finite_set evidence left
               else if same_const head pred_setSyntax.union_tm then
                 finite_set evidence left andalso finite_set evidence right
               else if same_const head pred_setSyntax.inter_tm then
                 finite_set evidence left orelse finite_set evidence right
               else false
           | NONE => false))
      fun native_bag tm = memoize "native-bag" [] tm (fn () =>
        Term.is_var tm orelse bagSyntax.is_empty tm orelse
        is_parsed_bag_literal tm orelse
        (case binary_application tm of
           SOME (head,left,right) =>
             if same_const head bagSyntax.BAG_INSERT_tm then native_bag right
             else (same_const head bagSyntax.BAG_UNION_tm orelse
                   same_const head bagSyntax.BAG_DIFF_tm orelse
                   same_const head bag_merge_tm orelse
                   same_const head bag_inter_tm) andalso
                  native_bag left andalso native_bag right
         | NONE => false))
      fun finite_bag evidence tm =
        memoize "finite-bag" [evidence] tm (fn () =>
          has_evidence tm evidence orelse bagSyntax.is_empty tm orelse
          is_parsed_bag_literal tm orelse
          finite_element_type (bag_element_type tm) orelse
          (case binary_application tm of
             SOME (head,left,right) =>
               if same_const head bagSyntax.BAG_INSERT_tm then
                 finite_bag evidence right
               else if same_const head bagSyntax.BAG_DIFF_tm then
                 finite_bag evidence left
               else if same_const head bagSyntax.BAG_UNION_tm orelse
                       same_const head bag_merge_tm then
                 finite_bag evidence left andalso finite_bag evidence right
               else if same_const head bag_inter_tm then
                 finite_bag evidence left orelse finite_bag evidence right
               else false
           | NONE => false))
      fun shadowed tag is_collection native evidence roots =
        let
          fun uses_bound bound item =
            List.exists (fn free => mem_aconv free bound) (Term.free_vars item)
          fun visit bound current =
            memoize tag [evidence,bound] current (fn () =>
              (not (null bound) andalso is_collection (Term.type_of current)
               andalso native current
               andalso mem_aconv current evidence
               andalso List.exists (uses_bound bound) evidence) orelse
              (case Term.dest_term current of
                 Term.LAMB (binder,body) => visit (binder::bound) body
               | Term.COMB (left,right) =>
                   visit bound left orelse visit bound right
               | _ => false))
        in List.exists (visit []) roots end
      (* Only native type metadata enters these totalized type helpers. *)
      fun nested_type is_collection ty =
        let
          fun contains ty = is_collection ty orelse
            (List.exists contains (#2 (Type.dest_type ty))
             handle Feedback.HOL_ERR _ => false)
        in
          ((contains (listSyntax.dest_list_type ty)
            handle Feedback.HOL_ERR _ => false) orelse
           (case TypeBase.fetch ty of
              SOME info => List.exists (fn constructor =>
                List.exists contains
                  (#1 (boolSyntax.strip_fun (Term.type_of constructor))))
                (TypeBasePure.constructors_of info)
            | NONE => false)) handle Feedback.HOL_ERR _ => false
        end
      (* The elements of ALL_DISTINCT over a list literal, which is emitted
         as SMT-LIB [distinct] rather than as a list. *)
      fun distinct_literal_elements current =
        Option.mapPartial (Lib.total (Lib.fst o listSyntax.dest_list))
          (unary_argument listSyntax.all_distinct_tm current)
      fun nested_container tag is_collection roots =
        let fun visit current = memoize tag [] current (fn () =>
              case distinct_literal_elements current of
                SOME elements => List.exists visit elements
              | NONE =>
                  nested_type is_collection (Term.type_of current) orelse
                  (case Term.dest_term current of
                     Term.COMB (left,right) =>
                       visit left orelse visit right
                   | Term.LAMB (_,body) => visit body
                   | _ => false))
        in List.exists visit roots end
      fun native_sets (assumptions,goal) sets =
        let val evidence = List.mapPartial finite_set_hypothesis assumptions
            val roots = assumptions @ [goal]
        in not (null sets) andalso
          not (nested_container "nested-set" pred_setSyntax.is_set_type roots)
          andalso not (List.exists
            (Option.isSome o unary_argument pred_setSyntax.compl_tm) sets)
          andalso not (shadowed "shadow-set" pred_setSyntax.is_set_type
            native_set evidence roots) andalso
          not (List.exists
            (pred_setSyntax.is_set_type o set_element_type) sets)
          andalso List.all (fn set => native_set set andalso
            finite_set evidence set) sets end
      fun native_bags (assumptions,goal) bags =
        let val evidence = List.mapPartial finite_bag_hypothesis assumptions
            val roots = assumptions @ [goal]
        in not (null bags) andalso
          not (nested_container "nested-bag" bagSyntax.is_bag_ty roots) andalso
          not (shadowed "shadow-bag" bagSyntax.is_bag_ty native_bag
            evidence roots) andalso
          not (List.exists
            (bagSyntax.is_bag_ty o bag_element_type) bags) andalso
          List.all (fn bag => native_bag bag andalso
            finite_bag evidence bag) bags end
      fun nested_collections sets bags =
        let fun collection ty =
              pred_setSyntax.is_set_type ty orelse bagSyntax.is_bag_ty ty
        in List.exists (collection o set_element_type) sets orelse
           List.exists (collection o bag_element_type) bags
        end
      fun contains tag head current = memoize tag [] current (fn () =>
        Option.isSome (unary_argument head current) orelse
        (case Term.dest_term current of
           Term.COMB (left,right) =>
             contains tag head left orelse contains tag head right
         | Term.LAMB (_,body) => contains tag head body | _ => false))
      fun choose_backends cvc5 {goal,sets,bags,computed_set,computed_bag} =
        if not cvc5 then {set_backend=Z3Set,bag_backend=Z3ArrayBag}
        else
          let
            val sets_native = native_sets goal sets
            val bags_native = native_bags goal bags
            val nested = nested_collections sets bags
          in
            {set_backend =
               if sets_native andalso not (computed_set orelse nested)
               then CVC5NativeSet else CVC5ArraySet,
             bag_backend =
               if bags_native andalso not (computed_bag orelse nested)
               then CVC5NativeBag else CVC5ArrayBag}
          end
      fun card_refusal {set_backend,bag_backend} roots =
        if set_backend = CVC5ArraySet andalso
           List.exists (contains "set-card" pred_setSyntax.card_tm) roots
        then SOME "set.card requires a finiteness-entailing cvc5 goal"
        else if bag_backend = CVC5ArrayBag andalso
           List.exists (contains "bag-card" bagSyntax.BAG_CARD_tm) roots
        then SOME "bag.card requires a finiteness-entailing cvc5 goal"
        else NONE
    in
      {choose_backends=choose_backends,card_refusal=card_refusal,
       native_set_term=native_set,cvc5_native_bags=native_bags,
       finite_set_term=finite_set,finite_bag_term=finite_bag}
    end

  (* Only cvc5 consults finite evidence. *)
  val uncached_term_backend_selection =
    backend_selection_parts (fn _ => fn _ => fn _ => fn compute => compute ())
      (fn _ => fn _ => false)

  (* For long evidence lists, index the tail only when a second lookup
     passes the short prefix. Membership is up to alpha equivalence. *)
  fun new_term_finite_evidence () =
    let
      val indexes = ref []
      fun lookup current evidence =
        let
          fun tail rest =
            case List.find (fn (saved,_) =>
                Portable.pointer_eq (saved,evidence)) (!indexes) of
              SOME (_,table) =>
                Redblackset.member (Portable.HOLSusp.force table,current)
            | NONE =>
                let val table = Portable.HOLSusp.delay
                      (fn () => Redblackset.fromList Term.compare rest)
                in
                  indexes := (evidence,table) :: !indexes;
                  mem_aconv current rest
                end
          fun scan _ [] = false
            | scan 0 rest = tail rest
            | scan n (saved::rest) =
                Term.aconv current saved orelse scan (n-1) rest
        in scan 16 evidence end
    in lookup end

  fun application_fork compound (operator,operand) =
    compound operand andalso Term.is_comb operator andalso
    let val (head,first) = Term.dest_comb operator
    in compound first orelse compound head end

  fun new_term_backend_selection () =
    let
      val uncached = ref 32
      val cache = Portable.HOLSusp.delay (fn () => SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 31,
         plateau = 4093})
      fun compound tm = Term.is_comb tm orelse Term.is_abs tm
      (* Skip ordinary application spines so recursive walks of them stay
         tail recursive. Shared branches have two compound children. *)
      fun branches tm = Term.is_comb tm andalso
        let val (opr,arg) = Term.dest_comb tm
        in application_fork compound (opr,arg) orelse
           (Term.is_abs opr andalso compound arg)
        end
      fun memoize tag contexts current compute =
        if !uncached > 0 then (uncached := !uncached - 1; compute ())
        else if not (branches current) then compute ()
        else
          let
            val table = Portable.HOLSusp.force cache
            val rows = case SmtPointerTable.lookup table current of
                SOME rows => rows
              | NONE =>
                  let val rows = ref [] in
                    SmtPointerTable.insert table current rows; rows
                  end
            fun matches (saved,scopes,_) =
              tag = saved andalso ListPair.allEq Portable.pointer_eq
                (contexts,scopes)
          in
            case List.find matches (!rows) of
                SOME (_,_,result) => result
              | NONE =>
                  let val result = compute () in
                    rows := (tag,contexts,result) :: !rows;
                    result
                  end
          end
    in backend_selection_parts memoize (new_term_finite_evidence ()) end

  (* The shared first-order Seq surface is represented directly by stock list
     terms.  MAP and FOLDL below are the Z3-only higher-order extension. *)
  fun list_const name = Term.prim_mk_const {Thy = "list", Name = name}
  fun rich_list_const name =
    Term.prim_mk_const {Thy = "rich_list", Name = name}
  fun holsmt_const name = Term.prim_mk_const {Thy = "HolSmt", Name = name}

  val seq_append_tm = list_const "APPEND"
  val seq_length_tm = list_const "LENGTH"
  val seq_cons_tm = list_const "CONS"
  val seq_reverse_tm = list_const "REVERSE"
  val seq_prefix_tm = list_const "isPREFIX"
  val seq_lupdate_tm = list_const "LUPDATE"
  val seq_map_tm = list_const "MAP"
  val seq_foldl_tm = list_const "FOLDL"
  val seq_contains_tm = rich_list_const "IS_SUBLIST"
  val seq_suffix_tm = rich_list_const "IS_SUFFIX"
  val smt_seq_nth_tm = holsmt_const "smt_seq_nth"
  val smt_seq_extract_tm = holsmt_const "smt_seq_extract"
  val smt_seq_at_tm = holsmt_const "smt_seq_at"
  val smt_seq_indexof_tm = holsmt_const "smt_seq_indexof"
  val smt_seq_replace_tm = holsmt_const "smt_seq_replace"
  val smt_seq_replace_all_tm = holsmt_const "smt_seq_replace_all"
  val smt_seq_update_tm = holsmt_const "smt_seq_update"

  val z3_sequence_operators = List.map (Lib.apfst holsmt_const)
    [("smt_seq_mapi", "seq.mapi"),
     ("smt_seq_foldli", "seq.foldli"),
     ("smt_seq_last_indexof", "seq.last_indexof"),
     ("smt_seq_to_re", "seq.to.re"),
     ("smt_seq_in_re", "seq.in.re"),
     ("smt_seq_z3_replace_all", "str.replace_all"),
     ("smt_seq_replace_re", "str.replace_re"),
     ("smt_seq_replace_re_all", "str.replace_re_all")]
  val smt_seq_mapi_tm = holsmt_const "smt_seq_mapi"
  val smt_seq_foldli_tm = holsmt_const "smt_seq_foldli"
  (* Opening function abstractions through different binder APIs must
     preserve their identity in the collection inventory and emitter. *)
  fun function_binders_need_scope roots =
    let
      val binders = ref (Redblackmap.mkDict Term.compare)
      fun inspect term =
        if Term.is_abs term andalso
           is_function_type (Term.type_of (Term.bvar term)) then
          let val (variable,_) = Term.dest_abs term in
            case Redblackmap.peek (!binders,variable) of
              NONE => (binders := Redblackmap.insert (!binders,variable,term);
                       false)
            | SOME other => not (Portable.pointer_eq (other,term))
          end
        else false
      val repeated = List.exists (Library.exists_shared_subterm inspect) roots
      fun scalar_quantifier head =
        (same_const boolSyntax.universal head orelse
         same_const boolSyntax.existential head) andalso
        not (is_function_type
          (#1 (Type.dom_rng (#1 (Type.dom_rng (Term.type_of head))))))
      fun bulk_or_case head =
        datatype_case_head head orelse scalar_quantifier head orelse
        List.exists (same_const head)
          [seq_foldl_tm, smt_seq_mapi_tm, smt_seq_foldli_tm]
    in
      repeated orelse
      (Redblackmap.numItems (!binders) > 0 andalso
       (List.exists (Library.exists_shared_atom (Lib.K false) bulk_or_case)
          roots orelse
        isSome (HOLset.find
          (fn variable => Redblackmap.inDomain (!binders,variable))
          (SmtReplayImport.FVL_dag roots Term.empty_varset))))
    end

  fun scope_bag_variables dialect (goal as (assumptions, conclusion)) =
    let
      val roots = conclusion :: assumptions
      val has_let =
        List.exists (Library.contains_const boolSyntax.let_tm) roots
      val scope_literals = (has_let orelse dialect = Standard27) andalso
        List.exists (Library.exists_shared_subterm
          (fn tm => Term.is_abs tm andalso is_parsed_bag_literal tm)) roots
    in
      if has_let orelse scope_literals orelse function_binders_need_scope roots
      then
        let
          val used = ref (HOLset.empty String.compare)
          fun reserve term =
            (if Term.is_var term then
               used := HOLset.add (!used, #1 (Term.dest_var term))
             else ();
             false)
          val _ = List.app (ignore o
            Library.exists_shared_atom (Lib.K false) reserve) roots
          fun fresh_name ty =
            let val name = #1 (Term.dest_var (Term.genvar ty)) in
              if HOLset.member (!used, name) then fresh_name ty
              else (used := HOLset.add (!used, name); name)
            end
          val next_scope = ref 0
          val rewritten = SmtPointerTable.new
            {hint = fn (scope,tm) =>
               Word.xorb (Word.fromInt scope,
                 SmtReplayImport.pointer_code 4 tm),
             initial = 31, plateau = 4093}
          fun same_scope ((s,tm),(s',tm')) =
            s = s' andalso Portable.pointer_eq (tm,tm')
          fun open_abs fresh rename_body term =
            let
              val opened = if fresh then
                Term.rename_bvar (fresh_name (Term.type_of (Term.bvar term)))
                  term
                else term
              val (variable, body) = Term.dest_abs opened
              val _ = next_scope := !next_scope + 1
            in Term.mk_abs (variable, rename_body (!next_scope) body) end
          fun rename scope tm =
            if Term.is_abs tm then
              open_abs (is_function_type (Term.type_of (Term.bvar tm)) orelse
                (scope_literals andalso
                 (has_let orelse is_parsed_bag_literal tm))) rename tm
            else if Term.is_comb tm then
              let val (rator, rand) = Term.dest_comb tm in
                if same_const boolSyntax.let_tm rator then
                  Term.mk_comb (rator, rename_let_function scope rand)
                else SmtPointerTable.memo_with same_scope rewritten (scope,tm)
                  (fn () =>
                    Term.mk_comb (rename scope rator, rename scope rand))
              end
            else tm
          (* Distinct LET applications may share their function. Rename
             its binder spine per application, including paired lets. *)
          and rename_let_function scope tm =
            if Term.is_abs tm then open_abs true rename_let_function tm
            else if boolSyntax.is_let tm then
              let val (function, value) = boolSyntax.dest_let tm in
                boolSyntax.mk_let (rename_let_function scope function,
                  rename scope value)
              end
            else if Term.is_comb tm andalso
                    same_const pairSyntax.uncurry_tm (Term.rator tm) then
              Term.mk_comb (Term.rator tm,
                rename_let_function scope (Term.rand tm))
            else rename scope tm
        in ((List.map (rename 0) assumptions, rename 0 conclusion),
            has_let) end
      else (goal, false)
    end

  val z3_sequence_heads = List.map #1 z3_sequence_operators
  val z3_sequence_names = List.map (#Name o Term.dest_thy_const)
    z3_sequence_heads
  val smtstr_update_tm = smtstring_const "smtstr_update"
  val smtstr_rev_tm = smtstring_const "smtstr_rev"
  val z3_seq_nth_i_tm =
    Term.prim_mk_const {Thy = "smtstringz3", Name = "seq_nth_i"}
  val int_of_num_tm = Term.prim_mk_const {Thy="integer", Name="int_of_num"}

  val native_sequence_heads = [
    seq_append_tm, seq_cons_tm, seq_reverse_tm, seq_prefix_tm,
    seq_lupdate_tm, seq_map_tm, seq_foldl_tm, seq_contains_tm,
    seq_suffix_tm, smt_seq_nth_tm, smt_seq_extract_tm, smt_seq_at_tm,
    smt_seq_indexof_tm, smt_seq_replace_tm, smt_seq_replace_all_tm,
    smt_seq_update_tm] @ z3_sequence_heads

  fun collection_symbol head =
    let
      val builtin = Term.is_const head andalso
        let val {Thy,Name,...} = Term.dest_thy_const head
        in Redblackset.member (builtin_const_names,(Thy,Name)) end
    in (Term.is_var head orelse Term.is_const head) andalso
      not (builtin orelse datatype_case_head head orelse
        List.exists (same_const head) (seq_length_tm :: native_sequence_heads)
        orelse same_const head boolSyntax.conditional orelse
        same_const head boolSyntax.equality orelse
        same_const head boolSyntax.let_tm orelse
        same_const head combinSyntax.update_tm orelse
        is_native_set_head head orelse is_native_bag_head head)
    end

  fun query_subterms roots = List.concat (List.map Library.subterms roots)

  fun collection_closure_inventory dialect roots inventory =
    Susp.delay (fn () =>
      let val terms = Susp.force inventory in
        if List.exists (fn tm => boolSyntax.is_let tm orelse
             (dialect = Standard27 andalso Term.is_abs tm andalso
              is_parsed_bag_literal tm)) terms
        then
          let
            fun walk (tm, acc) =
              tm :: (case collection_let_children tm of
                SOME children => List.foldr walk acc children
              | NONE =>
                  if Term.is_comb tm then
                    let val (rator,rand) = Term.dest_comb tm
                    in walk (rator,walk (rand,acc)) end
                  else if Term.is_abs tm then
                    List.foldr walk acc (collection_abstraction_children dialect tm)
                  else acc)
          in List.foldr walk [] roots end
        else terms
      end)

  fun close_query_collection roots inventory operations collect =
    case List.foldl (fn (term,acc) => collect term acc) [] roots of
      [] => ([],[])
    | seeds => SmtLib_CollectionMarkers.close_indexed
        operations collection_symbol (Susp.force inventory) seeds

  fun query_bag_closure dialect scoped roots inventory closure_inventory =
    let val operations = bag_marker_operations dialect
      (bag_literal_results false scoped inventory)
    in close_query_collection roots closure_inventory operations
         (collect_bag_markers operations) end

  fun query_bag_terms dialect scoped (assumptions, conclusion) =
    let
      val roots = conclusion :: assumptions
      val inventory = Susp.delay (fn () => query_subterms roots)
      val closure = collection_closure_inventory dialect roots inventory
      val (terms, _) = query_bag_closure dialect scoped roots inventory closure
    in HOLset.addList (Term.empty_tmset, terms) end

  fun query_collection_closure dialect scoped roots inventory =
    let
      val closure_inventory =
        collection_closure_inventory dialect roots inventory
      val set_ops = set_marker_operations dialect
    in
      (close_query_collection roots closure_inventory set_ops
         (collect_native_set_terms set_ops),
       query_bag_closure dialect scoped roots inventory closure_inventory)
    end

  (* The parser represents String [seq.nth] with an explicit negative-index
     branch, since its out-of-range value is unspecified.  Recover the
     original surface operation before re-emission: translating the ARB
     branch separately loses sharing between repeated accesses. *)
  fun dest_string_nth_shape tm =
    let
      val (negative, _, in_range) = boolSyntax.dest_cond tm
      val (nth, index_num) = Term.dest_comb in_range
      val (head, string) = Term.dest_comb nth
      val index = intSyntax.dest_Num index_num
      val _ =
        if same_const head z3_seq_nth_i_tm andalso
           Term.aconv negative
             (intSyntax.mk_less (index, intSyntax.zero_tm)) then ()
        else raise ERR "dest_string_nth_shape"
          "not a String seq.nth"
    in
      (string, index)
    end

  fun dest_seq_extract_shape_with equal tm =
    let
      val (invalid, empty, body) = boolSyntax.dest_cond tm
      val (count, drop) = listSyntax.dest_take body
      val (start, sequence) = listSyntax.dest_drop drop
      val index = intSyntax.dest_Num start
      val size = intSyntax.dest_Num count
      val expected_invalid = boolSyntax.list_mk_disj [
        intSyntax.mk_less (index, intSyntax.zero_tm),
        intSyntax.mk_leq (size, intSyntax.zero_tm),
        numSyntax.mk_leq (listSyntax.mk_length sequence, start)]
      val _ =
        if listSyntax.is_nil empty andalso
           Type.compare (listSyntax.dest_nil empty,
             sequence_element_type sequence) = EQUAL andalso
           equal invalid expected_invalid then ()
        else raise ERR "dest_seq_extract_shape"
          "not a sequence extract"
    in
      (sequence, index, size)
    end

  fun dest_seq_at_shape_with equal tm =
    let
      val (invalid, empty, body) = boolSyntax.dest_cond tm
      val (element, body_empty) = listSyntax.dest_cons body
      val (index_num, sequence) = listSyntax.dest_el element
      val index = intSyntax.dest_Num index_num
      val expected_invalid = boolSyntax.mk_disj
        (intSyntax.mk_less (index, intSyntax.zero_tm),
         numSyntax.mk_leq (listSyntax.mk_length sequence, index_num))
      val _ =
        if listSyntax.is_nil empty andalso listSyntax.is_nil body_empty andalso
           Type.compare (listSyntax.dest_nil empty,
             sequence_element_type sequence) = EQUAL andalso
           equal invalid expected_invalid then ()
        else raise ERR "dest_seq_at_shape" "not a sequence at"
    in
      (sequence, index)
    end

  val dest_seq_extract_shape = dest_seq_extract_shape_with Term.aconv
  val dest_seq_at_shape = dest_seq_at_shape_with Term.aconv

  fun native_sequence_symbol tm rator rands =
    !(current_native_sequence_emission ()) andalso
    (if same_const rator smt_seq_nth_tm then
       native_sequence_signature true (Term.type_of rator)
     else
       let
       (* a string may be an element of a sequence, but it is none *)
       val string_elements = List.exists (fn part =>
         Type.compare (Term.type_of part,
           listSyntax.mk_list_type stringSyntax.string_ty) = EQUAL)
         (tm :: rands)
     in
       List.all (fn part =>
         let val ty = Term.type_of part in
           not (listSyntax.is_list_type ty) orelse
           is_native_sequence_type ty orelse
           string_elements andalso
             Type.compare (ty, stringSyntax.string_ty) = EQUAL
         end) (tm :: rands)
     end) andalso
    (listSyntax.is_nil tm orelse
    ((same_const rator intSyntax.int_injection orelse
      same_const rator int_of_num_tm) andalso
     (case rands of
        [arg] =>
          (case boolSyntax.strip_comb arg of
             (head, [seq]) => same_const head seq_length_tm andalso
               is_native_sequence_type (Term.type_of seq)
           | _ => false)
      | _ => false)) orelse
    Portable.can dest_string_nth_shape tm orelse
    Portable.can dest_seq_extract_shape tm orelse
    Portable.can dest_seq_at_shape tm orelse
    List.exists (same_const rator) native_sequence_heads)

  fun native_set_symbol rator rands =
    same_const rator pred_setSyntax.in_tm orelse
    is_native_set_head rator orelse
    ((same_const rator intSyntax.int_injection orelse
      same_const rator int_of_num_tm) andalso
     (case rands of [arg] => pred_setSyntax.is_card arg | _ => false))

  fun native_bag_count_application rator rands =
    case rands of
      [left, right, element] =>
        if same_const rator bagSyntax.BAG_INSERT_tm orelse
           same_const rator bagSyntax.BAG_UNION_tm orelse
           same_const rator bagSyntax.BAG_DIFF_tm orelse
           same_const rator bag_merge_tm orelse
           same_const rator bag_inter_tm then
          SOME (Term.list_mk_comb (rator, [left, right]), element)
        else NONE
    | [element] =>
        if same_const rator bagSyntax.EMPTY_BAG_tm then
          SOME (rator, element)
        else NONE
    | _ => NONE

  fun native_bag_symbol rator rands =
    ((case rands of
        [_, _] => same_const rator bag_in_tm orelse
                  same_const rator bagSyntax.BAG_INSERT_tm orelse
                  same_const rator bagSyntax.BAG_UNION_tm orelse
                  same_const rator bagSyntax.BAG_DIFF_tm orelse
                  same_const rator bag_merge_tm orelse
                  same_const rator bag_inter_tm orelse
                  same_const rator bagSyntax.SUB_BAG_tm
      | [arg] =>
          (same_const rator bagSyntax.BAG_CARD_tm andalso
           not (is_marked_raw_number (Term.mk_comb (rator, arg))))
      | [] => same_const rator bagSyntax.EMPTY_BAG_tm
      | _ => false) orelse
     ((same_const rator intSyntax.int_injection orelse
       same_const rator int_of_num_tm) andalso
      (case rands of
         [arg] =>
           bagSyntax.is_card arg orelse
           let val (head, args) = boolSyntax.strip_comb arg
           in Option.isSome (native_bag_count_application head args) end
       | _ => false)))

  datatype native_candidate =
      NativeSequence of Term.term * Term.term list
    | NativeSet of Term.term * Term.term list
    | NativeBag of Term.term * Term.term list
    | NativeBuiltin of Term.term * Term.term list
    | NativeEquality of Term.term * Term.term list
    | NativeBagCount of Term.term * Term.term

  fun ordinary_candidate tm head args fallback =
    if native_sequence_symbol tm head args then NativeSequence (head, args)
    else if native_set_symbol head args then NativeSet (head, args)
    else if native_bag_symbol head args then NativeBag (head, args)
    else if fallback () then NativeBuiltin (head, args)
    else raise ERR "translate_term" "not first-order"

  fun whole_candidate base_type tm =
    if base_type then ordinary_candidate tm tm [] (fn () => true)
    else raise ERR "translate_term" "not first-order"

  fun application_candidate regime base_type tm head args =
    case native_bag_count_application head args of
      SOME operands => NativeBagCount operands
    | NONE =>
        if same_const head boolSyntax.equality then NativeEquality (head, args)
        else ordinary_candidate tm head args (fn () =>
          case regime of FirstOrder => base_type
          | HigherOrder _ => Term.is_const head andalso
              List.length args = declared_const_arity head)

  (* String operators that Z3 does not have: they stay uninterpreted in its
     queries. *)
  val cvc5_string_operators = List.map smtstring_const
    ["smtstr_to_lower", "smtstr_to_upper", "smtstr_indexof_re"]

  fun guard_builtin current head =
    if same_const head intSyntax.Num_tm andalso is_marked_raw_number current
    then
      raise ERR "builtin_symbol"
        "Num retains its opaque result sort"
    else if !(current_set_backend ()) = Z3Set andalso
            List.exists (same_const head) cvc5_string_operators
    then
      raise ERR "builtin_symbol" "Z3 has no such string operator"
    else ()

  fun equality_operands head arguments =
    if same_const head boolSyntax.equality then
      case arguments of [left,right] =>
        if Type.compare (Term.type_of left,reglan_ty) = EQUAL then
          raise ERR "builtin_equality"
            ("HOL equality on smtstring$reglan is intensional; " ^
             "SMT-LIB RegLan equality is language equivalence")
        else (left,right)
      | _ => raise ERR "builtin_equality" "wrong equality arity"
    else raise ERR "builtin_equality" "not equality"

  fun constant_name tm =
    let val {Thy, Name, ...} = Term.dest_thy_const tm in (Thy, Name) end

  val direct_list_heads =
    ["APPEND", "LENGTH", "CONS", "NIL", "REVERSE", "isPREFIX",
     "LUPDATE", "MAP", "FOLDL"]
  val totalized_list_heads = ["TAKE", "DROP", "EL"]
  val rich_list_heads = ["IS_SUBLIST", "IS_SUFFIX"]
  val holsmt_heads =
    ["smt_seq_nth", "smt_seq_extract", "smt_seq_at", "smt_seq_indexof",
     "smt_seq_replace", "smt_seq_replace_all", "smt_seq_update"] @
    z3_sequence_names

  (* This decision depends on presence, so repeated occurrences across
     assumptions and the conclusion need only one visit. *)
  fun sequence_subterms roots =
    let
      val seen = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 1,
         plateau = Array.maxLen}
      fun collect [] acc = List.rev acc
        | collect (tm :: rest) acc =
            if not (SmtPointerTable.mark seen tm) then collect rest acc
            else if Term.is_comb tm then
              let val (operator, argument) = Term.dest_comb tm in
                collect (operator :: argument :: rest) (tm :: acc)
              end
            else if Term.is_abs tm then
              collect (Term.body tm :: rest) (tm :: acc)
            else collect rest (tm :: acc)
    in collect roots [] end

  (* List types alone remain ordinary HOL datatypes: only a supported stock
     list operation or an exact totalized access selects the Seq model. *)
  fun native_sequence_query roots =
    let
      val subterms = sequence_subterms roots
      val order = Susp.delay
        (SmtReplayTermBridge.new_term_order_with_binder_order Term.compare)
      fun equal left right = Portable.pointer_eq (left, right) orelse
        Susp.force order (left, right) = EQUAL
      (* Both totalized shapes begin with a fully applied COND. *)
      fun conditional 0 tm = Term.same_const boolSyntax.conditional tm
        | conditional remaining tm = Term.is_comb tm andalso
            conditional (remaining - 1) (Term.rator tm)
      val totalized =
        List.filter (fn tm => conditional 3 tm andalso
          (Lib.can (dest_seq_extract_shape_with equal) tm orelse
           Lib.can (dest_seq_at_shape_with equal) tm)) subterms
      (* Only typed access constants are queried. Share the inventory across
         all totalized expressions and compare constants structurally. *)
      val totalized_constants = Susp.delay (fn () =>
        List.foldl (fn (tm, constants) =>
          if Term.is_const tm then HOLset.add (constants, tm) else constants)
          Term.empty_tmset (sequence_subterms totalized))
      fun is_totalized_part tm =
        HOLset.member (Susp.force totalized_constants, tm)
      fun name tm =
        if Term.is_const tm then Lib.total constant_name tm else NONE
      fun supported tm =
        case name tm of
          SOME ("list", n) => Lib.mem n direct_list_heads orelse
            (Lib.mem n totalized_list_heads andalso is_totalized_part tm)
        | SOME ("rich_list", n) => Lib.mem n rich_list_heads
        | _ => true
      fun selects_seq tm =
        let
          val head = name tm
          val known = case head of
              SOME ("list", n) => Lib.mem n direct_list_heads
            | SOME ("rich_list", n) => Lib.mem n rich_list_heads
            | SOME ("HolSmt", n) => Lib.mem n holsmt_heads
            | _ => false
        in
          (known andalso
           (not (listSyntax.is_list_type (Term.type_of tm)) orelse
            is_native_sequence_type (Term.type_of tm)) andalso
           native_sequence_signature
             (head = SOME ("HolSmt", "smt_seq_nth")) (Term.type_of tm))
        end
      fun has_unconverted_word_num tm = Term.is_comb tm andalso
        Term.same_const wordsSyntax.w2n_tm (Term.rator tm)
    in
      List.all supported subterms andalso
      not (List.exists has_unconverted_word_num subterms) andalso
      (not (null totalized) orelse List.exists selects_seq subterms)
    end

  val smt_rdiv_tm = Term.prim_mk_const {Thy="HolSmt", Name="smt_rdiv"}

  fun raw_num_terms is_bag =
    SmtLib_RawNumAnalysis.collect_terms
      {is_bag=is_bag,
       is_integer_coercion=fn head =>
         same_const head intSyntax.int_injection orelse
         same_const head int_of_num_tm,
       is_num_head=fn head => same_const head intSyntax.Num_tm,
       is_bag_card_head=fn head => same_const head bagSyntax.BAG_CARD_tm}

  val int_ediv_tm = Term.prim_mk_const {Thy="integer", Name="ediv"}
  val int_emod_tm = Term.prim_mk_const {Thy="integer", Name="emod"}

  fun is_int_arith_const tm =
    List.exists (fn c => same_const c tm) [
      intSyntax.negate_tm, intSyntax.minus_tm, intSyntax.plus_tm,
      intSyntax.mult_tm, int_ediv_tm, int_emod_tm, intSyntax.absval_tm,
      intSyntax.leq_tm, intSyntax.less_tm, intSyntax.geq_tm,
      intSyntax.greater_tm
    ]

  fun is_real_arith_const tm =
    List.exists (fn c => same_const c tm) [
      realSyntax.negate_tm, realSyntax.minus_tm, realSyntax.plus_tm,
      realSyntax.mult_tm, smt_rdiv_tm, realSyntax.leq_tm,
      realSyntax.less_tm, realSyntax.geq_tm, realSyntax.greater_tm,
      intrealSyntax.real_of_int_tm, intrealSyntax.INT_FLOOR_tm,
      intrealSyntax.is_int_tm
    ]

  fun is_bv_const tm =
    List.exists (fn c => same_const c tm) [
      wordsSyntax.word_concat_tm, wordsSyntax.word_extract_tm,
      wordsSyntax.word_1comp_tm, wordsSyntax.word_and_tm,
      wordsSyntax.word_or_tm, wordsSyntax.word_nand_tm,
      wordsSyntax.word_nor_tm, wordsSyntax.word_xor_tm,
      wordsSyntax.word_xnor_tm, wordsSyntax.word_2comp_tm,
      wordsSyntax.word_compare_tm, wordsSyntax.word_add_tm,
      wordsSyntax.word_sub_tm, wordsSyntax.word_mul_tm,
      Term.prim_mk_const {Thy="HolSmt", Name="smt_bvsdiv"},
      wordsSyntax.word_rem_tm,
      Term.prim_mk_const {Thy="HolSmt", Name="smt_bvsmod"},
      Term.prim_mk_const {Thy="HolSmt", Name="smt_bvudiv"},
      wordsSyntax.word_mod_tm, wordsSyntax.word_lsl_bv_tm,
      wordsSyntax.word_lsr_bv_tm, wordsSyntax.word_asr_bv_tm,
      wordsSyntax.word_replicate_tm, wordsSyntax.w2w_tm,
      wordsSyntax.sw2sw_tm, wordsSyntax.word_rol_tm,
      wordsSyntax.word_ror_tm, wordsSyntax.word_lo_tm,
      wordsSyntax.word_ls_tm, wordsSyntax.word_hi_tm,
      wordsSyntax.word_hs_tm, wordsSyntax.word_lt_tm,
      wordsSyntax.word_le_tm, wordsSyntax.word_gt_tm,
      wordsSyntax.word_ge_tm
    ]

  fun is_nonlinear_arith_const tm =
    same_const intSyntax.mult_tm tm orelse
    same_const realSyntax.mult_tm tm orelse
    same_const int_ediv_tm tm orelse
    same_const int_emod_tm tm

  fun is_string_const tm =
    same_const str_inj_tm tm orelse is_native_string_const tm

  fun is_fp_const tm =
    if Term.is_const tm then
      let val {Thy, Name, ...} = Term.dest_thy_const tm in
        Thy = "smtfloat" andalso
        List.exists (fn name => name = Name) native_fp_names
      end
    else
      false


  fun builtin_encoding_at tm (rator, rands) =
    let
      fun try_whole () =
        if not (Lib.can Type.dom_rng (Term.type_of tm)) then
          (case first_success (fn parsefn => parsefn (tm, []))
              (Net.match tm builtin_symbols) of
             SOME (symbol, _) => SOME (symbol, 0)
           | NONE => NONE)
        else
          NONE
        handle _ => NONE
    in
      case first_success (fn parsefn => parsefn (rator, rands))
          (Net.match rator builtin_symbols) of
        SOME (symbol, _) => SOME (symbol, List.length rands)
      | NONE => if List.null rands then NONE else try_whole ()
    end

  fun builtin_encoding tm = builtin_encoding_at tm (boolSyntax.strip_comb tm)

  fun features_to_string (LogicFeatures {
      quantifiers, uninterpreted, arrays, bitvectors, integers, reals,
      floating_point, strings, sequences, sets, bags, datatypes, nonlinear,
      higher_order}) =
    String.concatWith "," (List.map Lib.fst (List.filter Lib.snd [
      ("quantifiers", quantifiers),
      ("uninterpreted", uninterpreted),
      ("arrays", arrays),
      ("bitvectors", bitvectors),
      ("integers", integers),
      ("reals", reals),
      ("floating-point", floating_point),
      ("strings", strings),
      ("sequences", sequences),
      ("sets", sets),
      ("bags", bags),
      ("datatypes", datatypes),
      ("nonlinear", nonlinear),
      ("higher-order", higher_order)
    ]))

  fun infer_logic_from_features_for_regime regime has_nonnullary_uf
      (features as LogicFeatures {
      quantifiers, uninterpreted, arrays, bitvectors, integers, reals,
      floating_point, strings, sequences, sets, bags, datatypes, nonlinear,
      higher_order}) =
    let
      val qf = if quantifiers then "" else "QF_"
      fun datatype_arith_logic () =
        if arrays then
          if integers andalso reals then
            "AUFDT" ^ (if nonlinear then "NIRA" else "LIRA")
          else if integers then
            if nonlinear then "AUFDTNIRA" else "AUFDTLIA"
          else if reals then
            "AUFDT" ^ (if nonlinear then "NIRA" else "LIRA")
          else
            "AUFDTLIA"
        else if integers andalso reals then
          if nonlinear then "UFDTNIRA"
          else qf ^ "UFDTLIRA"
        else if integers then
          if nonlinear then qf ^ "UFDTNIA"
          else qf ^ "UFDTLIA"
        else if reals then
          if nonlinear then "UFDTNIRA"
          else qf ^ "UFDTLIRA"
        else if quantifiers orelse uninterpreted then
          qf ^ "UFDT"
        else
          "QF_DT"
      fun quantified_array_arith_logic () =
        (* Non-QF AUFNIA/AUFNRA are not in the supported logic table here;
           use the recognized A*NIRA/A*LIRA supersets when needed. *)
        if integers andalso reals then
          if uninterpreted then
            "AUF" ^ (if nonlinear then "NIRA" else "LIRA")
          else
            "A" ^ (if nonlinear then "NIRA" else "LIRA")
        else if integers then
          if uninterpreted then
            if nonlinear then "AUFNIRA" else "AUFLIA"
          else
            "A" ^ (if nonlinear then "NIA" else "LIA")
        else if reals then
          if uninterpreted then
            "AUF" ^ (if nonlinear then "NIRA" else "LIRA")
          else
            "A" ^ (if nonlinear then "NIRA" else "LIRA")
        else if uninterpreted then
          "AUFLIA"
        else
          "ALIA"
      fun arith_logic () =
        if integers andalso reals then
          if quantifiers andalso arrays then
            quantified_array_arith_logic ()
          else if quantifiers orelse arrays orelse uninterpreted then
            "AUFNIRA"
          else if nonlinear then qf ^ "NIRA" else qf ^ "LIRA"
        else if integers then
          if arrays then
            if quantifiers then
              quantified_array_arith_logic ()
            else
              qf ^ "AUF" ^ (if nonlinear then "NIA" else "LIA")
          else if uninterpreted then
            (* QF_UFNIA is not an official SMT-LIB logic; widen the
               quantifier-free nonlinear case to the recognized QF_UFNIRA
               superset (the quantified UFNIA case is already official). *)
            if nonlinear andalso not quantifiers then "QF_UFNIRA"
            else qf ^ "UF" ^ (if nonlinear then "NIA" else "LIA")
          else
            qf ^ (if nonlinear then "NIA" else "LIA")
        else if reals then
          if arrays then
            if quantifiers then
              quantified_array_arith_logic ()
            else
              (* QF_AUFNRA / QF_AUFLRA are not official SMT-LIB logics;
                 widen to the recognized QF_AUFNIRA / QF_AUFLIRA supersets. *)
              qf ^ "AUF" ^ (if nonlinear then "NIRA" else "LIRA")
          else if uninterpreted then
            qf ^ "UF" ^ (if nonlinear then "NRA" else "LRA")
          else
            qf ^ (if nonlinear then "NRA" else "LRA")
        else if arrays then
          if quantifiers then quantified_array_arith_logic ()
          else if has_nonnullary_uf then "QF_AUFLIA"
          else "QF_AX"
        else
          qf ^ "UF"
      fun bitvector_datatype_logic () =
        if integers orelse reals then
          "ALL"
        else if arrays then
          "AUFBVDT"
        else
          "UFBVDT"
      fun floating_point_logic () =
        if strings orelse datatypes orelse integers orelse nonlinear then
          "ALL"
        else if reals andalso uninterpreted then
          (* SMT-LIB has no UFFPLRA or AUFBVFPLRA packet. *)
          "ALL"
        else if arrays then
          if reals then qf ^ "ABVFPLRA"
          else if uninterpreted then qf ^ "AUFBVFP"
          else qf ^ "ABVFP"
        else if reals then
          qf ^ (if bitvectors then "BVFPLRA" else "FPLRA")
        else if uninterpreted then
          qf ^ (if bitvectors then "UFBVFP" else "UFFP")
        else
          qf ^ (if bitvectors then "BVFP" else "FP")
      val logic =
        if sequences orelse sets orelse bags then
          "ALL"
        else if floating_point then
          floating_point_logic ()
        else if strings then
          (* RegLan and dedicated smtstring symbols are classified as the
             UnicodeStrings feature, not as HOL datatypes or UFs.  Only
             genuinely orthogonal theories force the conservative fallback. *)
          if bitvectors orelse reals orelse quantifiers orelse arrays orelse
             uninterpreted orelse datatypes then
            "ALL"
          else if integers then
            if nonlinear then "QF_SNIA" else "QF_SLIA"
          else
            "QF_S"
        else if bitvectors then
          if datatypes then
            bitvector_datatype_logic ()
          else if integers orelse reals orelse quantifiers then
            "ALL"
          else if arrays then
            if uninterpreted then qf ^ "AUFBV" else qf ^ "ABV"
          else if uninterpreted then
            qf ^ "UFBV"
          else
            qf ^ "BV"
        else if datatypes then
          datatype_arith_logic ()
        else
          arith_logic ()
      val curated_ho_stems = [
        "ALL", "UF", "QF_UF", "UFLIA", "QF_UFLIA",
        "UFLRA", "QF_UFLRA", "AUFLIA", "AUFLIRA", "QF_AUFLIA"
      ]
      val logic =
        case regime of
          HigherOrder Standard27 =>
            if higher_order then
              if List.exists (fn stem => stem = logic) curated_ho_stems then
                "HO_" ^ logic
              else
                "HO_ALL"
            else
              logic
        | _ => logic
      val reason =
        "deterministic feature scan: " ^
        (case features_to_string features of "" => "core" | s => s)
    in
      (logic, reason)
    end

  fun term_declaration_text regime name domain_sorts range_sort =
    case (regime, domain_sorts) of
      (HigherOrder Standard27, []) =>
        "(declare-const " ^ name ^ " " ^ range_sort ^ ")\n"
    | _ =>
        "(declare-fun " ^ name ^ " (" ^
        String.concatWith " " domain_sorts ^ ") " ^ range_sort ^ ")\n"

  val emitted_term_sorts =
    ThreadCell.new (fn () =>
      ([] : ((Term.term * int) * (string list * string)) list))

  val generated_array_definitions =
    ThreadCell.new (fn () => ([] : generated_array_definition list))

  val emitted_datatypes =
    ThreadCell.new (fn () => ([] : translation_record list))

  fun record_emitted_term_sorts key sorts =
    emitted_term_sorts () := (key, sorts) :: !(emitted_term_sorts ())

  fun emitted_sort_lookup entries =
    let
      fun add ((key, sorts), index) = Redblackmap.insert (index, key, sorts)
      val index = Susp.delay (fn () =>
        let
          val empty = Redblackmap.mkDict
            (Lib.pair_compare (Term.compare, Int.compare))
        in
          (* Apply older entries first so the newest value wins. *)
          List.foldl add empty (List.rev entries)
        end)
    in
      fn key => Redblackmap.peek (Susp.force index, key)
    end

  fun term_decl_for_tmdict recorded_sorts regime tydict ((tm, arity), name) =
    let
      val sort_of_type = smt_sort_of_type regime tydict
      fun doms_rng acc 0 ty = (List.rev acc, ty)
        | doms_rng acc n ty =
          let val (dom, rng) = Type.dom_rng ty
          in doms_rng (dom :: acc) (n - 1) rng end
      val injected_string =
        arity = 0 andalso is_injected_string tm
      val injected_float =
        arity = 0 andalso is_injected_float tm
      val (domtys, rngty) = doms_rng [] arity (Term.type_of tm)
      val (domain_sorts, range_sort) =
        case recorded_sorts (tm, arity) of
          SOME sorts => sorts
        | NONE =>
            (List.map sort_of_type domtys,
             if injected_string then "String"
             else if injected_float then smtfp_sort rngty
             else sort_of_type rngty)
      val declaration =
        term_declaration_text regime name domain_sorts range_sort
    in
      TermDeclaration {hol_term = tm, arity = arity, smt_name = name,
        domain_sorts = domain_sorts, range_sort = range_sort,
        declaration = declaration}
    end

  val smt_reserved_type_names = [
    "Bool", "Int", "Real", "String", "RoundingMode", "FloatingPoint",
    "Float16", "Float32", "Float64", "Float128", "Array", "BitVec",
    "Seq", "Set", "Bag", "RegLan"
  ]

  val smt_reserved_term_names = [
    "true", "false", "not", "and", "or", "xor", "=>", "=", "distinct",
    "ite", "select", "store", "div", "mod", "abs", "to_real", "to_int",
    "is_int"
  ]

  fun is_smt_reserved names name = List.exists (fn s => s = name) names

  fun starts_with_alpha s =
    String.size s > 0 andalso Char.isAlpha (String.sub (s, 0))

  fun smt_simple_symbol prefix raw =
    let
      val sanitized = SmtLib_Theories.sanitize_name raw
      val base =
        if starts_with_alpha sanitized then sanitized else prefix ^ sanitized
    in
      if base = prefix then prefix ^ "x" else base
    end

  fun capitalize s =
    if s = "" then "T"
    else
      String.str (Char.toUpper (String.sub (s, 0))) ^
      String.extract (s, 1, NONE)

  fun type_name_stem ty =
    case first_success (fn (_, f) => f ty)
        (TypeNet.match (builtin_types, ty)) of
      SOME name => smt_simple_symbol "T_" name
    | NONE =>
      if Type.is_vartype ty then
        smt_simple_symbol "T_" (Type.dest_vartype ty)
      else if is_function_type ty then
        let
          val (dom, rng) = Type.dom_rng ty
        in
          "Fun_" ^ type_name_stem dom ^ "_" ^ type_name_stem rng
        end
      else
        let
          val {Tyop, Args, ...} = Type.dest_thy_type ty
          val base = smt_simple_symbol "T_" (capitalize Tyop)
        in
          case Args of
            [] => base
          | _ => base ^ "_" ^ String.concatWith "_"
              (List.map type_name_stem Args)
        end

  fun fresh_smt_name_avoiding unavailable stem =
    let
      val stem = smt_simple_symbol "S_" stem
      fun loop n =
        let
          val candidate =
            if n = 0 then stem else stem ^ "_" ^ Int.toString n
        in
          if unavailable (n, candidate) then loop (n + 1) else candidate
        end
    in
      loop 0
    end

  fun fresh_smt_name used =
    fresh_smt_name_avoiding (fn (_, name) =>
      Redblackset.member (used, name))

  fun same_type (ty1, ty2) = Type.compare (ty1, ty2) = EQUAL

  fun free_datatype_tyinfo tyinfo =
    not (List.null (TypeBasePure.constructors_of tyinfo)) andalso
    Lib.can TypeBasePure.nchotomy_of tyinfo andalso
    Lib.can TypeBasePure.case_def_of tyinfo andalso
    Lib.can TypeBasePure.induction_of tyinfo

  (* 'num' is transferred to SMT Int by preprocessing.  A residual HOL :string
     is a char list, but its content reaches SMT only through str_inj, so
     enumerating its list structure would burden the solver with a datatype no
     emitted symbol ever inspects; it stays an opaque sort instead. *)
  fun datatype_translation_excluded ty =
    same_type (ty, numSyntax.num) orelse
    same_type (ty, stringSyntax.string_ty) orelse
    type_is_binary_ieee_float ty orelse
    Option.isSome (seq_reglan_element ty)

  fun predicate_domain_type pred =
    let
      val (dom, rng) = Type.dom_rng (Term.type_of pred)
    in
      if same_type (rng, Type.bool) then SOME dom else NONE
    end
    handle Feedback.HOL_ERR _ => NONE

  fun datatype_family_types tyinfo ty =
    let
      val (preds, _) =
        boolSyntax.strip_forall (Thm.concl (TypeBasePure.induction_of tyinfo))
      val patterns = List.mapPartial predicate_domain_type preds
      fun instantiate pattern =
        let val theta = Type.match_type pattern ty
        in List.map (Type.type_subst theta) patterns end
    in
      case Lib.get_first (Lib.total instantiate) patterns of
        SOME family =>
          let
            fun add (ty, (seen, types)) =
              if Redblackset.member (seen, ty) then (seen, types)
              else (Redblackset.add (seen, ty), ty :: types)
          in
            List.rev (#2 (List.foldl add
              (Redblackset.empty Type.compare, []) family))
          end
      | NONE => raise ERR "datatype_family_types" "no matching family member"
    end

  fun datatype_family ty =
    if datatype_translation_excluded ty then
      NONE
    else case TypeBase.fetch ty of
      NONE => NONE
    | SOME tyinfo =>
      if free_datatype_tyinfo tyinfo then
        let
          val family = datatype_family_types tyinfo ty
          val tyinfos = List.map TypeBase.fetch family
        in
          if List.all Option.isSome tyinfos andalso
             List.all (free_datatype_tyinfo o valOf) tyinfos then
            SOME family
          else
            NONE
        end
        handle Feedback.HOL_ERR _ => NONE
      else
        NONE

  fun constructor_field_types ty =
    case TypeBase.fetch ty of
      SOME tyinfo =>
        List.concat (List.map (fn constructor =>
          Lib.fst (boolSyntax.strip_fun
            (Term.type_of (TypeBasePure.cinst ty constructor))))
          (TypeBasePure.constructors_of tyinfo))
    | NONE => []

  val unsupported_smtfloat_constant_diagnostic =
    "HOLSMT_TRANSLATION_UNSUPPORTED_SMTFLOAT_CONSTANT"

  (* The generic symbol emitter is deliberately closed over the smtfloat
     theory.  These constants are representation or replay scaffolding, not
     additional SMT FloatingPoint operations: replay may keep them opaque
     while proving the surrounding formula.  Every name is explicit so a new
     smtfloat definition cannot silently acquire invented-UF semantics. *)
  val smtfloat_opaque_replay_constants =
    Redblackset.addList
      (Redblackset.empty String.compare,
       ["SmtFp", "smtfp_rep", "canon",
        "smtfp_circuit_sig", "smtfp_circuit_exp",
        "smtfp_circuit_round_up", "smtfp_circuit_round",
        "smtfp_circuit_infinity", "smtfp_circuit_top",
        "smtfp_circuit_overflow", "smtfp_circuit_wanted_exponent",
        "smtfp_circuit_encoded_exponent",
        "smtfp_circuit_effective_exponent", "smtfp_circuit_shift",
        "smtfp_circuit_divisor", "smtfp_circuit_quotient",
        "smtfp_circuit_remainder", "smtfp_circuit_rounded",
        "smtfp_circuit_pack", "smtfp_circuit_encode",
        "smtfp_addsub_trace", "smtfp_addsub_zero_sign",
        "smtfp_addsub_circuit",
        "smtfp_mul_trace", "smtfp_mul_sign", "smtfp_mul_product",
        "smtfp_mul_exponent_sum", "smtfp_mul_wanted_exponent",
        "smtfp_mul_encoded_exponent", "smtfp_mul_shift_right",
        "smtfp_mul_divisor", "smtfp_mul_quotient",
        "smtfp_mul_remainder", "smtfp_mul_encode",
        "smtfp_mul_circuit", "smtfp_intro"])

  fun reject_unsupported_smtfloat_constant rator =
    if not (Term.is_const rator) then ()
    else
      case Lib.total Term.dest_thy_const rator of
        SOME {Thy = "smtfloat", Name, ...} =>
          if Redblackset.member (smtfloat_opaque_replay_constants, Name) then
            ()
          else
            raise ERR "translate_term"
              (unsupported_smtfloat_constant_diagnostic ^
               ": refusing to invent SMT semantics for smtfloat$" ^ Name ^
               "; constant=" ^ Hol_pp.term_to_string rator ^
               "; type=" ^ Hol_pp.type_to_string (Term.type_of rator))
      | _ => ()

  fun datatype_destructor_head theorem =
    let
      val (_, body) = boolSyntax.strip_forall (Thm.concl theorem)
      val clauses = boolSyntax.strip_conj body
      fun clause_head clause =
        let
          val (_, equation) = boolSyntax.strip_forall clause
          val (lhs, _) = boolSyntax.dest_eq equation
          val (head, arguments) = boolSyntax.strip_comb lhs
          val _ = if List.length arguments = 1 then () else
            raise ERR "datatype_destructor_head"
              "destructor equation is not unary"
        in
          head
        end
      val heads = List.map clause_head clauses
      val head = List.hd heads
      val _ = List.all (Term.same_const head) heads orelse
        raise ERR "datatype_destructor_head"
          "destructor theorem defines multiple constants"
    in
      head
    end

  (* Upstream list metadata does not register HD/TL.  Supply their proved
     laws only in our translation view; never update TypeBase, even
     temporarily.  Explicit caller registrations remain authoritative, as
     for every other datatype.  These laws guide checked case proofs, not
     semantic rewrites justified by metadata alone. *)
  val list_destructor_laws = [listTheory.HD, listTheory.TL_DEF]
  fun datatype_destructor_theorems tyinfo =
    let val registered = TypeBasePure.destructors_of tyinfo in
      if List.null registered andalso
         TypeBasePure.ty_name_of tyinfo = ("list", "list") then
        list_destructor_laws
      else registered
    end

  fun datatype_destructor_theorem tyinfo destructor =
    List.find (Term.same_const destructor o datatype_destructor_head)
      (datatype_destructor_theorems tyinfo)

  fun theorem_reduces_exact_application theorem tm =
    let
      val reduction = simpLib.SIMP_CONV pureSimps.pure_ss [theorem] tm
      val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl reduction)
      val _ = Term.aconv lhs tm orelse
        raise ERR "theorem_reduces_exact_application"
          "registered destructor proof has the wrong left-hand side"
    in
      not (Term.aconv lhs rhs)
    end
    handle Conv.UNCHANGED => false

  fun constructor_name type_name constructor used =
    let
      val raw = #Name (Term.dest_thy_const constructor)
        handle Feedback.HOL_ERR _ => Hol_pp.term_to_string constructor
    in
      fresh_smt_name used ("ctor_" ^ type_name ^ "_" ^ raw)
    end

  fun record_selector_names constructor_name fields used =
    let
      fun field_name (_, {accessor, ...} : TypeBasePure.rcd_fieldinfo) =
        #Name (Term.dest_thy_const accessor)
        handle Feedback.HOL_ERR _ => Hol_pp.term_to_string accessor
      fun one ((field, info), (used, acc)) =
        let
          val raw =
            case field_name (field, info) of "" => field | name => name
          val name = fresh_smt_name used
            ("sel_" ^ constructor_name ^ "_" ^ raw)
        in
          (Redblackset.add (used, name), name :: acc)
        end
      val (used, names) = List.foldl one (used, []) fields
    in
      (used, List.rev names)
    end

  fun generated_selector_names type_name constructor_name arity used =
    let
      fun one (n, (used, acc)) =
        let
          val name = fresh_smt_name used
            ("sel_" ^ type_name ^ "_" ^ constructor_name ^ "_" ^
             Int.toString n)
        in
          (Redblackset.add (used, name), name :: acc)
        end
      val (used, names) =
        List.foldl one (used, []) (List.tabulate (arity, fn n => n))
    in
      (used, List.rev names)
    end

  fun datatype_constructor_infos_from ty type_name tyinfo =
    let
      val fields = TypeBasePure.fields_of tyinfo
      fun one (constructor, (used, acc)) =
        let
          val constructor = TypeBasePure.cinst ty constructor
          val cname = constructor_name type_name constructor used
          val (doms, _) = boolSyntax.strip_fun (Term.type_of constructor)
          val used = Redblackset.add (used, cname)
          val (used, selector_names) =
            if not (List.null fields) andalso List.length doms =
               List.length fields then
              record_selector_names cname fields used
            else
              generated_selector_names type_name cname (List.length doms)
                used
          val selectors = ListPair.zipEq (selector_names, doms)
        in
          (used, (constructor, cname, selectors) :: acc)
        end
      val (_, infos) =
        List.foldl one
          (Redblackset.addList (Redblackset.empty String.compare,
            smt_reserved_term_names), [])
          (TypeBasePure.constructors_of tyinfo)
    in
      List.rev infos
    end

  fun datatype_constructor_infos ty type_name =
    case TypeBase.fetch ty of
      SOME info => datatype_constructor_infos_from ty type_name info
    | NONE => raise ERR "datatype_constructor_infos" "missing TypeBase entry"

  fun type_decl_record (ty, name) =
    TypeDeclaration {hol_type = ty, smt_name = name,
      declaration = "(declare-sort " ^ name ^ " 0)\n"}

  fun datatype_declaration_text sort_of family names =
    let
      val named_family = ListPair.zipEq (family, names)
      fun constructor_decs (ty, type_name) =
        let
          val tyinfo =
            case TypeBase.fetch ty of
              SOME info => info
            | NONE => raise ERR "datatype_declaration_text"
                "missing TypeBase entry"
          val infos = datatype_constructor_infos_from ty type_name tyinfo
          fun one (_, cname, selectors) =
            let
              val selectors = List.map
                (fn (sel, dom) => "(" ^ sel ^ " " ^ sort_of dom ^ ")")
                selectors
            in
              "(" ^ cname ^
              (case selectors of
                [] => ""
              | _ => " " ^ String.concatWith " " selectors) ^ ")"
            end
          val cdecs = List.map one infos
        in
          "(" ^ String.concatWith " " cdecs ^ ")"
        end
      val sort_decls = List.map (fn name => "(" ^ name ^ " 0)") names
      val datatype_decls = List.map constructor_decs named_family
    in
      "(declare-datatypes (" ^ String.concatWith " " sort_decls ^ ") (" ^
      String.concatWith " " datatype_decls ^ "))\n"
    end

  (* Inventory passes visit the left spine consecutively. Reuse the head
     for the same term and the next operator without retaining every prefix. *)
  fun ordered_application_head () =
    let
      val recent = ref NONE
      fun walk tm = if Term.is_comb tm then walk (Term.rator tm) else tm
      fun next tm =
        if Term.is_comb tm then
          let
            val head = case !recent of
                SOME (current,operator,head) =>
                  if Portable.pointer_eq (tm,current) orelse
                     Portable.pointer_eq (tm,operator) then head
                  else walk tm
              | NONE => walk tm
            val _ = recent := SOME (tm,Term.rator tm,head)
          in head end
        else tm
    in next end

  (* Cache completed compound terms so a subsequent sibling can reuse them.
     The initial atom cannot match any compound caller. *)
  fun remember_recent_compounds default =
    let
      val recent = ref (boolSyntax.T,default)
      val previous = ref (!recent)
    in fn term => fn compute =>
      let val (first,first_result) = !recent
          val (second,second_result) = !previous
      in
        if Portable.pointer_eq (term,first) then first_result
        else if Portable.pointer_eq (term,second) then second_result
        else
          let val result = compute ()
          in previous := !recent; recent := (term,result); result end
      end
    end

  fun infer_features known_finite regime terms tydict tmdict =
    let
      (* Memoize only forks where both paths can have descendants. Keep
         recent completed siblings without hashing each ordinary node. *)
      val branches = application_fork Term.is_comb
      fun new_memo () =
        let val remember = remember_recent_compounds false in
          fn term => fn compute =>
            if known_finite term then false
            else if Term.is_comb term andalso branches (Term.dest_comb term)
            then remember term compute else compute ()
        end
      val head_of = ordered_application_head ()
      val memo_quantifier = new_memo ()
      val memo_bitvector = new_memo ()
      (* The elements of ALL_DISTINCT over a list literal, the SMT-LIB
         [distinct] encoding; NONE for every other term, including
         ALL_DISTINCT over a non-literal list, which is an ordinary
         application. *)
      fun distinct_literal_elements tm =
        if listSyntax.is_all_distinct tm then
          (SOME (#1 (listSyntax.dest_list (listSyntax.dest_all_distinct tm)))
           handle Feedback.HOL_ERR _ => NONE)
        else NONE
      fun encoding_children tm =
        case distinct_literal_elements tm of
          SOME elements => List.rev elements
        | NONE => let val (left,right) = Term.dest_comb tm in [left,right] end
      fun has_quantifier tm = memo_quantifier tm (fn () =>
        boolSyntax.is_forall tm orelse boolSyntax.is_exists tm orelse
        (if Term.is_comb tm then
           let val (rator, rand) = Term.dest_comb tm
           in has_quantifier rator orelse has_quantifier rand end
         else Term.is_abs tm andalso has_quantifier (#2 (Term.dest_abs tm))))
      fun is_smtfp_bits_application tm =
        (constant_name (head_of tm) = ("smtfloat", "smtfp_bits") andalso
         length (#2 (boolSyntax.strip_comb tm)) = 3)
        handle Feedback.HOL_ERR _ => false
      (* FP constructor literal fields do not independently require BV. *)
      fun has_nonconstructor_bitvector tm = memo_bitvector tm (fn () =>
        if is_smtfp_bits_application tm then
          let val (_,fields) = boolSyntax.strip_comb tm
          in not (List.all wordsSyntax.is_word_literal fields) end
        else if type_contains_word (Term.type_of tm) orelse
          is_bv_const (head_of tm) then true
        else if Term.is_comb tm then
          let val (rator,rand) = Term.dest_comb tm
          in has_nonconstructor_bitvector rator orelse
            has_nonconstructor_bitvector rand end
        else if Term.is_abs tm then
          has_nonconstructor_bitvector (#2 (Term.dest_abs tm))
        else false)
      fun type_exists predicate =
        Redblackmap.existsi (predicate o Lib.fst) tydict
      fun term_exists predicate =
        Redblackmap.existsi (predicate o Lib.fst) tmdict
      val remember = remember_recent_compounds ()
      val inventory = ref []
      (* Retain the first visit in encoding order. Distinct list literals
         still select the shared dispatcher's special children. *)
      fun visit term =
        if known_finite term then inventory := boolSyntax.T :: !inventory
        else if Term.is_comb term then
          let
            val (operator,operand) = Term.dest_comb term
            fun descend () =
              (inventory := term :: !inventory;
               if listSyntax.is_all_distinct term then
                 List.app visit (encoding_children term)
               else (visit operator; visit operand))
          in
            if branches (operator,operand) then remember term descend
            else descend ()
          end
        else
          (inventory := term :: !inventory;
           if Term.is_abs term then visit (#2 (Term.dest_abs term)) else ())
      val _ = List.app visit terms
      val all_subterms = List.rev (!inventory)
      fun subterm_types predicate =
        List.exists (fn tm => predicate (Term.type_of tm)) all_subterms
      (* A native datatype declaration gives the sort of every
         constructor field, so a theory sort can reach the query through
         a field alone.  Field datatypes are type dictionary entries
         themselves. *)
      fun field_types_have predicate =
        type_exists (fn ty =>
          case datatype_family ty of
            SOME family =>
              List.exists
                (List.exists predicate o constructor_field_types) family
          | NONE => false)
      fun emitted_types predicate =
        List.exists
          (fn tm => not (Term.is_comb tm) andalso predicate (Term.type_of tm))
          all_subterms orelse field_types_have predicate
      val quantifiers = !(current_generated_forall_emissions ()) > 0 orelse
        List.exists has_quantifier terms
      val bitvectors = List.exists has_nonconstructor_bitvector terms
        orelse field_types_have type_contains_word
      val integers =
        emitted_types type_contains_int orelse
        List.exists (fn tm => is_int_arith_const
          (head_of tm)) all_subterms
      val reals =
        emitted_types type_contains_real orelse
        List.exists (fn tm => is_real_arith_const
          (head_of tm)) all_subterms
      val floating_point =
        emitted_types type_contains_fp orelse
        List.exists (fn tm => is_fp_const
          (head_of tm)) all_subterms
      val strings =
        emitted_types type_contains_string orelse
        emitted_types
          (type_contains
            (fn ty => Type.compare (ty, reglan_ty) = EQUAL)) orelse
        List.exists (fn tm => is_string_const
          (head_of tm)) all_subterms
      fun thy_const_named theory names tm =
        case Portable.total constant_name tm of
          SOME (Thy, Name) =>
            Thy = theory andalso List.exists (fn name => name = Name) names
        | NONE => false
      val sequence_names = direct_list_heads @ totalized_list_heads
      val set_names =
        ["INSERT", "DELETE", "UNION", "INTER", "DIFF", "COMPL", "SUBSET",
         "EMPTY", "UNIV", "SING", "CARD"]
      val bag_names =
        ["BAG_IN", "BAG_INSERT", "BAG_UNION", "BAG_MERGE", "BAG_INTER",
         "BAG_DIFF", "BAG_CARD", "EMPTY_BAG", "SUB_BAG"]
      fun is_native_sequence_const tm =
        thy_const_named "list" sequence_names tm orelse
        thy_const_named "rich_list" rich_list_heads tm orelse
        thy_const_named "HolSmt" holsmt_heads tm
      fun is_native_set_const tm =
        thy_const_named "pred_set" set_names tm orelse
        thy_const_named "bool" ["IN"] tm
      fun is_native_bag_const tm = thy_const_named "bag" bag_names tm
      (* RegEx always emits a Seq sort, even when no list operation
         selects the native encoding for ordinary HOL lists. *)
      val sequences =
        (!(current_native_sequence_emission ()) andalso
         (subterm_types is_native_sequence_type orelse
          List.exists (fn tm =>
            let val head = head_of tm in
              is_native_sequence_const head andalso
              native_sequence_signature
                (thy_const_named "HolSmt" ["smt_seq_nth"] head)
                (Term.type_of head)
            end) all_subterms)) orelse
        emitted_types (type_contains (Option.isSome o seq_reglan_element))
      (* Finite-set hypotheses select cvc5's native Set sort and are
         removed before this scan. Backend selection is a Set feature. *)
      val sets = not (Redblackset.isEmpty (!(current_set_terms ()))) orelse
        !(current_set_backend ()) = CVC5NativeSet orelse
        List.exists (fn tm => is_native_set_const
          (head_of tm)) all_subterms
      (* Checked preprocessing can lower native bag operations to count
         applications.  The native cvc5 backend still emits Bag sorts. *)
      val bags = not (Redblackset.isEmpty (!(current_bag_terms ()))) orelse
        !(current_bag_backend ()) = CVC5NativeBag orelse
        List.exists (fn tm => is_native_bag_const
          (head_of tm)) all_subterms
      fun term_is_native_string_surface tm =
        let val rator = head_of tm
        in
          is_native_string_const rator orelse
          type_contains_string (Term.type_of tm) orelse
          type_contains
            (fn ty => Type.compare (ty, reglan_ty) = EQUAL)
            (Term.type_of tm)
        end
      fun type_is_datatype ty =
        not (has_type_builtin ty) andalso
        Option.isSome (datatype_family ty)
      fun type_contains_datatype ty =
        type_contains type_is_datatype ty
      val has_injected_strings =
        List.exists is_injected_string all_subterms
      fun term_contains_datatype tm =
        let
          val rator = head_of tm
        in
          not (term_is_native_string_surface tm) andalso
          not (strings andalso
            (same_const boolSyntax.equality) rator) andalso
          not (has_injected_strings andalso
            (is_string_const rator orelse
              (Lib.can injected_string_operator) rator))
          andalso
          type_contains_datatype (Term.type_of tm)
        end
      fun term_is_datatype_constructor tm =
        TypeBase.is_constructor tm
      fun term_is_datatype_record_selector tm =
        let
          val ty = Term.type_of tm
          val (dom, _) = Type.dom_rng ty
          val tyinfo =
            case TypeBase.fetch dom of
              SOME info => info
            | NONE => raise ERR "infer_features"
                "not a datatype selector"
          val fields = TypeBasePure.fields_of tyinfo
        in
          List.exists
            (fn (_, {accessor, ...} : TypeBasePure.rcd_fieldinfo) =>
               Term.same_const tm accessor)
            fields
        end
      fun term_is_datatype_native ((tm, arity), _) =
        (arity = 0 andalso
         type_contains_datatype (Term.type_of tm)) orelse
        term_is_datatype_constructor tm orelse
        (case Portable.total term_is_datatype_record_selector tm of
           SOME result => result
         | NONE => false)
      val datatypes =
        List.exists term_contains_datatype all_subterms orelse
        type_exists type_contains_datatype orelse
        term_exists (fn (tm, arity) =>
          not (is_injected_string tm) andalso
          not (is_injected_float tm) andalso
          type_contains_datatype (Term.type_of tm))
      fun real_numeral tm =
        case Portable.total realSyntax.dest_negated tm of
          SOME arg => real_numeral arg
        | NONE =>
            realSyntax.is_real_literal tm orelse
            (case Portable.total intrealSyntax.dest_real_of_int tm of
               SOME i => intSyntax.is_int_literal i
             | NONE => false)
      fun nonlinear_arithmetic tm =
        let val head = head_of tm in
          is_nonlinear_arith_const head orelse
          (same_const smt_rdiv_tm head andalso
           (case boolSyntax.strip_comb tm of
              (_, [_, divisor]) => not (real_numeral divisor)
            | _ => false))
        end
      val nonlinear = List.exists nonlinear_arithmetic all_subterms
      val has_uninterpreted_type =
        type_exists (fn ty => not (type_contains_datatype ty))
      fun range_after 0 ty = ty
        | range_after n ty =
            range_after (n - 1) (Lib.snd (Type.dom_rng ty))
      fun term_needs_uf ((tm, arity), _) =
        if term_is_datatype_native ((tm, arity), "") then
          false
        else if arity = 0 andalso
                (is_injected_string tm orelse is_injected_float tm) then
          false
        else
          arity > 0 orelse
          (arity = 0 andalso
           not (has_type_builtin (range_after arity (Term.type_of tm))) andalso
           not (is_function_type (range_after arity (Term.type_of tm))))
      val uninterpreted =
        has_uninterpreted_type orelse
        term_exists (fn key => term_needs_uf (key, ""))
      val higher_order =
        case regime of FirstOrder => false | HigherOrder _ => true
      fun declaration_has_function 0 ty = type_contains_function ty
        | declaration_has_function n ty =
            let val (dom, rng) = Type.dom_rng ty
            in type_contains_function dom orelse
               declaration_has_function (n - 1) rng end
      val function_arrays =
        case regime of
          FirstOrder =>
            List.exists (fn tm =>
              Term.is_var tm andalso
              type_contains_function (Term.type_of tm)) all_subterms orelse
            term_exists (fn (tm, arity) =>
              declaration_has_function arity (Term.type_of tm)) orelse
            field_types_have type_contains_function
        | HigherOrder _ => false
      val arrays =
        function_arrays orelse
        List.exists combinSyntax.is_update_comb all_subterms
    in
      LogicFeatures {quantifiers = quantifiers,
        uninterpreted = uninterpreted,
        arrays = arrays, bitvectors = bitvectors, integers = integers,
        reals = reals, floating_point = floating_point, strings = strings,
        sequences = sequences, sets = sets, bags = bags,
        datatypes = datatypes, nonlinear = nonlinear,
        higher_order = higher_order}
    end

  (* This presence flag retains the legacy string type/operator scan,
     including str_inj and native string operators. LogicFeatures.strings
     also includes RegLan alone, so cannot replace that observation. *)
  fun advanced_encoding_records_with_presence regime {has_hol_strings}
      (LogicFeatures {sequences, sets, bags, ...}) =
    let
      val string_record =
        HOLTheoryEncoding {
          feature =
            "HOL strings: str_inj images of STRCAT, STRLEN, isPREFIX, " ^
            "IS_SUFFIX, IS_SUBLIST, ordering and equality",
          smt_theory = "UnicodeStrings",
          mode = NativeSMTLIB,
          parse = true,
          typecheck = true,
          translate = true,
          notes =
            "HOL strings are rewritten through the proved str_inj transfer " ^
            "kit; literals retain their content and independent closed " ^
            "images may be generalized to SMT-LIB String.  Other images " ^
            "apply str_inj as an uninterpreted function into String.  " ^
            "The HOL :string type itself is not the SMT String sort: a " ^
            "residual occurrence is emitted as an uninterpreted sort.  " ^
            "Checked replay covers literals and selected symbolic goals.",
          proof_obligation =
            "Translation uses str_inj injectivity and operator-transfer " ^
            "theorems. Literal images are evaluated to SmtStr for replay. " ^
            "Symbolic replay depends on the solver's string proof rules."
        }
      val datatype_record =
        HOLTheoryEncoding {
          feature = "HOL datatypes and recursive datatypes",
          smt_theory = "Datatypes",
          mode = ConservativeEmbedding,
          parse = true,
          typecheck = true,
          translate = true,
          notes =
            "SMT-LIB datatype commands are parsed/typechecked; HOL TypeBase " ^
            "datatypes are emitted as native SMT-LIB Datatypes with checked " ^
            "constructor, selector, tester, exhaustiveness, and acyclicity replay.",
          proof_obligation =
            "Replay is checked for TypeBase-backed constructor disjointness, injectivity, selectors, testers, exhaustiveness, and acyclicity; unsupported certificate shapes remain explicit diagnostics."
        }
      val fp_record =
        HOLTheoryEncoding {
          feature =
            "SMT floating point and proved binary_ieee classification, " ^
            "comparison, abs/neg, add/sub/mul/div/sqrt/fma transfer",
          smt_theory = "FloatingPoint",
          mode = NativeSMTLIB,
          parse = true,
          typecheck = true,
          translate = true,
          notes =
            "The canonical-NaN smtfp carrier and its native operators are " ^
            "emitted as SMT-LIB FloatingPoint.  Native binary_ieee terms " ^
            "on the enumerated transfer surface are rewritten through " ^
            "smtfp_intro and proved homomorphism and binder theorems.  A " ^
            "residual raw float, including raw record equality, is emitted " ^
            "as an uninterpreted sort; it is never an SMT FloatingPoint sort.",
          proof_obligation =
            "The exact smtfp carrier justifies native sort equality, and " ^
            "the native_float_transfer_infos theorem list discharges the " ^
            "binary_ieee transfer.  Checked Z3 4.x and cvc5 CPC replay " ^
            "cover the native smtfp surface and transferred " ^
            "classification/comparison goals; " ^
            "an over-budget bit-blast attempt fails and the next rung " ^
            "runs, while unsupported symbolic arithmetic uses the " ^
            "structured D2 rung."
        }
      val z3_ext_record =
        HOLTheoryEncoding {
          feature = "sequences, sets, and bags",
          smt_theory = "Z3 sequence/set/bag extensions",
          mode = if sets orelse bags then NativeSMTLIB
                 else ConservativeEmbedding,
          parse = true,
          typecheck = true,
          translate = true,
          notes =
            if sequences andalso sets andalso bags then
              "Stock list, pred_set, and bag operations emit their native " ^
              "dialects; non-finite cvc5 goals use quantified arrays."
            else if sequences then
              "Stock list operations emit the shared first-order seq.* " ^
              "surface; seq.update and seq.rev are cvc5-only."
            else if sets andalso bags then
              "Stock pred_set and bag operations emit their native dual " ^
              "dialects; non-finite cvc5 goals use quantified arrays."
            else if sets then
              "Stock pred_set operations emit Z3 array-sets or cvc5 finite " ^
              "set.* terms; non-finite cvc5 goals use quantified arrays."
            else if bags then
              "Stock bag operations emit Z3 Int arrays with (_ map ...) or " ^
              "finite cvc5 bag.* terms; non-finite cvc5 goals use arrays."
            else
              "Z3 extension symbols are parser/typechecker entries only.",
          proof_obligation =
            "Checked Z3 replay uses SmtSeqProve for native Seq terms, " ^
            "SmtArrayProve for sets, and SmtBagProve over the array/arith " ^
            "bag encoding; cvc5 CPC replay uses the corresponding checked " ^
            "Seq/Set/Bag rules."
        }
      val regex_record =
        HOLTheoryEncoding {
          feature = "regular expressions",
          smt_theory = "UnicodeStrings RegLan",
          mode = ConservativeEmbedding,
          parse = true,
          typecheck = true,
          translate = true,
          notes =
            "Native smtstring/RegLan terms use the UnicodeStrings surface; " ^
            "HOL regex libraries have no implicit RegLan injection.",
          proof_obligation =
            "A checked soundness argument must relate HOL regex languages to SMT-LIB RegLan membership and Unicode string semantics before replay support."
        }
      val (ho_mode, ho_notes) =
        case regime of
          FirstOrder =>
            (ConservativeEmbedding,
             "The FirstOrder regime conservatively embeds HOL function " ^
             "types as nested SMT-LIB Arrays, with select/store for " ^
             "application/update.")
        | HigherOrder Standard27 =>
            (NativeSMTLIB,
             "The HigherOrder Standard27 regime emits native SMT-LIB 2.7 " ^
             "HO-Core maps, lambdas, and application.")
        | HigherOrder Z3LambdaArray =>
            (NativeSMTLIB,
             "The HigherOrder Z3LambdaArray dialect lowers HO-Core maps " ^
             "to equivalent nested Arrays/select while retaining lambdas.")
      val ho_core_record =
        HOLTheoryEncoding {
          feature =
            "HOL function types, lambda abstractions, and application",
          smt_theory = "HO-Core",
          mode = ho_mode,
          parse = true,
          typecheck = true,
          translate = true,
          notes = ho_notes,
          proof_obligation =
            "Checked replay must reconstruct lambda, beta/eta, partial " ^
            "application, and function-extensionality proof steps without " ^
            "oracles before replay support is claimed."
        }
    in
      (if has_hol_strings then [string_record] else []) @
      [datatype_record, fp_record] @
      (if sequences orelse sets orelse bags then [z3_ext_record] else []) @
      [regex_record, ho_core_record]
    end

  (* Metadata needs first occurrences in raw preorder. A repeated subtree
     contributes no new symbol or string presence in this emission context. *)
  fun record_encodings known_finite terms =
    let
      val recent = ref boolSyntax.T
      val previous = ref boolSyntax.T
      val empty = boolSyntax.T
      val history = Portable.HOLSusp.delay
        (fn () => Array.array (256,(empty,empty,empty,empty)))
      val symbols = ref (Redblackset.empty (Lib.pair_compare (Term.compare,
        Lib.pair_compare (String.compare, Int.compare))))
      val records = ref []
      val strings = ref false
      fun observe tm =
        let
          val spine as (head,_) = boolSyntax.strip_comb tm
          val _ = case builtin_encoding_at tm spine of
              NONE => ()
            | SOME (encoding as (symbol,arity)) =>
                let val key = (head,encoding)
                in
                  if Redblackset.member (!symbols,key) then ()
                  else
                    (symbols := Redblackset.add (!symbols,key);
                     records := EncodedSymbol {hol_term=head,smt_symbol=symbol,
                       arity=arity} :: !records)
                end
        in
          (* The operator type contains the application's result type,
             and descending through operators visits every constant head. *)
          if not (!strings orelse Term.is_comb tm) andalso
             (type_contains_string (Term.type_of tm) orelse is_string_const tm)
          then strings := true
          else ()
        end
      fun compound tm = Term.is_comb tm orelse Term.is_abs tm
      val branching = application_fork compound
      (* Sample branch depths and retain a short history at each sampled
         depth. Only a pointer match can skip a completed visit. *)
      fun remember depth tm visit =
        if Portable.pointer_eq (tm,!recent) orelse
           Portable.pointer_eq (tm,!previous) then ()
        else
          let fun finish () = (visit (); previous := !recent; recent := tm)
          in
            if depth < 4 orelse depth mod 4 <> 0 then finish ()
            else
              let
                val table = Portable.HOLSusp.force history
                val index = depth div 4 mod Array.length table
                val (a,b,c,d) = Array.sub (table,index)
              in
                if Portable.pointer_eq (tm,a) orelse
                   Portable.pointer_eq (tm,b) orelse
                   Portable.pointer_eq (tm,c) orelse
                   Portable.pointer_eq (tm,d) then ()
                else (finish (); Array.update (table,index,(tm,a,b,c)))
              end
          end
      fun walk root depth tm =
        if known_finite tm then observe boolSyntax.T
        else if Term.is_comb tm then
          let
            val (rator,rand) = Term.dest_comb tm
            val branch = root orelse branching (rator,rand)
            val next = if branch then depth + 1 else depth
            fun visit () =
              (observe tm; walk false next rator; walk false next rand)
          in
            if branch then remember depth tm visit else visit ()
          end
        else if Term.is_abs tm then
          let fun visit () =
            (observe tm; walk false depth (Lib.snd (Term.dest_abs tm)))
          in if root then remember depth tm visit else visit () end
        else observe tm
      val _ = List.app (walk true 0) terms
    in (!records,!strings) end

  (* Only final emitted datatype blocks authorize grouped type records. *)
  fun type_declaration_records tydict datatype_records =
    let
      fun add_datatype (DatatypeDeclaration {hol_types, ...}, types) =
            HOLset.addList (types, hol_types)
        | add_datatype (_, types) = types
      val datatype_types = List.foldl add_datatype
        (HOLset.empty Type.compare) datatype_records
      fun add_type_record (ty, name, acc) =
        if HOLset.member (datatype_types, ty) then acc
        else type_decl_record (ty, name) :: acc
      val type_records = Redblackmap.foldl add_type_record [] tydict
    in List.rev type_records @ datatype_records end

  fun emitted_datatype_records tydict declarations =
    case !(emitted_datatypes ()) of
      [] => []
    | datatypes =>
        let
          fun index (record as DatatypeDeclaration {declaration, ...}, table) =
                let val older =
                  Option.getOpt (Redblackmap.peek (table, declaration), [])
                in Redblackmap.insert (table, declaration, record :: older) end
            | index (_, table) = table
          (* Keep the newest matching record first for each declaration. *)
          val indexed = List.foldr index
            (Redblackmap.mkDict String.compare) datatypes
          fun matches (DatatypeDeclaration {hol_types, smt_names, ...}) =
                ListPair.allEq (fn (ty, name) =>
                  Redblackmap.peek (tydict, ty) = SOME name)
                  (hol_types, smt_names)
            | matches _ = false
          fun record text =
            case Redblackmap.peek (indexed, text) of
              NONE => NONE
            | SOME candidates => List.find matches candidates
        in List.mapPartial record (declarations ()) end

  fun build_translation_records known_finite
      regime regime_reason terms logic reason
      features tydict tmdict datatype_records recorded_sorts =
    let
      val regime_record =
        RegimeSelection {regime = regime, reason = regime_reason}
      val logic_record = LogicSelection {logic = logic, reason = reason,
        features = features}
      val type_records = type_declaration_records tydict datatype_records
      val term_decl = term_decl_for_tmdict recorded_sorts regime tydict
      val term_records = Redblackmap.foldl (fn (key, name, acc) =>
        term_decl (key, name) :: acc)
        [] tmdict
      val (builtin_records,has_hol_strings) =
        record_encodings known_finite terms
      val advanced_records = advanced_encoding_records_with_presence regime
        {has_hol_strings = has_hol_strings} features
    in
      regime_record :: logic_record :: type_records @
      List.rev term_records @ List.rev builtin_records @ advanced_records
    end

  fun datatype_constructors_with_origin origin ty =
    case TypeBase.fetch ty of
      SOME tyinfo =>
        List.map (TypeBasePure.cinst ty)
          (TypeBasePure.constructors_of tyinfo)
    | NONE => raise ERR origin "missing TypeBase entry"

  val datatype_constructors =
    datatype_constructors_with_origin "datatype_constructors"
  val datatype_template_constructors =
    datatype_constructors_with_origin "datatype_constructor_infos"

  fun datatype_tester_term ty constructor arg =
    let
      fun clause constructor' =
        let
          val (doms, _) = boolSyntax.strip_fun (Term.type_of constructor')
          val vars = List.map Term.genvar doms
          val pat = Term.list_mk_comb (constructor', vars)
          val result =
            if Term.same_const constructor constructor' then boolSyntax.T
            else boolSyntax.F
        in
          (pat, result)
        end
    in
      TypeBase.mk_case
        (arg, List.map clause (datatype_template_constructors ty))
    end

  fun datatype_selector_term ty constructor selector_index arg =
    let
      fun domains tm = Lib.fst (boolSyntax.strip_fun (Term.type_of tm))
      val constructors = datatype_template_constructors ty
      val selector_ty =
        case List.find (Term.same_const constructor) constructors of
          SOME constructor' => List.nth (domains constructor', selector_index)
        | NONE => raise ERR "datatype_selector_term" "missing constructor"
      fun clause constructor' =
        let
          val vars = List.map Term.genvar (domains constructor')
          val pat = Term.list_mk_comb (constructor', vars)
          val result =
            if Term.same_const constructor constructor' then
              List.nth (vars, selector_index)
            else
              boolSyntax.mk_arb selector_ty
        in
          (pat, result)
        end
    in
      TypeBase.mk_case (arg, List.map clause constructors)
    end

  datatype parser_datatype_case =
      ParserSelector of {constructor : Term.term, selector_index : int,
                         scrutinee : Term.term}
    | ParserTester of {constructor : Term.term, scrutinee : Term.term}

  (* These are exactly the HOL terms installed in the parser dictionary for
     SMT datatype selectors and testers.  Recognizing them centrally makes
     them fixed points of both preprocessing and outbound translation. *)
  fun parser_datatype_case tm =
    let
      val (_, scrutinee, clauses) = TypeBase.dest_case tm
      val ty = Term.type_of scrutinee
      (* A selector returns a variable in one branch and ARB elsewhere.
         A tester returns T in one branch and F elsewhere. *)
      fun unique_branch matches =
        let
          fun scan found [] = found
            | scan found ((clause as (_, rhs)) :: rest) =
                if matches rhs then
                  case found of
                    SOME _ => NONE
                  | NONE => scan (SOME clause) rest
                else scan found rest
        in scan NONE clauses end
      fun selector_for (pattern, rhs) =
        let
          val (constructor, fields) = boolSyntax.strip_comb pattern
          fun find _ [] = NONE
            | find index (field :: rest) =
                if Term.aconv rhs field andalso Term.aconv tm
                     (datatype_selector_term ty constructor index
                       scrutinee) then
                  SOME (ParserSelector {constructor = constructor,
                    selector_index = index, scrutinee = scrutinee})
                else find (index + 1) rest
        in find 0 fields end
      fun tester_for (pattern, _) =
        let val (constructor, _) = boolSyntax.strip_comb pattern
        in
          (* A literal case has a variable pattern. *)
          if Term.is_const constructor andalso
             Term.aconv tm (datatype_tester_term ty constructor scrutinee)
          then SOME (ParserTester {constructor = constructor,
            scrutinee = scrutinee})
          else NONE
        end
      fun check matches validate =
        case unique_branch matches of
          SOME clause => validate clause
        | NONE => NONE
    in
      case check Term.is_var selector_for of
        SOME result => SOME result
      | NONE => check (Term.aconv boolSyntax.T) tester_for
    end
    handle Feedback.HOL_ERR _ => NONE

  type datatype_case_parts = {
    data_ty : Type.hol_type,
    scrutinee : Term.term,
    constructors : Term.term list,
    branches : Term.term list
  }

  (* Decompose a HOL datatype case using the same selector spelling that the
     parser assigns to SMT selector applications. *)
  fun datatype_case_parts tm : datatype_case_parts =
    let
      val (_, scrutinee, clauses) = TypeBase.dest_case tm
      val data_ty = Term.type_of scrutinee
      val constructors = datatype_constructors data_ty
      fun clause_for constructor =
        case List.find
            (fn (pattern, _) =>
              let val (head, _) = boolSyntax.strip_comb pattern
              in Term.same_const constructor head end)
            clauses of
          SOME clause => clause
        | NONE => raise ERR "datatype_case_parts" "missing case branch"
      fun branch constructor =
        let
          val (pattern, rhs) = clause_for constructor
          val (_, pattern_args) = boolSyntax.strip_comb pattern
          val (doms, _) = boolSyntax.strip_fun (Term.type_of constructor)
          val _ = if List.length pattern_args = List.length doms then ()
                  else raise ERR "datatype_case_parts"
                    "case pattern arity mismatch"
          val selectors = List.map
            (fn n => datatype_selector_term data_ty constructor n scrutinee)
            (List.tabulate (List.length doms, fn n => n))
          val subst = ListPair.mapEq
            (fn (redex, residue) => {redex = redex, residue = residue})
            (pattern_args, selectors)
        in
          Term.subst subst rhs
        end
    in
      {data_ty = data_ty, scrutinee = scrutinee,
       constructors = constructors, branches = List.map branch constructors}
    end

  fun datatype_case_normal_form tm =
    let
      val {data_ty, scrutinee, constructors, branches} =
        datatype_case_parts tm
      fun tester constructor =
        datatype_tester_term data_ty constructor scrutinee
      fun cascade [] [] = raise ERR "datatype_case_normal_form"
            "empty datatype case"
        | cascade [_] [branch] = branch
        | cascade (constructor :: constructors) (branch :: branches) =
            boolSyntax.mk_cond
              (tester constructor, branch, cascade constructors branches)
        | cascade _ _ = raise ERR "datatype_case_normal_form"
            "case branch mismatch"
    in
      cascade constructors branches
    end

  fun add_datatype_parser_entries (ty, type_name, dict) =
    let
      val infos = datatype_constructor_infos ty type_name
      fun add_constructor ((constructor, cname, selectors), dict) =
        let
          val (doms, _) = boolSyntax.strip_fun (Term.type_of constructor)
          val arity = List.length doms
          fun constructor_parse token indices args =
            if List.null indices andalso List.length args = arity then
              Term.list_mk_comb (constructor, args)
            else
              SmtLib_Theories.decline ("<" ^ token ^ ">")
                "wrong number of arguments"
          fun selector_entry ((selector_index, (selector_name, _)), dict) =
            let
              fun selector_parse token indices args =
                case (indices, args) of
                  ([], [arg]) =>
                    datatype_selector_term ty constructor selector_index arg
                | _ => SmtLib_Theories.decline ("<" ^ token ^ ">")
                    "one argument expected"
            in
              Library.extend_dict ((selector_name, selector_parse), dict)
            end
          fun tester_parse token indices args =
            case (indices, args) of
              ([index], [arg]) =>
                let
                  val index_matches_constructor =
                    Term.aconv index constructor
                    handle Feedback.HOL_ERR _ => false
                  val index_name =
                    Lib.fst (Term.dest_var index)
                    handle Feedback.HOL_ERR _ =>
                      #Name (Term.dest_thy_const index)
                in
                  if same_type (Term.type_of arg, ty) andalso
                     (index_name = cname orelse index_matches_constructor) then
                    datatype_tester_term ty constructor arg
                  else
                    SmtLib_Theories.decline
                      ("<" ^ token ^ " " ^ cname ^ ">")
                      "tester constructor mismatch"
                end
            | _ => SmtLib_Theories.decline
                ("<" ^ token ^ " " ^ cname ^ ">")
                "one constructor index and one argument expected"
          val dict = Library.extend_dict ((cname, constructor_parse), dict)
          val dict = Library.extend_dict (("is", tester_parse), dict)
          val numbered = ListPair.zipEq
            (List.tabulate (List.length selectors, fn n => n), selectors)
        in
          List.foldl selector_entry dict numbered
        end
    in
      List.foldl add_constructor dict infos
    end

  fun parser_datatype_term_dictionary_from_types types initial =
    Redblackmap.foldl (fn (ty, name, dict) =>
      case datatype_family ty of
        SOME _ => add_datatype_parser_entries (ty, name, dict)
      | NONE => dict) initial types

  local
    datatype count_view =
        UnchangedSort of Type.hol_type
      | BagCountSort of Type.hol_type
      | FunctionSort of count_view * count_view

    fun view_type wire view =
      case view of
        UnchangedSort ty => ty
      | BagCountSort elt =>
          Type.--> (elt, if wire then intSyntax.int_ty else numSyntax.num)
      | FunctionSort (domain, range) =>
          Type.--> (view_type wire domain, view_type wire range)

    fun transport_counts wire view tm =
      case view of
        UnchangedSort _ => tm
      | BagCountSort elt =>
          let
            val var = Term.genvar elt
            val count = Term.mk_comb (tm, var)
          in
            Term.mk_abs (var, if wire then intSyntax.mk_injected count
                             else intSyntax.mk_Num count)
          end
      | FunctionSort (domain, range) =>
          let
            val var = Term.genvar (view_type wire domain)
            val arg = transport_counts (not wire) domain var
          in
            Term.mk_abs (var, transport_counts wire range
              (Term.mk_comb (tm, arg)))
          end

    fun declaration_sorts (domains, range) =
      let
        open SmtLib_Parser
        val text = "(declare-fun replay (" ^
          String.concatWith " " domains ^ ") " ^ range ^ ")"
      in
        case List.map node_of (parse_script_string text) of
          [CmdDeclareFun (_, domains, range)] => (text, domains, range)
        | _ => raise ERR "declaration_sorts" "expected emitted term declaration"
      end

    fun dictionary_view tydict (sorts as (domains, range)) tm =
      if not (List.exists (String.isSubstring "(Array ") (range :: domains))
      then tm
      else
        let
          open SmtLib_Parser
          val (text, domains, range) = declaration_sorts sorts
          fun function_view domain range =
            case (domain, range) of
              (UnchangedSort dom, UnchangedSort rng) =>
                UnchangedSort (Type.--> (dom, rng))
            | _ => FunctionSort (domain, range)
          fun sort_view ty sort =
            case node_of sort of
              SortApply (name, [index, count]) =>
                if node_of name = "Array" then
                  (case Lib.total Type.dom_rng ty of
                     SOME (elt, result) =>
                       if result = numSyntax.num andalso
                          (case node_of count of SortIdentifier "Int" => true
                           | _ => false) andalso
                          elt = parse_located_sort tydict text index then
                         BagCountSort elt
                       else function_view (sort_view elt index)
                         (sort_view result count)
                   | NONE => UnchangedSort ty)
                else if node_of name = "->" then spine_view ty [index, count]
                else UnchangedSort ty
            | SortApply (name, args) =>
                if node_of name = "->" then spine_view ty args
                else UnchangedSort ty
            | _ => UnchangedSort ty
          and spine_view ty nodes =
            case nodes of
              [] => UnchangedSort ty
            | [result] => sort_view ty result
            | domain :: rest =>
                case Lib.total Type.dom_rng ty of
                  SOME (dom, rng) =>
                    function_view (sort_view dom domain) (spine_view rng rest)
                | NONE => UnchangedSort ty
        in transport_counts true (spine_view (Term.type_of tm) (domains @ [range])) tm end
  in
  (* Proofs can use either SMT-LIB spelling of a conversion. A query that
     emitted it natively has the HolSmt operator in its asserted terms. *)
  fun native_int_bv_parser_dict records dict =
    let
      open SmtLib_Theories
      fun apply_at_width head width argument =
        Term.mk_comb (Term.inst [{redex = Type.alpha, residue = width}] head,
          argument)
      fun ubv_to_int w = apply_at_width smt_bv2nat_tm (wordsSyntax.dim_of w) w
      fun int_to_bv width =
        apply_at_width smt_int2bv_tm (word_index_type width)
      fun entries head names parse dict =
        if List.exists (fn EncodedSymbol {hol_term, ...} =>
             Term.same_const head hol_term
           | _ => false) records
        then List.foldl (fn (name, dict) =>
          Redblackmap.insert (dict, name, [parse])) dict names
        else dict
    in
      entries smt_bv2nat_tm ["ubv_to_int", "bv2nat"] (K_zero_one ubv_to_int)
        (entries smt_int2bv_tm ["int_to_bv", "int2bv"] (K_one_one int_to_bv)
          dict)
    end

  fun parser_dicts_for_translation_aux solver
      ({logic, regime, tydict, tmdict, bag_array_sorts, records,
        generated_array_definitions, ...} : translation) =
    let
      fun parsedicts_for_logic logic =
        (case solver of
           SOME solver => SmtLib_Logics.parsedicts_of_solver_logic solver logic
         | NONE => SmtLib_Logics.parsedicts_of_any_solver_logic logic)
        handle e as Feedback.HOL_ERR _ =>
          if String.isSubstring "DT" logic then
            (case solver of
               SOME solver =>
                 SmtLib_Logics.parsedicts_of_solver_logic solver "ALL"
             | NONE => SmtLib_Logics.parsedicts_of_any_solver_logic "ALL")
          else
            raise e
      val ty_dict = Redblackmap.foldl (fn (ty, s, dict) =>
        Redblackmap.insert (dict, s, [SmtLib_Theories.K_zero_zero ty]))
        (Redblackmap.mkDict String.compare) tydict
      val (logic_tydict, logic_tmdict) = parsedicts_for_logic logic
      val parser_tydict = Library.union_dict logic_tydict ty_dict
      (* The lambdas that declared functions stand for, and those of their
         partial applications, each with the entry of its function and the
         operands applied so far. *)
      val views = ref (Redblackmap.mkDict Term.compare :
        (Term.term, (Term.term list -> Term.term) * Term.term list)
        Redblackmap.dict)
      fun add_view term apply applied =
        if Term.is_abs term then
          views := Redblackmap.insert (!views, term, (apply, applied))
        else ()
      (* HO-Core application of such a lambda, as the entry of its function
         applies it to the operands. *)
      fun apply_view token indices terms =
        let
          fun decline () = SmtLib_Theories.decline "<HO-Core.@>"
            "the applied term is not the lambda of a declared function"
        in
          case (token, indices, terms) of
            ("@", [], function :: (operands as _ :: _)) =>
              if not (Term.is_abs function) then decline ()
              else
                (case Redblackmap.peek (!views, function) of
                   SOME (apply, applied) => apply (applied @ operands)
                 | NONE => decline ())
          | _ => decline ()
        end
      fun add_term s n source dict =
        let
          val accepted_arity =
            case regime of
              FirstOrder => (fn args => List.length args = n)
            | HigherOrder _ =>
                let
                  val full_arity = List.length (Lib.fst (boolSyntax.strip_fun
                    (Term.type_of source)))
                in fn args => List.length args <= full_arity end
          fun apply args =
            if accepted_arity args then
              let
                val term = List.foldl (fn (arg,function) =>
                  if Term.is_abs function then
                    Term.beta_conv (Term.mk_comb (function,arg))
                  else Term.mk_comb (function,arg)) source args
              in add_view term apply args; term end
            else
              SmtLib_Theories.decline ("<" ^ s ^ ">")
                "wrong number of arguments"
        in
          add_view source apply [];
          Redblackmap.insert (dict, s,
            [Lib.K (SmtLib_Theories.zero_args apply)])
        end
      val tm_dict = Redblackmap.foldl (fn ((tm, n), s, dict) =>
        let
          val source =
            case (solver, bag_array_sorts) of
              (SOME "cvc5", SOME sorts) =>
                (case sorts (tm, n) of
                   SOME signature_sorts =>
                     dictionary_view parser_tydict signature_sorts tm
                 | NONE => tm)
            | _ => tm
        in add_term s n source dict end)
        (Redblackmap.mkDict String.compare) tmdict
      val tm_dict = Library.union_dict logic_tmdict
        (parser_datatype_term_dictionary_from_types tydict tm_dict)
      val tm_dict = native_int_bv_parser_dict (records ()) tm_dict
      fun add_definition ({name, arity, binders, sorts, body}, dict) =
        let
          val (text, domains, range) = declaration_sorts sorts
          val parse_sort = SmtLib_Parser.parse_located_sort parser_tydict text
          val expected_type = List.foldr Type.--> (parse_sort range)
            (List.map parse_sort domains)
          val source = SmtLib_Parser.parse_generated_lambda
            (parser_tydict, dict) binders (render_output body)
          val _ = Term.type_of source = expected_type orelse
            raise ERR "parser_dicts_for_translation"
              ("type mismatch in generated array definition " ^ name)
        in add_term name arity source dict end
      val tm_dict =
        if solver = SOME "cvc5" then
          List.foldl add_definition tm_dict generated_array_definitions
        else tm_dict
      val tm_dict =
        if Redblackmap.numItems (!views) = 0 then tm_dict
        else Library.extend_dict (("@", apply_view), tm_dict)
    in
      (parser_tydict, tm_dict)
    end
  end

  (* Query-local and populated only when a datatype name is needed. *)
  val current_type_names = ThreadCell.new (fn () => (NONE :
    (((Type.hol_type, string) Redblackmap.dict * string Redblackset.set)
      option ref) option))

  fun cached_type_names dictionary =
    case !(current_type_names ()) of
      SOME cache =>
        (case !cache of
           SOME (saved, names) =>
             if Portable.pointer_eq (saved, dictionary) then SOME names
             else NONE
         | NONE => NONE)
    | NONE => NONE

  fun remember_type_names dictionary names =
    Option.app (fn cache => cache := SOME (dictionary, names))
      (!(current_type_names ()))

  (* Returns the updated type dictionary, declarations, and sort name. *)
  fun uninterpreted_type (tydict, ty) =
    let
      val name = ty_prefix ^ Int.toString (Redblackmap.numItems tydict)
      val decl = "(declare-sort " ^ name ^ " 0)\n"
    in
      if Library.trace() > 0 andalso Type.is_type ty then
        printed_warning "translate_type"
          (fn () => "uninterpreted type " ^ Hol_pp.type_to_string ty)
      else
        ();
      if Library.trace() > 2 then
        Feedback.HOL_MESG ("HolSmtLib (SmtLib): inventing name '" ^ name ^
          "' for HOL type '" ^ Hol_pp.type_to_string ty ^ "'")
      else
        ();
      let val updated = Redblackmap.insert (tydict, ty, name)
          val _ = Option.app
            (fn names => remember_type_names updated
              (Redblackset.add (names, name))) (cached_type_names tydict)
      in (updated, ([decl], name)) end
    end
  structure DatatypeGraph = Graph(
    type key = Type.hol_type
    val ord = Type.compare
    val pp = HOLPP.add_string o Hol_pp.type_to_string
  )

  (* Keep the sort of the emitted expression distinct from its HOL type.
     In particular a Bag, Array and arrow can have the same HOL type. *)
  datatype emitted_sort = Sort of string * emitted_sort list

  fun arrow_sort domains range =
    List.foldr (fn (domain, result) => Sort ("->", [domain, result]))
      range domains

  fun parse_emitted_sort text =
    let
      val tokens = String.tokens Char.isSpace
        (String.translate (fn #"(" => " ( " | #")" => " ) "
           | c => str c) text)
      fun parse ("(" :: head :: rest) =
          let
            fun arguments (")" :: rest) args =
                (List.rev args, rest)
              | arguments rest args =
                let val (arg, rest) = parse rest
                in arguments rest (arg :: args) end
            val (args, rest) = arguments rest []
            val sort = if head = "->" then
                arrow_sort (List.take (args, length args - 1)) (List.last args)
              else if head = "Set" andalso !(current_set_backend ()) = Z3Set then
                Sort ("Array",args @ [Sort ("Bool",[])])
              else Sort (head, args)
          in (sort, rest) end
        | parse (atom :: rest) = (Sort (atom, []), rest)
        | parse [] = raise ERR "parse_emitted_sort" "missing sort"
    in
      case parse tokens of
        (sort, []) => sort
      | _ => raise ERR "parse_emitted_sort" "malformed sort"
    end

  fun emitted_sort_text (Sort (name,[])) = name
    | emitted_sort_text (Sort ("->",[domain,range])) =
        let
          fun spine (Sort ("->",[domain,range])) = domain :: spine range
            | spine range = [range]
        in
          "(-> " ^ String.concatWith " "
            (List.map emitted_sort_text (domain :: spine range)) ^ ")"
        end
    | emitted_sort_text (Sort (name,args)) =
        "(" ^ name ^ " " ^
        String.concatWith " " (List.map emitted_sort_text args) ^ ")"

  fun cvc5_collections () = !(current_set_backend ()) <> Z3Set

  fun validate_emitted_sort sort =
    let
      fun validate (Sort ("Array", [Sort ("Array", _), _])) =
            raise NestedTranslation (ERR "translate_type"
              "cvc5 does not support array-valued array indices")
        | validate (Sort (_, args)) = List.app validate args
    in if cvc5_collections () then validate sort else () end

  fun translate_type regime (tydict, ty) =
    if !(current_native_sequence_emission ()) andalso
       is_native_sequence_type ty then
      let
        val (tydict, (decls, element_sort)) =
          translate_type regime (tydict, listSyntax.dest_list_type ty)
      in
        (tydict, (decls, "(Seq " ^ element_sort ^ ")"))
      end
    else if Option.isSome (seq_reglan_element ty) then
      let
        val (tydict, (decls, element_sort)) =
          translate_type regime (tydict, valOf (seq_reglan_element ty))
      in
        (tydict, (decls, "(RegEx (Seq " ^ element_sort ^ "))"))
      end
    else if is_function_type ty then
      (case regime of
         HigherOrder Standard27 =>
           let
             val (doms, rng) = boolSyntax.strip_fun ty
             val (tydict, declnames) =
               Lib.foldl_map (translate_type regime) (tydict, doms @ [rng])
             val (declss, names) = Lib.split declnames
           in
             (tydict, (List.concat declss,
               "(-> " ^ String.concatWith " " names ^ ")"))
           end
       | _ =>
           let
             val (dom, rng) = Type.dom_rng ty
             val (tydict, (domdecls, domname)) =
               translate_type regime (tydict, dom)
             val (tydict, (rngdecls, rngname)) =
               translate_type regime (tydict, rng)
             val sort = "(Array " ^ domname ^ " " ^ rngname ^ ")"
             val _ = if cvc5_collections () then
                 validate_emitted_sort (parse_emitted_sort sort)
               else ()
           in
             (tydict, (domdecls @ rngdecls, sort))
           end)
    else
      case first_success (fn (_, f) => f ty)
          (TypeNet.match (builtin_types, ty)) of
        SOME name => (tydict, ([], name))
      | NONE =>
        (case Redblackmap.peek (tydict, ty) of
          SOME name => (tydict, ([], name))
        | NONE =>
          (case translate_datatype_type regime (tydict, ty) of
            SOME result => result
          | NONE =>
            let
              val _ =
                case TypeBase.fetch ty of
                  SOME _ =>
                    if Library.trace () > 0 then
                      printed_warning "translate_type" (fn () =>
                        "datatype fallback for " ^ Hol_pp.type_to_string ty)
                    else
                      ()
                | NONE => ()
            in
              uninterpreted_type (tydict, ty)
            end))
  and translate_datatype_type regime (tydict, ty) =
    case datatype_family ty of
      NONE => NONE
    | SOME initial_family =>
      let
        fun constructor_doms ty = List.concat (List.map
          (Lib.fst o boolSyntax.strip_fun o Term.type_of o
           TypeBasePure.cinst ty) (TypeBase.constructors_of ty))
        fun known ty seen = Redblackset.member (seen, ty) orelse
          Option.isSome (Redblackmap.peek (tydict, ty))
        (* A nested container can refer back to its parent datatype without
           appearing in the parent's induction theorem. Collect the whole
           dependency closure before partitioning its recursive components. *)
        fun collect (ty, acc as (seen, _)) =
          if known ty seen then acc
          else if !(current_native_sequence_emission ()) andalso
                  is_native_sequence_type ty then
            collect (listSyntax.dest_list_type ty, acc)
          else if is_function_type ty then
            let val (dom, rng) = Type.dom_rng ty
            in collect (rng, collect (dom, acc)) end
          else if has_type_builtin ty then acc
          else case datatype_family ty of
            NONE => acc
          | SOME family => collect_family family acc
        and collect_family family (seen, entries_rev) =
          let
            val fresh = List.filter (fn ty => not (known ty seen)) family
            val entries = List.map (fn ty => (ty, constructor_doms ty)) fresh
            val seen = Redblackset.addList (seen, fresh)
          in
            List.foldl
              (fn ((_, fields), acc) => List.foldl collect acc fields)
              (seen, List.revAppend (entries, entries_rev)) entries
          end
        val (family_set, family_rev) =
          collect_family initial_family (Redblackset.empty Type.compare, [])
        val family = List.rev family_rev
        fun field_dependencies ty =
          if !(current_native_sequence_emission ()) andalso
             is_native_sequence_type ty then
            field_dependencies (listSyntax.dest_list_type ty)
          else if is_function_type ty then
            let val (dom, rng) = Type.dom_rng ty
            in field_dependencies dom @ field_dependencies rng end
          else if Redblackset.member (family_set, ty) then [ty]
          else []
        val graph = List.foldl (fn ((ty, _), graph) =>
          DatatypeGraph.new_node (ty, ()) graph) DatatypeGraph.empty family
        fun add_dependencies ((ty, fields), graph) =
          List.foldl (fn (field, graph) =>
            List.foldl (fn (dependency, graph) =>
              DatatypeGraph.add_edge (dependency, ty) graph) graph
              (field_dependencies field)) graph fields
        val components = DatatypeGraph.strong_conn
          (List.foldl add_dependencies graph family)
        (* Share the reverse index across successive registrations. A retry
           may return to an earlier dictionary, so reuse only an exact hit. *)
        val used_names = case cached_type_names tydict of
            SOME names => names
          | NONE => Redblackmap.foldl
              (fn (_, name, names) => Redblackset.add (names, name))
              (Redblackset.empty String.compare) tydict
        fun add_name ((fam_ty, _), (used, dict)) =
          let
            fun unavailable (_, name) =
              is_smt_reserved smt_reserved_type_names name orelse
              Redblackset.member (used, name)
            val name =
              fresh_smt_name_avoiding unavailable (type_name_stem fam_ty)
          in
            (Redblackset.add (used, name),
             Redblackmap.insert (dict, fam_ty, name))
          end
        val (names, tydict_with_family) =
          List.foldl add_name (used_names, tydict) family
        val _ = remember_type_names tydict_with_family names
        fun translate_constructor_doms ((_, fields), acc) =
          let
            fun translate_dom (dom, (dict, decls_rev, sorts)) =
              let
                val (dict, (new_decls, sort)) =
                  translate_type regime (dict, dom)
              in
                (dict, List.revAppend (new_decls, decls_rev),
                 Redblackmap.insert (sorts, dom, sort))
              end
          in
            List.foldl translate_dom acc fields
          end
        val (tydict, dependency_decls_rev, field_sorts) =
          List.foldl translate_constructor_doms
            (tydict_with_family, [], Redblackmap.mkDict Type.compare) family
        fun field_sort ty =
          case Redblackmap.peek (field_sorts, ty) of
            SOME sort => sort
          | NONE => smt_sort_of_type regime tydict ty
        (* An acyclic datatype used as an Array index must already be
           declared: Z3 rejects it as non-covariant in a mutual block. *)
        fun declare_component types =
          let
            val names = List.map (fn ty => Redblackmap.find (tydict, ty))
              types
            val declaration = datatype_declaration_text field_sort types names
            val _ = emitted_datatypes () :=
              DatatypeDeclaration {hol_types = types, smt_names = names,
                declaration = declaration} :: !(emitted_datatypes ())
          in
            declaration
          end
        val declarations = List.map declare_component components
        val name =
          case Redblackmap.peek (tydict, ty) of
            SOME n => n
          | NONE => raise ERR "translate_datatype_type" "unregistered type"
      in
        SOME (tydict, (List.revAppend (dependency_decls_rev, declarations),
                       name))
      end
      handle Feedback.HOL_ERR _ => NONE
           | Redblackmap.NotFound => NONE

  (* Translation has two regimes.  FirstOrder preserves the legacy,
     arity-keyed encoding: function values use nested Array sorts and
     application/update use select/store.  HigherOrder preserves first-class
     functions, lambdas, and partial application.  Standard27 emits native
     HO-Core syntax; Z3LambdaArray lowers function sorts and applications to
     nested Array/select.  Both dialects eta-expand partially applied ranked
     constants when omission would lose their built-in semantics. *)

  (* returns an updated accumulator, a (possibly empty) list of
     SMT-LIB (type and term) declarations, and the SMT-LIB
     representation of the given term *)
  fun beta_reduce t =
    boolSyntax.rhs (Thm.concl (Drule.LIST_BETA_CONV t))
    handle Feedback.HOL_ERR _ => t

  fun bag_count_body body =
    let val conv = simpLib.SIMP_CONV pureSimps.pure_ss
      SmtLib_NumericStock.bag_count_rewrites
    in boolSyntax.rhs (Thm.concl
      (Conv.QCONV conv (intSyntax.mk_injected body))) end

  fun encode_builtin (input as (rator, _)) =
    Lib.tryfind (fn parsefn => parsefn input) (Net.match rator builtin_symbols)

  fun has_ranked_semantics c =
    TypeBase.is_constructor c orelse
    (Term.is_const c andalso
      let val {Thy, Name, ...} = Term.dest_thy_const c
      in Redblackset.member (builtin_const_names, (Thy, Name)) end)

  fun record_array_definition definition =
    generated_array_definitions () :=
      definition :: !(generated_array_definitions ())

  (* Collection inference opens abstractions individually. Open quantifiers
     over functions the same way so that both paths use the same head keys. *)
  fun strip_collection_binder is_binder strip tm =
    let
      val prefix as (variables,_) = strip tm
      fun gather used bound current =
        if is_binder current then
          let val (variable,body) = Term.dest_abs (Term.rand current) in
            (* An unused outer binder can have the same key as an inner one. *)
            if HOLset.member (used,variable) then (List.rev bound,current)
            else gather (HOLset.add (used,variable)) (variable::bound) body
          end
        else (List.rev bound,current)
    in
      if List.exists (is_function_type o Term.type_of) variables
      then gather Term.empty_varset [] tm
      else prefix
    end

  fun translate_term_step (abstract_image, mixed_strings) translate z3_numbers
      regime apply_operator
      (acc as (tydict, tmdict), (bounds, tm)) =
  let
    val output_text = SmtLib_OutputFragments.text
    val output_concat = SmtLib_OutputFragments.concat
    val output_join = SmtLib_OutputFragments.join

    (* Only shape failures may try the next encoding. A NestedTranslation
       failure commits the error even inside a larger application. *)
    exception DispatchFailure of exn
    fun expected thunk =
      thunk () handle e as Feedback.HOL_ERR _ => raise DispatchFailure e
    fun probe f x = expected (fn () => f x)
    val syntax_error = ERR
    fun ERR name message = DispatchFailure (syntax_error name message)
    val translate = probe translate
    val metadata_dom_rng = probe Type.dom_rng
    fun metadata_translate_type regime input =
      let val (dict, (declarations, sort)) =
        expected (fn () => translate_type regime input)
      in (dict, (List.map output_text declarations, sort)) end
    fun output_term_declaration regime name domains range =
      output_text (term_declaration_text regime name domains range)
    fun metadata_constructor_infos ty name =
      expected (fn () => datatype_constructor_infos ty name)
    val metadata_smtfp_sort = probe smtfp_sort
    val metadata_datatype_excluded = probe datatype_translation_excluded
    val metadata_strip_fun = probe boolSyntax.strip_fun
    val metadata_fetch = probe TypeBase.fetch
    val metadata_case_const = probe TypeBasePure.case_const_of
    val metadata_constructors = probe TypeBasePure.constructors_of
    val bag_count_body = probe bag_count_body
    val bag_element_type = probe bag_element_type
    val builtin_encoding = probe builtin_encoding
    fun contextual_collection_argument head index =
      expected (fn () => contextual_signature_argument head index)
    val contextual_collection_limits = probe contextual_signature_limits
    fun contextual_collection_result head index =
      expected (fn () => contextual_signature_result head index)
    val datatype_selector_term = fn ty => fn constructor => fn index =>
      fn arg => expected (fn () =>
        datatype_selector_term ty constructor index arg)
    val declared_const_arity = probe declared_const_arity
    val dest_abs = probe Term.dest_abs
    val dest_bag_card = probe bagSyntax.dest_card
    val dest_comb = probe Term.dest_comb
    val dest_injected_string_operation = probe dest_injected_string_operation
    val dest_let = probe dest_carrier_let
    val dest_parsed_bag_literal = probe dest_parsed_bag_literal
    val dest_set_card = probe pred_setSyntax.dest_card
    val dest_update_comb = probe combinSyntax.dest_update_comb
    val encode_builtin = probe encode_builtin
    val has_ranked_semantics = probe has_ranked_semantics
    val hexadecimal_string = fn function_name => fn tm =>
      expected (fn () => hexadecimal_string function_name tm)
    val is_constructor = probe TypeBase.is_constructor
    val is_marked_bag_term = probe is_marked_bag_term
    val is_marked_set_term = probe is_marked_set_term
    val is_marked_raw_number = probe is_marked_raw_number
    val list_mk_abs = probe Term.list_mk_abs
    val list_mk_comb = probe Term.list_mk_comb
    val mk_comb = probe Term.mk_comb
    val mk_cons = probe listSyntax.mk_cons
    val mk_nil = probe listSyntax.mk_nil
    val native_string_literal = probe native_string_literal
    val parser_case = probe parser_datatype_case
    val check_smtfloat = probe reject_unsupported_smtfloat_constant
    val seq_at_shape = probe dest_seq_at_shape
    val seq_extract_shape = probe dest_seq_extract_shape
    val sequence_element_type = probe sequence_element_type
    val set_element_type = probe set_element_type
    val string_nth_shape = probe dest_string_nth_shape
    val strip_exists = probe (strip_collection_binder
      boolSyntax.is_exists boolSyntax.strip_exists)
    val strip_forall = probe (strip_collection_binder
      boolSyntax.is_forall boolSyntax.strip_forall)
    val term_to_string = probe Hol_pp.term_to_string
  in
  let
    fun contextual_limits head =
      if regime = HigherOrder Standard27 andalso
         not (Option.isSome (Redblackmap.peek (bounds, head))) then
        contextual_collection_limits head
      else NONE
    fun contextual_zero_prefix term =
      regime = HigherOrder Standard27 andalso
      let val (head, args) = boolSyntax.strip_comb term in
        case contextual_limits head of
          SOME (last_argument, last_result) =>
            let val rank = length args
            in rank = 0 orelse rank <= last_argument orelse
               rank < last_result
            end
        | NONE => false
      end
    fun effective_set term =
      is_marked_set_term term andalso not (contextual_zero_prefix term)
    fun effective_bag term =
      is_marked_bag_term term andalso not (contextual_zero_prefix term)
    val cvc_array_bags = !(current_bag_backend ()) = CVC5ArrayBag
    fun reject_bag_count backend =
      let
        fun reject message = raise NestedTranslation
          (syntax_error "translate_term" message)
      in
        case backend of
          CVC5ArrayBag => reject "cvc5 array bag count requires an Int coercion"
        | CVC5NativeBag =>
            reject "native cvc5 bag.count requires an Int coercion"
        | Z3ArrayBag => ()
      end
    fun reject_raw_bag_count () =
      if is_marked_raw_number tm then
        reject_bag_count (!(current_bag_backend ()))
      else ()
    fun reject_collection_index index =
      if (!(current_bag_backend ()) <> Z3ArrayBag andalso
          effective_bag index) orelse
         (!(current_set_backend ()) <> Z3Set andalso effective_set index) then
        raise NestedTranslation
          (syntax_error "translate_term"
            "unsupported cvc5 collection-valued index")
      else ()
    fun sort_error message = raise NestedTranslation
      (syntax_error "translate_term" ("SMT sort mismatch: " ^ message))
    fun checked_sort text =
      let val sort = parse_emitted_sort text
      in validate_emitted_sort sort; sort end
    fun typed sort document = (document,sort)
    fun document (doc,_) = doc
    fun sort_of (_,sort) = sort
    fun atom sort text = typed (checked_sort sort) (output_text text)
    val bool_sort = Sort ("Bool",[])
    val int_sort = Sort ("Int",[])
    fun require message expected actual =
      if cvc5_collections () andalso expected <> actual then sort_error message
      else ()
    fun match_args expected args =
      if cvc5_collections () then
        if length expected = length args then
          ListPair.appEq (fn (sort,arg) =>
            require "incompatible application argument sort" sort (sort_of arg))
            (expected,args)
        else sort_error "incompatible application arity"
      else ()
    fun symbol_sort (domains,range) =
      arrow_sort (List.map checked_sort domains) (checked_sort range)
    fun symbol (name,sorts) = typed (symbol_sort sorts) (output_text name)
    fun raw_sexpr name [] = output_text name
      | raw_sexpr name args =
          output_concat [output_text ("(" ^ name ^ " "),
            output_join " " args, output_text ")"]
    fun rendered sort name args =
      typed sort (raw_sexpr name (List.map document args))
    fun apply_sort sort [] = sort
      | apply_sort (Sort ("->",[domain,range])) (arg :: args) =
          (require "incompatible application argument sort" domain (sort_of arg);
           apply_sort range args)
      | apply_sort sort _ =
          if cvc5_collections () then sort_error "application of non-function sort"
          else sort
    fun ranked function name args =
      rendered (apply_sort (sort_of function) args) name args
    fun expression_application function [] = function
      | expression_application function arguments =
          typed (apply_sort (sort_of function) arguments)
            (output_concat [output_text "(", document function, output_text " ",
              output_join " " (List.map document arguments), output_text ")"])
    fun array_map operator arrays =
      output_concat [output_text ("((_ map " ^ operator ^ ") "),
        output_join " " (List.map document arrays), output_text ")"]
    fun array_parts name value =
      case sort_of value of
        Sort ("Array",[domain,range]) => (domain,range)
      | sort =>
          if cvc5_collections () then sort_error (name ^ " requires an Array")
          else (sort,sort)
    fun collection_element name constructor value =
      case sort_of value of
        Sort (head,[element]) => if head = constructor then element
          else if cvc5_collections () then sort_error (name ^ " has wrong collection sort")
          else element
      | Sort ("Array",[domain,_]) =>
          if cvc5_collections () then sort_error (name ^ " has wrong collection sort")
          else domain
      | sort =>
          if cvc5_collections () then sort_error (name ^ " has wrong collection sort")
          else sort
    (* These operators are overloaded by SMT-LIB. Check their actual
       operands at each occurrence, including generated definitions. *)
    fun sexpr name args =
      let
        fun same first rest =
          List.app (fn arg => require ("incompatible " ^ name ^ " operands")
            (sort_of first) (sort_of arg)) rest
        fun member constructor range element collection =
          (require "incompatible collection index sort"
             (collection_element name constructor collection) (sort_of element);
           range)
        fun collection constructor first rest =
          (ignore (collection_element name constructor first);
           same first rest; sort_of first)
        val result =
          case (name,args) of
            ("ite",[condition,yes,no]) =>
              (require "non-Boolean ite condition" bool_sort (sort_of condition);
               same yes [no]; sort_of yes)
          | ("=" ,first :: rest) => (same first rest; bool_sort)
          | ("distinct",first :: rest) => (same first rest; bool_sort)
          | ("select",[array,index]) =>
              let val (domain,range) = array_parts name array
              in require "incompatible array index sort" domain (sort_of index);
                 range end
          | ("store",[array,index,value]) =>
              let val (domain,range) = array_parts name array
              in require "incompatible array index sort" domain (sort_of index);
                 require "incompatible array value sort" range (sort_of value);
                 sort_of array end
          | ("set.member",[element,set]) => member "Set" bool_sort element set
          | ("bag.member",[element,bag]) => member "Bag" bool_sort element bag
          | ("bag.count",[element,bag]) => member "Bag" int_sort element bag
          | ("bag",[element,count]) =>
              (require "incompatible bag count sort" int_sort (sort_of count);
               Sort ("Bag",[sort_of element]))
          | ("set.singleton",[element]) => Sort ("Set",[sort_of element])
          | ("set.insert",[element,set]) =>
              member "Set" (sort_of set) element set
          | ("set.card",[set]) => (ignore (collection "Set" set []); int_sort)
          | ("bag.card",[bag]) => (ignore (collection "Bag" bag []); int_sort)
          | ("set.subset",[left,right]) =>
              (ignore (collection "Set" left [right]); bool_sort)
          | ("bag.subbag",[left,right]) =>
              (ignore (collection "Bag" left [right]); bool_sort)
          | (_,first :: rest) =>
              if List.exists (fn opn => opn = name)
                   ["set.union","set.inter","set.minus","set.complement"] then
                collection "Set" first rest
              else if List.exists (fn opn => opn = name)
                   ["bag.union_disjoint","bag.difference_subtract",
                    "bag.union_max","bag.inter_min"] then
                collection "Bag" first rest
              else if List.exists (fn opn => opn = name)
                  ["not","and","or","=>","xor"] then
                (match_args (List.map (fn _ => bool_sort) args) args; bool_sort)
              else if name = "<" orelse name = "<=" then
                (match_args (List.map (fn _ => int_sort) args) args; bool_sort)
              else if name = "+" orelse name = "-" then
                (match_args (List.map (fn _ => int_sort) args) args; int_sort)
              else if name = "subset" then bool_sort
              else if List.exists (fn opn => opn = name)
                  ["union","intersection","setminus","complement"] then sort_of first
              else sort_error ("missing sort for " ^ name)
          | _ => sort_error ("missing sort for " ^ name)
      in rendered result name args end
    fun explicit_apply function argument =
      case regime of
        HigherOrder Standard27 =>
          rendered (apply_sort (sort_of function) [argument])
            (case apply_operator of ApplyUnderscore => "_" | ApplyAt => "@")
            [function, argument]
      | _ => sexpr "select" [function, argument]
    (* The lexical binding uses the very sort printed in its declaration. *)
    fun create_bound_name (bounds, (v, sort)) =
      (let val (name,_) = Redblackmap.find (bounds, v)
       in (Redblackmap.insert (bounds,v,(name,sort)),name) end)
      handle Redblackmap.NotFound =>
        let val name = bv_prefix ^ Int.toString (Redblackmap.numItems bounds)
        in (Redblackmap.insert (bounds, v, (name,sort)), name) end
    fun static_result (dict, _) tm =
      checked_sort (smt_sort_of_type regime dict (Term.type_of tm))
      handle Redblackmap.NotFound =>
        if cvc5_collections () then sort_error "expected sort is undeclared"
        else raise Redblackmap.NotFound
    fun check_static_arguments acc terms arguments =
      if cvc5_collections () then
        match_args (List.map (static_result acc) terms) arguments
      else ()
    fun builtin_expression acc name args =
      if List.exists (fn opn => opn = name) ["=","ite","distinct"] then
        sexpr name args
      else
        rendered
          (if same_const (Lib.fst (boolSyntax.strip_comb tm)) intSyntax.Num_tm
           then int_sort else static_result acc tm) name args
    (* A num term is emitted either as its Int value or in the opaque sort of
       num. Where one ill-sorted operator would join both, wrap the Int value
       n as (Num n); a well-sorted query is never touched. *)
    fun opaque_number (tydict,tmdict) =
      let val key = (intSyntax.Num_tm,1) in
        case Redblackmap.peek (tmdict,key) of
          SOME name => ((tydict,tmdict),([],name))
        | NONE =>
          let
            val (tydict,(typedecls,sort)) =
              metadata_translate_type regime (tydict,numSyntax.num)
            val sorts = (["Int"],sort)
            val name = tm_prefix ^ Int.toString (Redblackmap.numItems tmdict)
            val _ = record_emitted_term_sorts key sorts
          in ((tydict,Redblackmap.insert (tmdict,key,(name,sorts))),
              (typedecls @ [output_term_declaration regime name ["Int"] sort],
               (name,sorts))) end
      end
    fun opaque_num_sort (tydict,_) =
      if z3_numbers andalso not (cvc5_collections ())
      then Option.map checked_sort (Redblackmap.peek (tydict,numSyntax.num))
      else NONE
    fun is_number term =
      Type.compare (Term.type_of term,numSyntax.num) = EQUAL
    fun reconcile_argument (acc,(wanted,(term,name))) =
      let fun unchanged () = (acc,([],name)) in
      case opaque_num_sort acc of
        NONE => unchanged ()
      | SOME opaque =>
          if wanted = opaque andalso sort_of name = int_sort andalso
             is_number term then
            let val (acc,(decls,function)) = opaque_number acc
            in (acc,(decls,ranked (symbol function) (#1 function) [name])) end
          else
            case (wanted,sort_of name) of
              (Sort ("Array",[domain,range]), Sort ("Array",[actual,old])) =>
                if domain = actual andalso range = int_sort andalso
                   old = opaque andalso Term.is_abs term andalso
                   is_marked_bag_term term then
                  let val (v,body) = dest_abs term in
                    if is_marked_raw_number body andalso
                       Term.is_comb body andalso
                       same_const (Term.rator body) intSyntax.Num_tm then
                      translate (acc,(bounds,
                        Term.mk_abs (v,intSyntax.mk_absval (Term.rand body))))
                    else unchanged ()
                  end
                else unchanged ()
            | _ => unchanged ()
      end
    fun reconcile_arguments acc wanted terms names =
      let
        val (acc,parts) = Lib.foldl_map reconcile_argument
          (acc,ListPair.zip (wanted,ListPair.zip (terms,names)))
        val (declss,names) = Lib.split parts
      in (acc,(List.concat declss,names)) end
    fun join_numbers acc terms names =
      case opaque_num_sort acc of
        NONE => (acc,([],names))
      | SOME opaque =>
          let
            val mixed = ListPair.exists (fn (t,n) =>
              is_number t andalso sort_of n = opaque) (terms,names)
            fun target (term,name) = case sort_of name of
                Sort ("Array",[domain,range]) =>
                  if range = opaque andalso List.exists (fn peer =>
                    sort_of peer = Sort ("Array",[domain,int_sort])) names
                  then Sort ("Array",[domain,int_sort]) else sort_of name
              | sort => if mixed andalso is_number term then opaque else sort
          in reconcile_arguments acc
            (ListPair.map target (terms,names)) terms names end
    fun argument_numbers acc domains terms names =
      if z3_numbers andalso not (cvc5_collections ())
      then reconcile_arguments acc (List.map checked_sort domains) terms names
      else (acc,([],names))
    (* Only a collection's actual array domain determines its index sort. *)
    fun index_numbers acc element_first terms names =
      case (terms,names) of
        ([a,b],[left,right]) =>
          let
            val (element,name,collection) =
              if element_first then (a,left,right) else (b,right,left)
          in
            case sort_of collection of
              Sort ("Array",[domain,_]) =>
                if is_number element then
                  let
                    val (acc,(decls,index)) =
                      reconcile_argument (acc,(domain,(element,name)))
                  in (acc,(decls,if element_first then [index,right]
                                 else [left,index])) end
                else (acc,([],names))
            | _ => (acc,([],names))
          end
      | _ => (acc,([],names))
    fun bag_operand_sort name =
      case sort_of name of
        Sort ("Array",[domain,_]) => Sort ("Array",[domain,int_sort])
      | sort => sort
    fun builtin_symbol (rator, original_rands) =
      let
        val _ = expected (fn () => guard_builtin tm rator)
        val (name, rands) = encode_builtin (rator, original_rands)
        val (acc, declnames) = Lib.foldl_map
          (fn (a, t) =>
            translate (a, (bounds, t)))
          (acc, rands)
        val (declss, names) = Lib.split declnames
        val _ = if List.exists (fn opn => opn = name) ["=","ite","distinct"]
                then ()
                else check_static_arguments acc rands names
        val (acc,(numdecls,names)) =
          if List.exists (fn opn => opn = name) ["=","ite","distinct"]
          then join_numbers acc rands names else (acc,([],names))
        val expression = builtin_expression acc name names
      in
        (acc, (List.concat declss @ numdecls, expression))
      end
    fun empty_sequence sort =
      typed sort (output_text ("(as seq.empty " ^ emitted_sort_text sort ^ ")"))

    (* NIL has no element from which to learn a collection encoding. *)
    fun translate_sequence_pair translate_arg (left, right) =
      let
        fun ordinary () = Lib.foldl_map translate_arg (acc, [left, right])
        fun with_empty (empty, peer, empty_first) =
          if not (is_native_sequence_type (Term.type_of empty)) then
            ordinary ()
          else let
            val (acc, peer_output as (_, expression)) =
              translate_arg (acc, peer)
            val (acc, empty_output) =
              case sort_of expression of
                sort as Sort ("Seq", [_]) => (acc, ([], empty_sequence sort))
              | _ => translate_arg (acc, empty)
          in
            (acc, if empty_first then [empty_output, peer_output]
                  else [peer_output, empty_output])
          end
      in
        if cvc5_collections () andalso !(current_native_sequence_emission ())
        then
          case (listSyntax.is_nil left, listSyntax.is_nil right) of
            (true, false) => with_empty (left, right, true)
          | (false, true) => with_empty (right, left, false)
          | _ => ordinary ()
        else ordinary ()
      end

    (* Equality is a fully ranked Core operator at every HOL instantiation.
       Once its exact head and arity have been admitted, an operand failure
       must escape: falling through would eventually invent a function for
       polymorphic equality itself, and can obscure the actual unsupported
       operand (notably a residual function over a native datatype). *)
    fun builtin_equality (rator, rands) =
            let
              val (left,right) =
                expected (fn () => equality_operands rator rands)
              fun translate_argument (a, argument) =
                translate
                  (a, (bounds, argument))
                handle DispatchFailure e =>
                  raise NestedTranslation e
              val (acc, declnames) =
                translate_sequence_pair translate_argument (left, right)
              val (declss, names) = Lib.split declnames
              val (acc,(numdecls,names)) = join_numbers acc [left,right] names
            in
              (acc, (List.concat declss @ numdecls, sexpr "=" names))
            end
    fun set_sort tydict set =
      let
        val element_ty = set_element_type set
        val (tydict, (decls, element_sort)) =
          metadata_translate_type regime (tydict, element_ty)
      in
        (tydict, (decls, "(Set " ^ element_sort ^ ")"))
      end
    fun set_array_sort tydict set =
      let
        val element_ty = set_element_type set
        val (tydict, (decls, element_sort)) =
          metadata_translate_type regime (tydict, element_ty)
      in
        (tydict, (decls, "(Array " ^ element_sort ^ " Bool)"))
      end
    fun selected_set_sort tydict set =
      case !(current_set_backend ()) of
        CVC5ArraySet => set_array_sort tydict set
      | _ => set_sort tydict set
    fun set_constant tydict set value =
      let
        val element_ty = set_element_type set
        val (tydict, (decls, element_sort)) =
          metadata_translate_type regime (tydict, element_ty)
        val sort = "(Set " ^ element_sort ^ ")"
        val text =
          case !(current_set_backend ()) of
            Z3Set => "((as const " ^ sort ^ ") " ^ value ^ ")"
          | CVC5NativeSet =>
              "(as set." ^ (if value = "true" then "universe" else "empty") ^
              " " ^ sort ^ ")"
          | CVC5ArraySet => "((as const (Array " ^ element_sort ^
              " Bool)) " ^ value ^ ")"
        val actual_sort =
          if !(current_set_backend ()) = CVC5NativeSet then sort
          else "(Array " ^ element_sort ^ " Bool)"
      in
        (tydict, (decls, atom actual_sort text))
      end
    fun bag_sort tydict bag =
      let
        val element_ty = bag_element_type bag
        val (tydict, (decls, element_sort)) =
          metadata_translate_type regime (tydict, element_ty)
      in
        (tydict, (decls, "(Bag " ^ element_sort ^ ")"))
      end
    fun bag_array_sort tydict bag =
      let
        val element_ty = bag_element_type bag
        val (tydict, (decls, element_sort)) =
          metadata_translate_type regime (tydict, element_ty)
      in
        (tydict, (decls, "(Array " ^ element_sort ^ " Int)"))
      end
    fun selected_bag_sort tydict bag =
      case !(current_bag_backend ()) of
        CVC5NativeBag => bag_sort tydict bag
      | _ => bag_array_sort tydict bag
    fun bound_variable_sort tydict var =
      if is_marked_set_term var then
        selected_set_sort tydict var
      else if is_marked_bag_term var then
        selected_bag_sort tydict var
      else
        metadata_translate_type regime (tydict, Term.type_of var)
    (* Emit [(head ((v0 T0) ...) body)].  [nest_errors] re-raises a body
       failure as NestedTranslation, which stops an enclosing
       [handle Feedback.HOL_ERR _] fallback from swallowing it silently. *)
    fun emit_binder {head, nest_errors} (acc as (tydict, tmdict)) vars body =
      let
        fun variable_type (tydict, var) = bound_variable_sort tydict var
        val (tydict, vardecltys) =
          Lib.foldl_map variable_type (tydict, vars)
        val (vardeclss, vartys) = Lib.split vardecltys
        val (binder_bounds, smtvars) =
          Lib.foldl_map create_bound_name (bounds, ListPair.zipEq (vars,vartys))
        val binders = ListPair.mapEq
          (fn (smtvar, ty) => "(" ^ smtvar ^ " " ^ ty ^ ")")
          (smtvars, vartys)
        val (acc, (bodydecls, bodyname)) =
          translate
            ((tydict, tmdict), (binder_bounds, body))
          handle DispatchFailure e =>
            if nest_errors then raise NestedTranslation e
            else raise DispatchFailure e
        val sort = if head = "lambda" then
            if regime = HigherOrder Standard27 then
              arrow_sort (List.map checked_sort vartys) (sort_of bodyname)
            else List.foldr (fn (domain, range) => Sort ("Array",[domain,range]))
              (sort_of bodyname) (List.map checked_sort vartys)
          else (require "non-Boolean quantifier body" bool_sort (sort_of bodyname);
                bool_sort)
        val _ = validate_emitted_sort sort
      in
        (acc, (List.concat vardeclss @ bodydecls,
          typed sort (output_concat
            [output_text ("(" ^ head ^ " (" ^
               String.concatWith " " binders ^ ") "),
             document bodyname, output_text ")"])))
      end
    fun fallback_dependencies expression =
      let
        val free_vars = Term.free_vars expression
      in
        List.filter
          (fn (var, _) => List.exists (Term.aconv var) free_vars)
          (Redblackmap.listItems bounds)
      end
    (* Captured values may contain signed bag arrays inside sequences. *)
    fun contains_count_array (Sort ("Array", [_, Sort ("Int", [])])) = true
      | contains_count_array (Sort (_, args)) =
          List.exists contains_count_array args
    fun signed_bag_dependency (var, (_, sort)) =
      is_marked_bag_term var orelse
      (type_contains bagSyntax.is_bag_ty (Term.type_of var) andalso
       contains_count_array (checked_sort sort))
    fun fallback_application (name,sorts) dependencies =
      ranked (symbol (name,sorts)) name
        (List.map (fn (_, (name,sort)) => atom sort name) dependencies)
    (* [definition] gives the defining body for a binder; with NONE the
       symbol stays uninterpreted. *)
    fun fallback_array_definition prefix range_sort element_type
        acc expression definition =
      let
        val dependencies = fallback_dependencies expression
        val dependency_vars = List.map Lib.fst dependencies
        val cache_key =
          (list_mk_abs (dependency_vars, expression), length dependency_vars)
      in
        case Redblackmap.peek (Lib.snd acc, cache_key) of
          SOME name =>
            (acc, ([], fallback_application name dependencies))
        | NONE =>
          let
            val (tydict, (typedecls, element_sort)) =
              metadata_translate_type regime (Lib.fst acc, element_type)
            val tmdict = Lib.snd acc
            val name = prefix ^ Int.toString (Redblackmap.numItems tmdict)
            val binder = prefix ^ "_x" ^
              Int.toString (Redblackmap.numItems tmdict + 1)
            val (tydict, dependency_declsorts) =
              Lib.foldl_map
                (fn (dict, (_, (dependency_name,sort))) =>
                  (dict, (([], "(" ^ dependency_name ^ " " ^
                    sort ^ ")"), sort)))
                (tydict, dependencies)
            val (dependency_data, dependency_sorts) =
              Lib.split dependency_declsorts
            val (dependency_typedecls, dependency_decls) =
              Lib.split dependency_data
            val array_sort = "(Array " ^ element_sort ^ " " ^
              range_sort ^ ")"
            val _ = checked_sort array_sort
            val sorts = (dependency_sorts, array_sort)
            val tmdict = Redblackmap.insert (tmdict, cache_key, (name,sorts))
            val _ = record_emitted_term_sorts cache_key sorts
            val declaration =
              if List.null dependency_sorts then
                "(declare-const " ^ name ^ " " ^ array_sort ^ ")\n"
              else
                "(declare-fun " ^ name ^ " (" ^
                String.concatWith " " dependency_sorts ^ ") " ^
                array_sort ^ ")\n"
            val application = fallback_application (name,sorts) dependencies
            val quantified_decls = dependency_decls @
              ["(" ^ binder ^ " " ^ element_sort ^ ")"]
            val definitions =
              case definition of
                NONE => []
              | SOME body =>
                  let
                    val rhs = body (atom element_sort binder)
                    val _ = require "incompatible array definition sort"
                      (checked_sort range_sort) (sort_of rhs)
                    (* Dependencies may contain signed Int arrays. Derive
                       the replay lambda from the same RHS. *)
                    val _ = if !(current_bag_backend ()) = CVC5ArrayBag andalso
                               List.exists signed_bag_dependency dependencies
                    then
                        record_array_definition
                          {name=name, arity=List.length dependencies,
                           binders=quantified_decls,
                           sorts=(dependency_sorts, array_sort),
                           body=document rhs}
                      else ()
                  in
                    [output_concat
                      [output_text "(assert ",
                       output_generated_forall quantified_decls
                         (output_concat
                           [output_text "(= (select ", document application,
                            output_text (" " ^ binder ^ ") "),
                            document rhs, output_text ")"]),
                       output_text ")\n"]]
                  end
          in
            ((tydict, tmdict),
             (typedecls @ List.concat dependency_typedecls @
                output_text declaration :: definitions,
              application))
          end
      end
    (* cvc5's non-finite bridge deliberately stays in the ordinary array
       model.  Pointwise set operations are named arrays constrained by a
       quantified definition, rather than cvc5's finite set operators. *)
    fun fallback_set_definition acc set args body =
      fallback_array_definition "set" "Bool" (set_element_type set)
        acc set (SOME (fn binder => body binder args))
    fun native_sequence_builtin (rator, rands) =
      let
        fun translate_args_from start args =
          let
            val (acc, declnames) = Lib.foldl_map
              (fn (a, arg) =>
                translate (a, (bounds, arg)))
              (start, args)
            val (declss, names) = Lib.split declnames
          in
            (acc, (List.concat declss, names))
          end
        fun translate_args args = translate_args_from acc args
        fun translate_concat [left, right] =
              let
                val (acc, operands) = translate_sequence_pair
                  (fn (a, arg) => translate (a, (bounds, arg))) (left, right)
                val (decls, names) = Lib.split operands
              in (acc, (List.concat decls, names)) end
          | translate_concat args = translate_args args
        (* A function-valued fold callback must keep its own binders
           separate from the accumulator it returns, so the two callback
           arguments cannot be left to the single-binder lowering.  Unlike
           the two lambda sites, this one leaves a body failure as a plain
           HOL_ERR, so the enclosing fallback chain still gets to try the
           uninterpreted lowering. *)
        fun translate_fold_function function =
          case Term.strip_abs function of
            (element :: accumulator :: rest, body) =>
              emit_binder {head = "lambda", nest_errors = false} acc
                [element, accumulator] (list_mk_abs (rest, body))
          | _ =>
              translate (acc, (bounds, function))
        fun shared_sequence name names =
          case names of
            first :: _ =>
              let
                val element = collection_element name "Seq" first
                val seq = sort_of first
                fun emit domains range =
                  (match_args domains names; rendered range name names)
              in
                case name of
                  "seq.++" => emit [seq,seq] seq
                | "seq.len" => emit [seq] int_sort
                | "seq.rev" => emit [seq] seq
                | "seq.prefixof" => emit [seq,seq] bool_sort
                | "seq.suffixof" => emit [seq,seq] bool_sort
                | "seq.contains" => emit [seq,seq] bool_sort
                | "seq.nth" => emit [seq,int_sort] element
                | "seq.at" => emit [seq,int_sort] seq
                | "seq.extract" => emit [seq,int_sort,int_sort] seq
                | "seq.indexof" => emit [seq,seq,int_sort] int_sort
                | "seq.replace" => emit [seq,seq,seq] seq
                | "seq.replace_all" => emit [seq,seq,seq] seq
                | "seq.update" => emit [seq,int_sort,seq] seq
                | _ => sort_error ("unsupported sequence operator " ^ name)
              end
          | [] => sort_error "missing sequence operand"
        (* Z3 sequence operators can return sorts (such as the Unicode
           element of String) which have no standalone HOL type declaration. *)
        fun z3_sequence name names =
          let
            fun result sort = rendered sort name names
            fun callback_range (Sort ("Array",[_,range])) = range
              | callback_range (Sort ("->",[_,range])) = range
              | callback_range sort = sort
          in
            case (name,names) of
              ("seq.nth",first :: _) =>
                if sort_of first = Sort ("String",[]) then
                  result (Sort ("Unicode",[]))
                else shared_sequence name names
            | ("seq.map",function :: _) =>
                result (Sort ("Seq",[callback_range (sort_of function)]))
            | ("seq.mapi",function :: _) =>
                result (Sort ("Seq",[callback_range (callback_range
                  (sort_of function))]))
            | ("seq.foldl",_ :: initial :: _) => result (sort_of initial)
            | ("seq.foldli",_ :: _ :: initial :: _) => result (sort_of initial)
            | ("seq.last_indexof",_) => result int_sort
            | ("seq.to.re",first :: _) => result (Sort ("RegEx",[sort_of first]))
            | ("seq.in.re",_) => result bool_sort
            | ("str.replace_all",first :: _) => result (sort_of first)
            | ("str.replace_re",first :: _) => result (sort_of first)
            | ("str.replace_re_all",first :: _) => result (sort_of first)
            | _ => shared_sequence name names
          end
        fun emit name args =
          let
            val (acc, (decls, names)) =
              if name = "seq.++" then translate_concat args
              else translate_args args
            val result = if cvc5_collections () then
                shared_sequence name names
              else z3_sequence name names
          in (acc, (decls, result)) end
        fun emit_nth args =
          (case args of
             [sequence, index] => emit "seq.nth" [sequence, index]
           | sequence :: index :: rest =>
               let
                 val (acc, (decls, prefix)) = emit "seq.nth" [sequence, index]
                 val element_type = sequence_element_type sequence
                 fun apply (argument, (acc, decls, function, function_type)) =
                   let
                     val (_, result_type) = metadata_dom_rng function_type
                     val (acc, (arg_decls, arg)) =
                       translate (acc, (bounds, argument))
                     val (acc,(numdecls,arg)) =
                       case sort_of function of
                         Sort ("Array",[domain,_]) =>
                           reconcile_argument (acc,(domain,(argument,arg)))
                       | _ => (acc,([],arg))
                     val applied =
                       case sort_of function of
                         Sort ("Array", [domain, range]) =>
                           (reject_collection_index argument;
                            if domain <> sort_of arg then
                              sort_error "incompatible array index sort"
                            else ();
                            if cvc_array_bags andalso range = int_sort andalso
                               Type.compare (result_type, numSyntax.num) = EQUAL
                            then reject_bag_count CVC5ArrayBag else ();
                            rendered range "select" [function, arg])
                       | Sort ("->", _) =>
                           if regime = HigherOrder Standard27 then
                             explicit_apply function arg
                           else sort_error "application of non-function sort"
                       | _ => sort_error "application of non-function sort"
                   in (acc, (arg_decls @ numdecls) :: decls, applied, result_type) end
                 val (acc, decls, result, _) =
                   List.foldl apply (acc, [decls], prefix, element_type) rest
               in (acc, (List.concat (List.rev decls), result)) end
           | _ => sort_error "incompatible application arity")
          handle DispatchFailure e => raise NestedTranslation e
        (* Z3's indexed operators expect a multi-domain array. HOL callbacks
           can be curried values, so eta-expand whichever arguments do not
           already have an explicit binder. *)
        fun emit_indexed name arity args =
          case args of
            function :: rest =>
              let
                fun collect 0 vars body = (List.rev vars, body)
                  | collect n vars body =
                      (case Term.strip_abs body of
                         (v :: vs, body) =>
                           collect (n - 1) (v :: vars)
                             (list_mk_abs (vs, body))
                       | _ =>
                           let
                             val v = Term.genvar
                               (#1 (metadata_dom_rng (Term.type_of body)))
                           in collect (n - 1) (v :: vars)
                             (list_mk_comb (body, [v])) end)
                val (vars, body) = collect arity [] function
                val (acc, (function_decls, function_name)) =
                  emit_binder {head = "lambda", nest_errors = false} acc
                    vars body
                val (acc, (rest_decls, rest_names)) =
                  translate_args_from acc rest
              in
                (acc, (function_decls @ rest_decls,
                  (if cvc5_collections () then
                    rendered (static_result acc tm) name (function_name :: rest_names)
                  else z3_sequence name (function_name :: rest_names))))
              end
          | [] => raise ERR "native_sequence_builtin" "missing callback"
        fun emit_foldl args =
          case args of
            function :: rest =>
              let
                val (acc, (function_decls, function_name)) =
                  translate_fold_function function
                val (acc, (rest_decls, rest_names)) =
                  translate_args_from acc rest
                val _ = check_static_arguments acc args (function_name :: rest_names)
              in
                (acc, (function_decls @ rest_decls,
                  (if cvc5_collections () then
                    rendered (static_result acc tm) "seq.foldl" (function_name :: rest_names)
                  else z3_sequence "seq.foldl" (function_name :: rest_names))))
              end
          | [] => raise ERR "native_sequence_builtin" "wrong FOLDL arity"
        fun emit_extract (sequence, index, size) =
          emit "seq.extract" [sequence, index, size]
        fun emit_at (sequence, index) = emit "seq.at" [sequence, index]
      in
        if same_const rator intSyntax.int_injection orelse
           same_const rator int_of_num_tm then
          (case rands of
             [length] =>
               let val (head, args) = boolSyntax.strip_comb length in
                 if same_const head seq_length_tm then emit
                   "seq.len" args
                 else raise ERR "native_sequence_builtin" "wrong length"
               end
           | _ => raise ERR "native_sequence_builtin" "wrong coercion")
        else
          (case Portable.total string_nth_shape tm of
             SOME (string, index) => emit "seq.nth" [string, index]
           | NONE =>
          (case Portable.total seq_extract_shape tm of
          SOME shape => emit_extract shape
        | NONE =>
          (case Portable.total seq_at_shape tm of
             SOME shape => emit_at shape
           | NONE =>
             if listSyntax.is_nil tm then
               let
                 val (tydict, (decls, element_sort)) =
                   metadata_translate_type regime
                     (Lib.fst acc, sequence_element_type tm)
                 val sort = checked_sort ("(Seq " ^ element_sort ^ ")")
               in
                 ((tydict, Lib.snd acc), (decls, empty_sequence sort))
               end
             else if same_const rator seq_append_tm then emit
               "seq.++" rands
             else if same_const rator seq_length_tm then emit
               "seq.len" rands
             else if same_const rator seq_cons_tm then
               (case rands of
                  [element, tail] =>
                    let
                      val (acc, (decls, element_name)) =
                        translate (acc, (bounds, element))
                      val seq = Sort ("Seq",[sort_of element_name])
                      val unit = rendered seq "seq.unit" [element_name]
                    in
                      if listSyntax.is_nil tail andalso cvc5_collections ()
                      then
                        (acc, (decls, unit))
                      else
                        let
                          val (acc, (tail_decls, tail_name)) =
                            translate (acc, (bounds, tail))
                          val _ = require "incompatible seq.cons tail sort"
                            seq (sort_of tail_name)
                          val result = if listSyntax.is_nil tail then unit
                            else rendered (sort_of tail_name) "seq.++"
                              [unit, tail_name]
                        in (acc, (decls @ tail_decls, result)) end
                    end
                | _ => raise ERR "native_sequence_builtin" "wrong cons arity")
             else if same_const rator seq_reverse_tm then emit
               "seq.rev" rands
             else if same_const rator seq_prefix_tm then
               emit "seq.prefixof" rands
             else if same_const rator seq_suffix_tm then
               (case rands of
                  [sequence, suffix] =>
                    emit "seq.suffixof" [suffix, sequence]
                | _ => raise ERR "native_sequence_builtin"
                    "wrong suffix arity")
             else if same_const rator seq_lupdate_tm then
               (case rands of [element, index, sequence] =>
                  emit "seq.update"
                    [sequence, mk_comb (int_of_num_tm, index),
                     mk_cons (element,
                       mk_nil (Term.type_of element))]
                | _ => raise ERR "native_sequence_builtin"
                    "wrong LUPDATE arity")
             else if same_const rator seq_map_tm then emit "seq.map"
               rands
             else if same_const rator seq_foldl_tm then emit_foldl
               rands
             else if same_const rator smt_seq_mapi_tm then
               emit_indexed "seq.mapi" 2 rands
             else if same_const rator smt_seq_foldli_tm then
               emit_indexed "seq.foldli" 3 rands
             else if same_const rator seq_contains_tm then
               emit "seq.contains" rands
             else if same_const rator smt_seq_nth_tm then emit_nth
               rands
             else if same_const rator smt_seq_extract_tm then
               emit "seq.extract" rands
             else if same_const rator smt_seq_at_tm then emit
               "seq.at" rands
             else if same_const rator smt_seq_indexof_tm then
               emit "seq.indexof" rands
             else if same_const rator smt_seq_replace_tm then
               emit "seq.replace" rands
             else if same_const rator smt_seq_replace_all_tm then
               emit "seq.replace_all" rands
             else if same_const rator smt_seq_update_tm then
               emit "seq.update" rands
             else case List.find (same_const rator o #1)
                         z3_sequence_operators of
               SOME (_, name) => emit name rands
             | NONE => raise ERR "native_sequence_builtin"
                 "unsupported native sequence term")))
      end
    fun native_set_builtin (rator, rands) =
      if same_const rator intSyntax.int_injection orelse
         same_const rator int_of_num_tm then
        (case rands of [card] =>
           let
             val set = dest_set_card card
             val (acc, (decls, name)) =
               translate (acc, (bounds, set))
           in
             case !(current_set_backend ()) of
               CVC5NativeSet => (acc, (decls, sexpr "set.card" [name]))
             | Z3Set => raise ERR "native_set_builtin"
                 "set.card is unavailable for solver Z3"
             | CVC5ArraySet => raise ERR "native_set_builtin"
                 "set.card requires a finiteness-entailing cvc5 goal"
           end
         | _ => raise ERR "native_set_builtin" "wrong card arity")
      else
      let
        val _ =
          case rands of
            [first, second] =>
              if same_const rator pred_setSyntax.in_tm orelse
                 same_const rator pred_setSyntax.insert_tm then
                reject_collection_index first
              else if same_const rator pred_setSyntax.delete_tm then
                reject_collection_index second
              else ()
          | _ => ()
        val (acc, declnames) = Lib.foldl_map
          (fn (a, t) => translate (a, (bounds, t)))
          (acc, rands)
        val (declss, names) = Lib.split declnames
        val (acc,(numdecls,names)) =
          if same_const rator pred_setSyntax.in_tm orelse
             same_const rator pred_setSyntax.insert_tm then
            index_numbers acc true rands names
          else if same_const rator pred_setSyntax.delete_tm then
            index_numbers acc false rands names
          else (acc,([],names))
        val decls = List.concat declss @ numdecls
        fun binary z3 cvc5 fallback =
          case names of [left, right] =>
            (case !(current_set_backend ()) of
               Z3Set => (acc, (decls, sexpr z3 [left, right]))
             | CVC5NativeSet => (acc, (decls, sexpr cvc5 [left, right]))
             | CVC5ArraySet =>
                 let
                   fun body x [l, r] = fallback x l r
                     | body _ _ = raise ERR "native_set_builtin" "arity"
                   val (acc, (defs, name)) =
                     fallback_set_definition acc tm names body
                 in (acc, (decls @ defs, name)) end)
          | _ => raise ERR "native_set_builtin" "wrong binary set arity"
        fun unary z3 cvc5 =
          case names of [set] =>
            (case !(current_set_backend ()) of
               Z3Set => (acc, (decls, sexpr z3 [set]))
             | CVC5NativeSet => (acc, (decls, sexpr cvc5 [set]))
             | CVC5ArraySet =>
                 let
                   fun body x [s] = sexpr "not" [sexpr "select" [s, x]]
                     | body _ _ = raise ERR "native_set_builtin" "arity"
                   val (acc, (defs, name)) =
                     fallback_set_definition acc tm names body
                 in (acc, (decls @ defs, name)) end)
          | _ => raise ERR "native_set_builtin" "wrong unary set arity"
      in
        if same_const rator pred_setSyntax.in_tm then
          (case names of [element, set] =>
             (acc, (decls,
               case !(current_set_backend ()) of
                 CVC5NativeSet => sexpr "set.member" [element, set]
               | _ => sexpr "select" [set, element]))
           | _ => raise ERR "native_set_builtin" "wrong membership arity")
        else if same_const rator pred_setSyntax.insert_tm then
          (case (rands, names) of
             ([element, set], [element_name, set_name]) =>
               let
                 val singleton = pred_setSyntax.is_empty set
                 val text =
                   case !(current_set_backend ()) of
                     Z3Set => sexpr "store" [set_name, element_name,
                       atom "Bool" "true"]
                   | CVC5NativeSet =>
                       if singleton then sexpr "set.singleton" [element_name]
                       else sexpr "set.insert" [element_name, set_name]
                   | CVC5ArraySet =>
                       sexpr "store" [set_name, element_name, atom "Bool" "true"]
               in (acc, (decls, text)) end
           | _ => raise ERR "native_set_builtin" "wrong insert arity")
        else if same_const rator pred_setSyntax.delete_tm then
          (case names of [set, element] =>
             (case !(current_set_backend ()) of
                CVC5NativeSet => (acc, (decls,
                  sexpr "set.minus" [set, sexpr "set.singleton" [element]]))
              | _ => (acc, (decls, sexpr "store" [set, element, atom "Bool" "false"])))
           | _ => raise ERR "native_set_builtin" "wrong delete arity")
        else if same_const rator pred_setSyntax.union_tm then
          binary "union" "set.union"
            (fn x => fn left => fn right =>
              sexpr "or" [sexpr "select" [left, x], sexpr "select" [right, x]])
        else if same_const rator pred_setSyntax.inter_tm then
          binary "intersection" "set.inter"
            (fn x => fn left => fn right =>
              sexpr "and" [sexpr "select" [left, x], sexpr "select" [right,
                x]])
        else if same_const rator pred_setSyntax.diff_tm then
          binary "setminus" "set.minus"
            (fn x => fn left => fn right =>
              let
                val in_left = sexpr "select" [left, x]
                val in_right = sexpr "select" [right, x]
              in
                sexpr "and" [in_left, sexpr "not" [in_right]]
              end)
        else if same_const rator pred_setSyntax.compl_tm then
          unary "complement" "set.complement"
        else if same_const rator pred_setSyntax.subset_tm then
          (case names of [left, right] =>
             (case !(current_set_backend ()) of
                Z3Set => (acc, (decls, sexpr "subset" [left, right]))
              | CVC5NativeSet => (acc, (decls, sexpr "set.subset" [left,
                right]))
              | CVC5ArraySet =>
                  let
                    val element_ty = set_element_type (List.hd rands)
                    val (tydict, (typedecls, element_sort)) =
                      metadata_translate_type regime (Lib.fst acc, element_ty)
                    val tmdict = Lib.snd acc
                    val binder = "set_x" ^ Int.toString
                      (Redblackmap.numItems tmdict)
                  in
                    ((tydict, tmdict), (decls @ typedecls,
                      let val x = atom element_sort binder
                      in typed bool_sort (output_generated_forall
                        ["(" ^ binder ^ " " ^ element_sort ^ ")"]
                        (document (sexpr "=>" [sexpr "select" [left,x],
                          sexpr "select" [right,x]]))) end))
                  end)
           | _ => raise ERR "native_set_builtin" "wrong subset arity")
        else if pred_setSyntax.is_empty tm then
          let val (tydict, (constant_decls, text)) =
            set_constant (Lib.fst acc) tm "false"
          in ((tydict, Lib.snd acc), (constant_decls, text)) end
        else if pred_setSyntax.is_univ tm then
          let val (tydict, (constant_decls, text)) =
            set_constant (Lib.fst acc) tm "true"
          in ((tydict, Lib.snd acc), (constant_decls, text)) end
        else
          raise ERR "native_set_builtin" "unsupported native set term"
      end
    fun bag_constant tydict bag =
      let
        val element_ty = bag_element_type bag
        val (tydict, (decls, element_sort)) =
          metadata_translate_type regime (tydict, element_ty)
        val text =
          case !(current_bag_backend ()) of
            CVC5NativeBag => "(as bag.empty (Bag " ^ element_sort ^ "))"
          | _ => "((as const (Array " ^ element_sort ^ " Int)) 0)"
        val sort = if !(current_bag_backend ()) = CVC5NativeBag then
            "(Bag " ^ element_sort ^ ")"
          else "(Array " ^ element_sort ^ " Int)"
      in
        (tydict, (decls, atom sort text))
      end
    fun translate_parsed_bag_literal acc =
      let
        val (element, count) = dest_parsed_bag_literal tm
        val _ = reject_collection_index element
        val (acc, (element_decls, element_name)) =
          translate (acc, (bounds, element))
        val (acc, (count_decls, count_name)) =
          translate (acc, (bounds, count))
        val (tydict, (type_decls, element_sort)) =
          metadata_translate_type regime (Lib.fst acc, Term.type_of element)
        val acc = (tydict,Lib.snd acc)
        val (acc,(numdecls,element_name)) =
          if is_number element then
            reconcile_argument (acc,(checked_sort element_sort,
              (element,element_name)))
          else (acc,([],element_name))
        val _ = require "incompatible bag literal element sort"
          (checked_sort element_sort) (sort_of element_name)
        val text =
          case !(current_bag_backend ()) of
            CVC5NativeBag => sexpr "bag" [element_name, count_name]
          | _ =>
              let
                val array_count =
                  sexpr "ite"
                    [sexpr "<=" [atom "Int" "0", count_name],
                     count_name, atom "Int" "0"]
              in
                sexpr "store"
                  [atom ("(Array " ^ element_sort ^ " Int)")
                    ("((as const (Array " ^ element_sort ^ " Int)) 0)"),
                   element_name, array_count]
              end
      in
        (acc, (element_decls @ count_decls @ type_decls @ numdecls, text))
      end
    fun fallback_bag_definition acc bag args body =
      fallback_array_definition "bag" "Int" (bag_element_type bag)
        acc bag (SOME (fn binder => body binder args))
    val native_bag_count_application = fn head => fn args =>
      expected (fn () => native_bag_count_application head args)
    fun z3_bag_domain bag =
      case sort_of bag of
        Sort ("Array",[domain,range]) =>
          if range = int_sort then domain
          else sort_error "Z3 bag requires an Int count range"
      | _ => sort_error "Z3 bag requires an Array sort"
    fun check_z3_bag_index bag index =
      if z3_numbers andalso z3_bag_domain bag <> sort_of index then
        sort_error "incompatible Z3 bag index sort"
      else ()
    fun bag_count_expression bag element =
      let
        val count = case !(current_bag_backend ()) of
            CVC5NativeBag => sexpr "bag.count" [element,bag]
          | Z3ArrayBag =>
              (check_z3_bag_index bag element; sexpr "select" [bag,element])
          | CVC5ArrayBag => sexpr "select" [bag,element]
        val _ = require "incompatible bag count sort" int_sort (sort_of count)
      in count end
    fun emit_bag_count (bag,element) =
      let
        val _ = reject_collection_index element
        val (acc, (bag_decls, bag_name)) =
          translate (acc, (bounds, bag))
        val (acc, (element_decls, element_name)) =
          translate (acc, (bounds, element))
        val (acc,(bag_representation_decls,bag_name)) =
          reconcile_argument (acc,(bag_operand_sort bag_name,(bag,bag_name)))
        val (acc,(numdecls,element_name)) =
          case sort_of bag_name of
            Sort ("Array",[domain,_]) =>
              if is_number element then
                reconcile_argument (acc,(domain,(element,element_name)))
              else (acc,([],element_name))
          | _ => (acc,([],element_name))
      in
        (acc, (bag_decls @ element_decls @ bag_representation_decls @ numdecls,
          bag_count_expression bag_name element_name))
      end
    fun native_bag_builtin (rator, rands) =
      if same_const rator intSyntax.int_injection orelse
         same_const rator int_of_num_tm then
        (case rands of [card] =>
           (case native_bag_count_application
               (Lib.fst (boolSyntax.strip_comb card))
               (Lib.snd (boolSyntax.strip_comb card)) of
              SOME operands => emit_bag_count operands
            | NONE =>
                let
                  val bag = dest_bag_card card
                  val (acc, (decls, name)) =
                    translate (acc, (bounds, bag))
                in
                  case !(current_bag_backend ()) of
                    CVC5NativeBag => (acc, (decls, sexpr "bag.card" [name]))
                  | Z3ArrayBag => raise ERR "native_bag_builtin"
                      "bag.card is unavailable for solver Z3"
                  | CVC5ArrayBag => raise ERR "native_bag_builtin"
                      "bag.card requires a finiteness-entailing cvc5 goal"
                end)
         | _ => raise ERR "native_bag_builtin" "wrong card arity")
      else if same_const rator bagSyntax.BAG_CARD_tm then
        (case rands of [bag] =>
           let
             val (acc, (decls, name)) =
               translate (acc, (bounds, bag))
           in
             case !(current_bag_backend ()) of
               CVC5NativeBag => (acc, (decls, sexpr "bag.card" [name]))
             | Z3ArrayBag => raise ERR "native_bag_builtin"
                 "bag.card is unavailable for solver Z3"
             | CVC5ArrayBag => raise ERR "native_bag_builtin"
                 "bag.card requires a finiteness-entailing cvc5 goal"
           end
         | _ => raise ERR "native_bag_builtin" "wrong card arity")
      else
      let
        val _ =
          case rands of
            [element, _] =>
              if same_const rator bag_in_tm orelse
                 same_const rator bagSyntax.BAG_INSERT_tm then
                reject_collection_index element
              else ()
          | _ => ()
        fun translate_bag_arg (a, t) =
          translate (a, (bounds, t))
        val (acc, declnames) = Lib.foldl_map translate_bag_arg (acc, rands)
        val (declss, names) = Lib.split declnames
        val wanted =
          case names of
            [element,bag] =>
              if same_const rator bag_in_tm orelse
                 same_const rator bagSyntax.BAG_INSERT_tm then
                [sort_of element,bag_operand_sort bag]
              else List.map bag_operand_sort names
          | _ => List.map sort_of names
        val (acc,(bagdecls,names)) =
          reconcile_arguments acc wanted rands names
        val (acc,(numdecls,names)) =
          if same_const rator bag_in_tm orelse
             same_const rator bagSyntax.BAG_INSERT_tm then
            index_numbers acc true rands names
          else (acc,([],names))
        val decls = List.concat declss @ bagdecls @ numdecls
        fun fallback body =
          let
            val (acc, (defs, name)) =
              fallback_bag_definition acc tm names body
          in (acc, (decls @ defs, name)) end
        fun count_at x bag =
          if z3_numbers then bag_count_expression bag x
          else sexpr "select" [bag,x]
        fun binary native z3 operation =
          case names of
            [left, right] =>
              (case !(current_bag_backend ()) of
                 CVC5NativeBag => (acc, (decls, sexpr native [left, right]))
               | Z3ArrayBag =>
                   let
                     val _ = if z3_numbers andalso
                       z3_bag_domain left <> z3_bag_domain right then
                         sort_error "incompatible Z3 bag operand domains"
                       else ()
                   in
                     (acc, (decls, typed (sort_of left)
                       (z3 operation left right)))
                   end
               | CVC5ArrayBag => fallback (fn x => fn _ =>
                   operation (count_at x left) (count_at x right)))
          | _ => raise ERR "native_bag_builtin" "wrong binary bag arity"
        fun map_sum _ left right = array_map "(+ (Int Int) Int)" [left, right]
        fun pointwise operation left right =
          let
            val (domain, _) = array_parts "bag operation" left
            val binder = bv_prefix ^ Int.toString (Redblackmap.numItems bounds)
            val index = atom (emitted_sort_text domain) binder
            fun count_binding name source =
              output_concat [output_text ("(" ^ name ^ " "),
                             document (count_at index source), output_text ")"]
            val left_name = "bag_left"
            val right_name = "bag_right"
            val body = operation (atom "Int" left_name) (atom "Int" right_name)
          in
            output_concat
              [output_text ("(lambda ((" ^ binder ^ " " ^
                           emitted_sort_text domain ^ ")) (let ("),
               count_binding left_name left, output_text " ",
               count_binding right_name right, output_text ") ",
               document body, output_text "))"]
          end
        fun counted_if left right yes no =
          sexpr "ite" [sexpr "<" [left, right], yes, no]
      in
        if same_const rator bag_in_tm then
          (case names of [element, bag] =>
             (acc, (decls,
               case !(current_bag_backend ()) of
                 CVC5NativeBag => sexpr "bag.member" [element, bag]
               | _ => sexpr "<" [atom "Int" "0", count_at element bag]))
           | _ => raise ERR "native_bag_builtin" "wrong membership arity")
        else if same_const rator bagSyntax.BAG_INSERT_tm then
          (case names of [element, bag] =>
             (acc, (decls,
               case !(current_bag_backend ()) of
                 CVC5NativeBag => sexpr "bag.union_disjoint"
                   [sexpr "bag" [element, atom "Int" "1"], bag]
               | _ => sexpr "store" [bag, element,
                   sexpr "+" [count_at element bag, atom "Int" "1"]]))
           | _ => raise ERR "native_bag_builtin" "wrong insert arity")
        else if same_const rator bagSyntax.BAG_UNION_tm then
          binary "bag.union_disjoint" map_sum (fn l => fn r =>
            sexpr "+" [l, r])
        else if same_const rator bagSyntax.BAG_DIFF_tm then
          binary "bag.difference_subtract" pointwise (fn l => fn r =>
            counted_if l r (atom "Int" "0") (sexpr "-" [l, r]))
        else if same_const rator bag_merge_tm then
          binary "bag.union_max" pointwise (fn l => fn r => counted_if l r r l)
        else if same_const rator bag_inter_tm then
          binary "bag.inter_min" pointwise (fn l => fn r => counted_if l r l r)
        else if same_const rator bagSyntax.SUB_BAG_tm then
          (case names of [left, right] =>
             (case !(current_bag_backend ()) of
                CVC5NativeBag =>
                  (acc, (decls, sexpr "bag.subbag" [left, right]))
              | _ =>
                  let
                    val element_ty = bag_element_type (List.hd rands)
                    val (tydict, (typedecls, element_sort)) =
                      metadata_translate_type regime (Lib.fst acc, element_ty)
                    val binder = "bag_x" ^ Int.toString
                      (Redblackmap.numItems (Lib.snd acc))
                  in
                    ((tydict, Lib.snd acc), (decls @ typedecls,
                      let val x = atom element_sort binder
                      in typed bool_sort (output_generated_forall
                        ["(" ^ binder ^ " " ^ element_sort ^ ")"]
                        (document (sexpr "<=" [count_at x left,
                          count_at x right]))) end))
                  end)
           | _ => raise ERR "native_bag_builtin" "wrong subbag arity")
        else if bagSyntax.is_empty tm then
          let val (tydict, (constant_decls, text)) =
            bag_constant (Lib.fst acc) tm
          in ((tydict, Lib.snd acc), (constant_decls, text)) end
        else
          raise ERR "native_bag_builtin" "unsupported native bag term"
      end
    fun ensure_type ((tydict, tmdict), ty) =
      let val (tydict, (decls, name)) = metadata_translate_type regime
        (tydict, ty)
      in (((tydict, tmdict), decls), name) end
    fun translate_image image sort =
      case Redblackmap.peek (tmdict, (image, 0)) of
        SOME declaration => (acc, ([], symbol declaration))
      | NONE =>
        let
          val name = tm_prefix ^ Int.toString (Redblackmap.numItems tmdict)
          val tmdict = Redblackmap.insert (tmdict, (image, 0), (name,([],sort)))
          val declaration = output_term_declaration regime name [] sort
        in ((tydict, tmdict), ([declaration], atom sort name)) end
    fun translate_injected_string_operation acc =
      let
        val (name, rands) = dest_injected_string_operation tm
        val (acc, declnames) = Lib.foldl_map
          (fn (a, t) =>
            translate (a, (bounds, t)))
          (acc, rands)
        val (declss, names) = Lib.split declnames
      in
        (acc, (List.concat declss, builtin_expression acc name names))
      end
    (* Standard27 emits abstractions, selectors and partially applied
       constants as functions, but the Array backends give a marked
       collection an Array sort. *)
    fun array_collection t =
      regime = HigherOrder Standard27 andalso
      (!(current_set_backend ()) = CVC5ArraySet andalso
       is_marked_set_term t orelse
       !(current_bag_backend ()) = CVC5ArrayBag andalso
       is_marked_bag_term t)
    (* A curried abstraction of a function is one lambda with all the
       variables: cvc5 1.3.4 answers sat to unsatisfiable scripts with nested
       lambdas. *)
    fun translate_lambda acc =
      let
        fun collect vars body =
          if regime = HigherOrder Standard27 andalso Term.is_abs body andalso
             not (array_collection body) then
            let val (v, inner) = dest_abs body
            in collect (v :: vars) inner end
          else (List.rev vars, body)
        val (v, body) = dest_abs tm
        fun lambda () =
          let val (vars, body) = collect [v] body
          in emit_binder {head = "lambda", nest_errors = true} acc vars body
          end
        (* Keep an Int array's natural-count image pointwise in Z3's
           array theory so it can compose with other mapped operators. *)
        fun abs_operand body =
          if intSyntax.is_Num body andalso not (is_marked_raw_number body)
          then intSyntax.dest_Num body else intSyntax.dest_absval body
        fun pointwise_abs () =
          case Lib.total (Term.dest_comb o abs_operand) body of
            SOME (source, index) =>
              if Term.term_eq v index andalso not (Term.free_in v source) then
                (let
                   val (acc, (decls, name)) = translate (acc, (bounds, source))
                 in SOME (acc, (decls, typed (sort_of name)
                       (array_map "(abs (Int) Int)" [name]))) end
                 handle DispatchFailure _ => NONE)
              else NONE
          | NONE => NONE
      in
        case if regime = HigherOrder Z3LambdaArray then pointwise_abs ()
             else NONE of
          SOME mapped => mapped
        | NONE => lambda ()
      end
    fun partial_array_collection () =
      let val (rator, rands) = boolSyntax.strip_comb tm in
        array_collection tm andalso Term.is_const rator andalso
        List.length rands < declared_const_arity rator
      end
    (* A constant body is a const array; any other body defines a named
       array, keyed by the abstraction, so equal abstractions get one
       symbol. *)
    fun translate_array_abstraction acc =
      let
        val (v, body) = dest_abs tm
        fun constant (tydict, result) = ((tydict, Lib.snd acc), result)
        val is_set = is_marked_set_term tm
        fun defined prefix range element_type =
          let
            val (tydict, (vardecls, varsort)) =
              metadata_translate_type regime (Lib.fst acc, element_type)
            val (body_bounds, smtvar) = create_bound_name (bounds, (v,varsort))
            val acc = (tydict, Lib.snd acc)
            val body = if is_set then body else bag_count_body body
            val (acc, (body_decls, body_name)) =
              translate (acc, (body_bounds, body))
            fun definition binder =
              (require "incompatible array binder sort" (checked_sort varsort)
                 (sort_of binder);
               typed (sort_of body_name) (output_concat
                 [output_text ("(let ((" ^ smtvar ^ " "), document binder,
                  output_text ")) ", document body_name, output_text ")"]))
            val (acc, (decls, name)) = fallback_array_definition prefix
              range element_type acc tm (SOME definition)
          in
            (acc, (vardecls @ body_decls @ decls, name))
          end
      in
        if is_set andalso same_const body boolSyntax.F then
          constant (set_constant (Lib.fst acc) tm "false")
        else if is_set andalso same_const body boolSyntax.T then
          constant (set_constant (Lib.fst acc) tm "true")
        else if is_set then
          defined "set" "Bool" (set_element_type tm)
        else if same_const body numSyntax.zero_tm then
          constant (bag_constant (Lib.fst acc) tm)
        else
          defined "bag" "Int" (bag_element_type tm)
      end
    fun eta_expand_ranked_constant acc applied rator rank rands_count =
      let
        fun drop 0 ty = ty
          | drop n ty = drop (n - 1) (Lib.snd (metadata_dom_rng ty))
        fun take_doms 0 _ acc = List.rev acc
          | take_doms n ty acc =
              let val (dom, rng) = metadata_dom_rng ty
              in take_doms (n - 1) rng (dom :: acc) end
        val residual_ty = drop rands_count (Term.type_of rator)
        val missing_doms =
          take_doms (rank - rands_count) residual_ty []
        val vars = List.map Term.genvar missing_doms
        val expanded = list_mk_abs
          (vars, list_mk_comb (applied, vars))
      in
        translate (acc, (bounds, expanded))
        handle DispatchFailure e => raise NestedTranslation e
      end
    fun constructor_info_for tydict ty constructor =
      let
        val type_name =
          case Redblackmap.peek (tydict, ty) of
            SOME name => name
          | NONE => raise ERR "translate_term" "datatype type not registered"
        val infos = metadata_constructor_infos ty type_name
      in
        case List.find (fn (constructor', _, _) =>
            same_const constructor constructor') infos of
          SOME info => info
        | NONE => raise ERR "translate_term" "constructor name not found"
      end
    fun translate_constructor_application acc rator rands =
      let
        val _ = is_constructor rator
        val (doms, data_ty) = metadata_strip_fun (Term.type_of rator)
        val _ = not (metadata_datatype_excluded data_ty) orelse
          raise ERR "translate_term" "excluded datatype constructor"
        val arity = List.length doms
        val _ =
          if List.length rands = arity then ()
          else raise ERR "translate_term" "partial constructor application"
        val (((tydict, tmdict), typedecls), result_sort) = ensure_type (acc, data_ty)
        val (_, cname, _) = constructor_info_for tydict data_ty rator
        val sorts = (List.map (smt_sort_of_type regime tydict) doms,result_sort)
        val tmdict = Redblackmap.insert (tmdict, (rator, arity), (cname,sorts))
        val acc = (tydict, tmdict)
        val (acc, declnames) = Lib.foldl_map
          (fn (a, t) =>
            translate (a, (bounds, t)))
          (acc, rands)
        val (declss, names) = Lib.split declnames
        val (acc,(numdecls,names)) =
          argument_numbers acc (#1 sorts) rands names
      in
        (acc, (typedecls @ List.concat declss @ numdecls,
          ranked (symbol (cname,sorts)) cname names))
      end
    fun translate_selector_case acc =
      let
        val {constructor, selector_index, scrutinee} =
          case parser_case tm of
            SOME (ParserSelector fields) => fields
          | _ => raise ERR "translate_term" "not a selector case"
        val data_ty = Term.type_of scrutinee
        val (((tydict, tmdict), typedecls), _) =
          ensure_type (acc, data_ty)
        val type_name = Redblackmap.find (tydict, data_ty)
        val infos = metadata_constructor_infos data_ty type_name
        val (selector_name,field_type) =
          case List.find
              (fn (constructor', _, _) =>
                Term.same_const constructor constructor') infos of
            SOME (_, _, selectors) =>
              List.nth (selectors, selector_index)
          | NONE => raise ERR "translate_term" "selector constructor missing"
        val (tydict,(sortdecls,result_sort)) =
          if array_collection tm then
            if is_marked_set_term tm then selected_set_sort tydict tm
            else selected_bag_sort tydict tm
          else (tydict,([],smt_sort_of_type regime tydict field_type))
        val signature_sorts = ([type_name],result_sort)
        val (tmdict,selector_decls,selector) =
          if array_collection tm then
            let
              val variable = Term.genvar data_ty
              val selector = list_mk_abs ([variable],
                datatype_selector_term data_ty constructor
                  selector_index variable)
              val key = (selector,1)
            in case Redblackmap.peek (tmdict,key) of
              SOME declaration => (tmdict,[],declaration)
            | NONE =>
                let val name = tm_prefix ^
                      Int.toString (Redblackmap.numItems tmdict)
                    val declaration = (name,signature_sorts)
                    val _ = record_emitted_term_sorts key signature_sorts
                in (Redblackmap.insert (tmdict,key,declaration),
                    [output_term_declaration regime name [type_name]
                      result_sort],declaration) end
            end
          else (tmdict,[],(selector_name,signature_sorts))
        val acc = (tydict, tmdict)
        val (acc, (elemdecls, elemname)) =
          translate (acc, (bounds, scrutinee))
      in
        (acc, (typedecls @ sortdecls @ selector_decls @ elemdecls,
          ranked (symbol selector) (#1 selector) [elemname]))
      end
    fun translate_tester_case acc =
      let
        val {constructor, scrutinee} =
          case parser_case tm of
            SOME (ParserTester fields) => fields
          | _ => raise ERR "translate_term" "not a tester case"
        val data_ty = Term.type_of scrutinee
        val (((tydict, tmdict), typedecls), _) = ensure_type (acc, data_ty)
        val type_name = Redblackmap.find (tydict, data_ty)
        val infos = metadata_constructor_infos data_ty type_name
        val constructor_name =
          case List.find
              (fn (constructor', _, _) =>
                Term.same_const constructor constructor') infos of
            SOME (_, name, _) => name
          | NONE => raise ERR "translate_term" "tester constructor missing"
        val acc = (tydict, tmdict)
        val (acc, (elemdecls, elemname)) =
          translate (acc, (bounds, scrutinee))
      in
        (acc, (typedecls @ elemdecls,
          ranked (symbol (constructor_name,([type_name],"Bool")))
            ("(_ is " ^ constructor_name ^ ")") [elemname]))
      end
    fun translate_case_constant acc rator rands =
      let
        val (elem, cases) =
          case rands of
            elem :: cases => (elem, cases)
          | [] => raise ERR "translate_term" "case constant without scrutinee"
        val data_ty = Term.type_of elem
        val tyinfo =
          case metadata_fetch data_ty of
            SOME info => info
          | NONE => raise ERR "translate_term" "case scrutinee not datatype"
        val _ =
          if same_const rator (metadata_case_const tyinfo) then ()
          else raise ERR "translate_term" "not datatype case constant"
        val _ =
          if List.length cases = List.length (metadata_constructors tyinfo)
          then ()
          else raise ERR "translate_term" "wrong number of case branches"
        val (((tydict, tmdict), typedecls), _) = ensure_type (acc, data_ty)
        val type_name = Redblackmap.find (tydict, data_ty)
        val infos = metadata_constructor_infos data_ty type_name
        fun selector_terms (constructor, _, selectors) =
          List.map (fn n => datatype_selector_term data_ty
            constructor n elem)
            (List.tabulate (List.length selectors, fn n => n))
        fun branch_term (casefn, info) =
          beta_reduce (list_mk_comb (casefn, selector_terms
            info))
        val branch_terms = ListPair.mapEq branch_term (cases, infos)
        val acc = (tydict, tmdict)
        val (acc, (elemdecls, elemname)) =
          translate (acc, (bounds, elem))
        val (acc, declbranches) = Lib.foldl_map
          (fn (a, t) =>
            translate (a, (bounds, t)))
          (acc, branch_terms)
        val (branchdeclss, branchnames) = Lib.split declbranches
        val (acc,(numdecls,branchnames)) =
          join_numbers acc branch_terms branchnames
        fun tester (_, cname, _) =
          ranked (symbol (cname,([type_name],"Bool")))
            ("(_ is " ^ cname ^ ")") [elemname]
        fun cascaded [] [] = raise ERR "translate_term" "empty datatype case"
          | cascaded [_] [branch] = branch
          | cascaded (info :: infos) (branch :: branches) =
              sexpr "ite" [tester info, branch, cascaded infos branches]
          | cascaded _ _ = raise ERR "translate_term" "case branch mismatch"
      in
        (acc, (typedecls @ elemdecls @ List.concat branchdeclss @ numdecls,
          cascaded infos branchnames))
      end
    fun emit_native_candidate candidate =
      case candidate of
        NativeSequence input => native_sequence_builtin input
      | NativeSet input => native_set_builtin input
      | NativeBag input => native_bag_builtin input
      | NativeBuiltin input => builtin_symbol input
      | NativeEquality input => builtin_equality input
      | NativeBagCount operands =>
          (reject_raw_bag_count (); emit_bag_count operands)
    fun has_semantic_function_prefix head rands =
      let
        fun loop _ [] = false
          | loop applied (rand :: rands) =
              let val applied = mk_comb (applied, rand)
              in
                (is_function_type (Term.type_of applied) andalso
                 ((Lib.can TypeBase.dest_case) applied orelse
                  combinSyntax.is_update_comb applied orelse
                  Option.isSome (builtin_encoding applied))) orelse
                loop applied rands
              end
      in
        loop head rands
      end
      handle DispatchFailure _ => false
    val tm_has_base_type = not (Lib.can Type.dom_rng (Term.type_of tm))
    val _ =
      (case Portable.total dest_comb tm of
         SOME (head, code) =>
           if same_const smtstr_char_tm head then
             ignore
               (hexadecimal_string
                 "<builtin_symbols.smtstr_char>" code)
           else ()
       | NONE => ())
      handle DispatchFailure e => raise NestedTranslation e
    val literal =
      case Portable.total native_string_literal tm of
        literal as SOME _ =>
          if is_injected_string tm andalso mixed_strings () then NONE
          else literal
      | NONE => NONE
  in
    case literal of
      SOME text => (acc, ([], atom "String" text))
    | NONE =>
    (* binders *)
    let
      val (binder, vars, body) =
        if boolSyntax.is_forall tm then
          let val (vars, body) = strip_forall tm
          in ("forall", vars, body) end
        else if boolSyntax.is_exists tm then
          let val (vars, body) = strip_exists tm
          in ("exists", vars, body) end
        else
          raise ERR "translate_term" "not a binder"
    in
      emit_binder {head = binder, nest_errors = true} acc vars body
    end
    handle DispatchFailure _ =>

    (* let binder - somewhat similar to quantifiers *)
    let
      val (bindings, body) = dest_let tm
      val (vars, bodies) = ListPair.unzip bindings
      (* we should translate the bodies without first creating the bound
        names *)
      val bounds_bodies = List.map (fn body => (bounds, body)) bodies
      val (acc, decls_bodies) =
        Lib.foldl_map
          (fn (a, bound_body) =>
            translate (a, bound_body))
          (acc, bounds_bodies)
      (* now we can create the bound names *)
      val binder_sorts = List.map (emitted_sort_text o sort_of o Lib.snd) decls_bodies
      val (bounds, smtvars) = Lib.foldl_map create_bound_name
        (bounds, ListPair.zipEq (vars,binder_sorts))
      val decls_bodies_smtvars = ListPair.zipEq (decls_bodies, smtvars)
      val decls = List.concat (List.map Lib.fst decls_bodies)
      val smtbinds = List.map (fn ((_, b), v) =>
        output_concat [output_text ("(" ^ v ^ " "), document b,
                       output_text ")"]) decls_bodies_smtvars
      val bindings = output_join " " smtbinds
      val (acc, (bodydecls, body)) =
        translate (acc, (bounds, body))
    in
      (acc, (decls @ bodydecls,
        typed (sort_of body) (output_concat
          [output_text "(let (", bindings, output_text ") ", document body,
           output_text ")"])))
    end
    handle DispatchFailure _ =>

    (* bound variables may shadow built-in symbols etc. *)
    (acc, ([], let val (name,sort) = Redblackmap.find (bounds, tm)
               in atom sort name end))
    handle Redblackmap.NotFound =>

    (* An independent, closed carrier image may be generalized to a value.
       Other images use the ordinary application path, which preserves
       congruence by emitting the injection as an uninterpreted function. *)
    (let
       val sort =
         if is_injected_string tm then "String"
         else if is_injected_float tm then metadata_smtfp_sort (Term.type_of tm)
         else raise ERR "translate_term" "not a carrier image"
       val image = expected (fn () => abstract_image bounds tm)
     in
       translate_image image sort
       handle DispatchFailure e => raise NestedTranslation e
     end)
    handle DispatchFailure _ =>

    (* Terms produced by HOL_STRING_TO_SMT_CONV use this transfer-specific
       path.  Dedicated smtstr terms use the ordinary builtin table above. *)
    (if is_injected_string_operation tm then
       translate_injected_string_operation acc
       handle DispatchFailure e => raise NestedTranslation e
     else
       raise ERR "translate_term" "not an injected string operation")
    handle DispatchFailure _ =>

    (* cvc5 parses a bag literal as a lambda, but retransmission must retain
       the Bag operation rather than send that lambda to Array consumers.
       cvc5's Array backend gives a literal an Array sort only where it is
       a marked bag; elsewhere, as the element of a nested bag or the
       argument of an uninterpreted function, it stays a function. *)
    (let val literal = is_parsed_bag_literal tm in
       if literal andalso
          (!(current_bag_backend ()) <> CVC5ArrayBag orelse
           is_marked_bag_term tm)
       then translate_parsed_bag_literal acc
       else
         (if literal then
            reject_collection_index (#1 (dest_parsed_bag_literal tm))
          else ();
          case regime of
            FirstOrder => raise ERR "translate_term" "not first-order"
          | HigherOrder _ =>
              if array_collection tm then translate_array_abstraction acc
              else translate_lambda acc)
     end)
    handle DispatchFailure _ =>

    (* translate the entire term (e.g., for numerals), using the dictionary of
       built-in symbols; however, only do this if 'tm' has base type *)
    emit_native_candidate
      (expected (fn () => whole_candidate tm_has_base_type tm))
    handle DispatchFailure _ =>

    (* split the term into rator and rands *)
    let
      val (rator, rands) = boolSyntax.strip_comb tm
      val _ =
        case Portable.total dest_comb tm of
          SOME (function, _) =>
            if effective_bag function then reject_raw_bag_count ()
            else ()
        | NONE => ()
      (* Selector substitution can rebuild a conditional of known bags. *)
      fun castable_bag bag =
        effective_bag bag orelse
        (case boolSyntax.strip_comb bag of
           (head, [_, left, right]) =>
             same_const head boolSyntax.conditional andalso
             effective_bag left andalso effective_bag right
         | _ => false)
      (* The count already has the Int representation used by the cast. *)
      fun use_bag_count_cast () =
        !(current_bag_backend ()) <> Z3ArrayBag orelse
        (z3_numbers andalso
         not (Redblackset.isEmpty (!(current_bag_terms ()))))
      fun cast_bag_count () =
        case rands of
          [count] =>
            if (same_const rator intSyntax.int_injection orelse
                same_const rator int_of_num_tm) andalso use_bag_count_cast ()
            then
              (case Portable.total dest_comb count of
                 SOME (bag, element) =>
                   if castable_bag bag then
                     SOME (emit_bag_count (bag, element)
                       handle DispatchFailure e =>
                         raise NestedTranslation e)
                   else NONE
               | NONE => NONE)
            else NONE
        | _ => NONE
    in
      (* In an HO regime a fully ranked built-in may itself return a map.
         Translate that ranked prefix before any remaining map applications. *)
      case cast_bag_count () of
        SOME emitted => emitted
      | NONE => emit_native_candidate (expected (fn () =>
          application_candidate regime tm_has_base_type tm rator rands))
    handle DispatchFailure _ =>

      translate_constructor_application acc rator rands
    handle DispatchFailure _ =>

      (if partial_array_collection () then
         raise ERR "translate_term" "Array-valued selector"
       else translate_selector_case acc)
    handle DispatchFailure _ =>

      translate_tester_case acc
    handle DispatchFailure _ =>

      translate_case_constant acc rator rands
    handle DispatchFailure _ =>

      (* Array collections use store in every regime.  Unmarked Standard
         2.7 maps have no store operator, so preserve UPDATE with a lambda. *)
      let
        val ((index, value), array) = dest_update_comb tm
        val _ = reject_collection_index index
      in
        case (regime, array_collection tm) of
          (HigherOrder Standard27, false) =>
            let
              val v = Term.genvar (Term.type_of index)
              val (((tydict, tmdict), typedecls), tyname) =
                ensure_type (acc, Term.type_of v)
              val (lambda_bounds, smtvar) = create_bound_name (bounds, (v,tyname))
              val old_value = mk_comb (array, v)
              val (acc, (arraydecls, oldname)) =
                translate
                  ((tydict, tmdict), (lambda_bounds, old_value))
              val (acc, (indexdecls, indexname)) =
                translate (acc, (bounds, index))
              val (acc, (valuedecls, valuename)) =
                translate (acc, (bounds, value))
              val body = sexpr "ite"
                [sexpr "=" [atom tyname smtvar, indexname], valuename, oldname]
            in
              (acc, (typedecls @ arraydecls @ indexdecls @ valuedecls,
                typed (arrow_sort [checked_sort tyname] (sort_of body))
                  (output_concat
                    [output_text ("(lambda ((" ^ smtvar ^ " " ^ tyname ^ ")) "),
                     document body, output_text ")"])))
            end
        | _ =>
            let
              val (acc, (arraydecls, arrayname)) =
                translate (acc, (bounds, array))
              val (acc, (indexdecls, indexname)) =
                translate (acc, (bounds, index))
              val (acc, (valuedecls, valuename)) =
                translate (acc, (bounds, value))
              val (acc,(numdecls,operands)) =
                case sort_of arrayname of
                  Sort ("Array",[domain,range]) => reconcile_arguments acc
                    [domain,range] [index,value] [indexname,valuename]
                | _ => (acc,([],[indexname,valuename]))
            in
              (acc, (arraydecls @ indexdecls @ valuedecls @ numdecls,
                sexpr "store" (arrayname :: operands)))
            end
      end
    handle DispatchFailure _ =>

      let
        val (function, argument) = dest_comb tm
        val _ =
          if effective_set function orelse effective_bag function then
            reject_collection_index argument
          else ()
        (* Defer these applications to the ranked declaration path so their
           collection arguments determine the corresponding domain sorts. *)
        val _ =
          if regime = FirstOrder andalso Term.is_var rator andalso
             ((List.length rands > 1 andalso
               ((!(current_set_backend ()) = CVC5NativeSet andalso
                 List.exists is_marked_set_term rands) orelse
                (!(current_bag_backend ()) = CVC5NativeBag andalso
                 List.exists is_marked_bag_term rands))) orelse
              (cvc_array_bags andalso
               not (Option.isSome (Redblackmap.peek (bounds, rator))) andalso
               (is_marked_bag_term tm orelse
                List.exists is_marked_bag_term rands)))
          then raise ERR "translate_term" "ranked collection application"
          else ()
        val _ = metadata_dom_rng (Term.type_of function)
        val native_set_argument =
          !(current_set_backend ()) = CVC5NativeSet andalso
          is_marked_set_term argument
        val native_bag_argument =
          !(current_bag_backend ()) = CVC5NativeBag andalso
          is_marked_bag_term argument
        val native_collection_argument =
          regime = FirstOrder andalso Term.is_var function andalso
          (native_set_argument orelse native_bag_argument)
        val semantically_ranked_partial =
          Term.is_const rator andalso
          let val rank = declared_const_arity rator
          in
            List.length rands < rank andalso
            has_ranked_semantics rator
          end
        val symbol_head =
          (Term.is_const rator orelse Term.is_var rator) andalso
          (semantically_ranked_partial orelse
           not (has_semantic_function_prefix rator rands))
        val _ =
          case regime of
            HigherOrder Standard27 =>
              (* A marked collection head is applied by membership below. *)
              if symbol_head andalso
                 not (effective_set function orelse
                      effective_bag function) then
                raise ERR "translate_term" "symbol-headed application"
              else
                ()
          | _ =>
              if Term.is_const rator andalso
                 not (combinSyntax.is_update_comb function) then
                (case regime of
                   FirstOrder =>
                     raise ERR "translate_term"
                       "HOL constants are emitted as functions"
                 | HigherOrder _ =>
                     if List.length rands >
                          declared_const_arity rator orelse
                        has_semantic_function_prefix rator rands then
                       ()
                     else
                       raise ERR "translate_term"
                         "ranked HOL constant application")
              else
                ()
        val (acc, (functiondecls, functionname)) =
          if native_collection_argument then
            (case Redblackmap.peek (tmdict, (function, 1)) of
               SOME declaration => (acc, ([], symbol declaration))
             | NONE =>
                 let
                   val (_, range) = metadata_dom_rng (Term.type_of function)
                   val (tydict, (domdecls, domain_sort)) =
                     if native_set_argument then selected_set_sort tydict
                       argument
                     else selected_bag_sort tydict argument
                   val (tydict, (rngdecls, range_sort)) =
                     metadata_translate_type regime (tydict, range)
                   val name = tm_prefix ^
                     Int.toString (Redblackmap.numItems tmdict)
                   val tmdict = Redblackmap.insert
                     (tmdict, (function, 1), (name,([domain_sort],range_sort)))
                   val declaration = output_term_declaration regime name
                     [domain_sort] range_sort
                   val _ = record_emitted_term_sorts (function, 1)
                     ([domain_sort], range_sort)
                 in
                   ((tydict, tmdict),
                    (domdecls @ rngdecls @ [declaration],
                      symbol (name,([domain_sort],range_sort))))
                 end)
          else
            translate (acc, (bounds, function))
            handle DispatchFailure e => raise NestedTranslation e
        val (acc, (argumentdecls, argumentname)) =
          translate (acc, (bounds, argument))
          handle DispatchFailure e => raise NestedTranslation e
        val (acc,(numdecls,argumentname)) =
          case sort_of functionname of
            Sort ("Array",[domain,_]) =>
              reconcile_argument (acc,(domain,(argument,argumentname)))
          | _ => (acc,([],argumentname))
      in
        (acc, (functiondecls @ argumentdecls @ numdecls,
          if native_collection_argument then
            expression_application functionname [argumentname]
          else if effective_set function andalso
                  !(current_set_backend ()) = CVC5ArraySet then
            sexpr "select" [functionname, argumentname]
          else if effective_set function andalso
                  !(current_set_backend ()) = CVC5NativeSet then
            sexpr "set.member" [argumentname, functionname]
          else if effective_bag function andalso
                  !(current_bag_backend ()) <> Z3ArrayBag then
            bag_count_expression functionname argumentname
          else explicit_apply functionname argumentname))
      end
    handle DispatchFailure _ =>

      let
        val rands_count = List.length rands
        val _ =
          if Term.is_const rator orelse Term.is_var rator then ()
          else
            raise ERR "translate_term"
              ("unsupported higher-order rator expression: " ^
               term_to_string rator)
        val declaration_arity =
          case regime of
            FirstOrder => rands_count
          | HigherOrder _ =>
              if partial_array_collection () then rands_count
              else if Term.is_const rator then
                declared_const_arity rator
              else 0
        val signature_limits =
          if declaration_arity = 0 then contextual_limits rator else NONE
      in
        if declaration_arity > rands_count andalso
           (regime = HigherOrder Z3LambdaArray orelse
            regime = HigherOrder Standard27 andalso
              has_ranked_semantics rator) then
          eta_expand_ranked_constant acc tm rator declaration_arity
            rands_count
        else
          let
            (* All preceding rungs preserve official SMT operators,
               constructors, carrier injections, and ranked eta expansion.
               Only the generic invented-symbol boundary is closed here. *)
            val _ = check_smtfloat rator
            val (acc, (decls, name)) =
              (* A function-valued binder is a symbol head too. *)
              (acc, ([], let val (name,sort) = Redblackmap.find (bounds, rator)
                         in (name,([],sort)) end))
              handle Redblackmap.NotFound =>
              (* translate the rator as a previously defined symbol *)
              (acc, ([], Redblackmap.find
                (tmdict, (rator, declaration_arity))))
              handle Redblackmap.NotFound =>

              (* translate the rator as a new (i.e., uninterpreted) symbol *)
              let
                (* translate 'rator' types required for the rator's
                   SMT-LIB declaration *)
                fun doms_rng acc 0 ty =
                  (List.rev acc, ty)
                  | doms_rng acc n ty =
                  let
                    val (dom, rng) = metadata_dom_rng ty
                  in
                    doms_rng (dom :: acc) (n - 1) rng
                  end
                (* In the HO regime constants use their declared rank, not
                   their occurrence arity.  This canonical key prevents
                   partial and full applications from splitting one symbol. *)
                val (domtys, rngty) = doms_rng [] declaration_arity
                  (Term.type_of rator)
                val arguments = Vector.fromList rands
                (* A native collection argument determines the corresponding
                   declaration position.  Translating its HOL function type
                   alone would otherwise erase the selected Set/Bag sort. *)
                fun marked_sort tydict arg =
                  if effective_set arg then SOME (selected_set_sort tydict arg)
                  else if effective_bag arg then
                    SOME (selected_bag_sort tydict arg)
                  else NONE
                fun translate_domain (tydict, (index, ty)) =
                  let
                    val argument =
                      if index < rands_count andalso
                         not (Option.isSome signature_limits) then
                        SOME (Vector.sub (arguments, index))
                      else
                        case contextual_collection_argument rator
                               index of
                          SOME argument => SOME argument
                        | NONE =>
                            if index < rands_count then
                              SOME (Vector.sub (arguments, index))
                            else NONE
                    val sort = case argument of
                        SOME arg => marked_sort tydict arg
                      | NONE => NONE
                  in
                    case sort of
                      SOME result => result
                    | NONE =>
                        metadata_translate_type regime (tydict, ty)
                  end
                val (tydict, domdecltys) =
                  Lib.foldl_map translate_domain (tydict,
                    ListPair.zip (List.tabulate (List.length domtys, Lib.I),
                      domtys))
                val (domdeclss, domtys) = Lib.split domdecltys
                val domdecls = List.concat domdeclss
                fun translate_function_type last_argument (tydict, index, ty) =
                  let
                    val result =
                      if index > 0 andalso index > last_argument then
                        case contextual_collection_result rator
                               index of
                          SOME result => marked_sort tydict result
                        | NONE =>
                            if index = rands_count then marked_sort tydict tm
                            else NONE
                      else NONE
                  in
                    case result of
                      SOME result => result
                    | NONE =>
                        case Lib.total Type.dom_rng ty of
                          SOME (domain, range) =>
                            let
                              val (tydict, (ddecls, dsort)) =
                                translate_domain (tydict, (index, domain))
                              val (tydict, (rdecls, rsort)) =
                                translate_function_type last_argument
                                  (tydict, index + 1, range)
                            in
                              (tydict, (ddecls @ rdecls,
                                "(-> " ^ dsort ^ " " ^ rsort ^ ")"))
                            end
                        | NONE => metadata_translate_type regime (tydict, ty)
                  end
                val (tydict, (rngdecls, rngty)) =
                  case signature_limits of
                    SOME (last_argument, _) =>
                      translate_function_type last_argument
                        (tydict, 0, Term.type_of rator)
                  | NONE =>
                      case marked_sort tydict tm of
                        SOME result => result
                      | NONE => metadata_translate_type regime (tydict, rngty)
                (* invent new name for 'rator' *)
                val name = tm_prefix ^
                  Int.toString (Redblackmap.numItems tmdict)
                val _ = if Library.trace () > 0 andalso Term.is_const rator
                  then
                  printed_warning "translate_term" (fn () =>
                    "uninterpreted constant " ^ term_to_string rator)
                  else
                    ();
                val _ = if Library.trace () > 2 then
                    Feedback.HOL_MESG
                      ("HolSmtLib (SmtLib): inventing name '" ^ name ^
                       "' for HOL term '" ^ term_to_string rator ^
                       "' (declared at rank " ^
                       Int.toString declaration_arity ^ ")")
                  else
                    ()
                val tmdict = Redblackmap.insert
                  (tmdict, (rator, declaration_arity), (name,(domtys,rngty)))
                val decl =
                  output_term_declaration regime name domtys rngty
                val _ = record_emitted_term_sorts (rator, declaration_arity)
                  (domtys, rngty)
              in
                ((tydict, tmdict),
                 (domdecls @ rngdecls @ [decl], (name,(domtys,rngty))))
              end
            (* translate 'rands' *)
            val (acc, declnames) = Lib.foldl_map
              (fn (a, t) =>
                translate (a, (bounds, t)))
              (acc, rands)
            val (declss, names) = Lib.split declnames
            val (acc,(numdecls,names)) =
              if length (#1 (#2 name)) = length rands
              then argument_numbers acc (#1 (#2 name)) rands names
              else (acc,([],names))
          in
            (acc, (decls @ List.concat declss @ numdecls,
              if Option.isSome signature_limits then
                List.foldl (fn (argument, function) =>
                  explicit_apply function argument) (symbol name) names
              else ranked (symbol name) (#1 name) names))
          end
      end
    end
  end
  handle DispatchFailure primary => raise primary
  end

  (* Translation failures of the current goal, keyed by subterm and lexical
     bounds.  When an operand fails, every later rung that admits its
     parent's shape (a builtin operator, then an invented function, ...)
     translates the same operand again, so a failure D levels down was
     rebuilt 2^D times.  The accumulator only gains the parent's own symbol
     and sorts between retries, which cannot make the operand translate, so
     a retry raises the first failure again. *)
  val no_translation_failures : (Term.term * (Term.term * (string * string)) list,
      Term.term * exn) Redblackmap.dict =
    Redblackmap.mkDict (Lib.pair_compare (Term.compare,
      Lib.list_compare (Lib.pair_compare (Term.compare,
        Lib.pair_compare (String.compare, String.compare)))))
  val current_translation_failures =
    ThreadCell.new (fn () => no_translation_failures)

  (* Partial applications whose eta expansions enclose the current term. *)
  val current_eta_expansions : unit -> Term.term list ref =
    ThreadCell.new (fn () => [])

  (* Whether 'child' is '\v1 ... vn. tm v1 ... vn' for some n > 0.  Only
     eta_expand_ranked_constant gives a term such a child. *)
  fun is_eta_expansion_of tm child =
    Term.is_abs child andalso let
      val (vars, body) = Term.strip_abs child
      fun peel t [] = Term.identical t tm
        | peel t (v :: vs) =
            Term.is_comb t andalso
            let val (f, x) = Term.dest_comb t
            in Term.identical x v andalso peel f vs end
    in
      not (List.null vars) andalso peel body (List.rev vars)
    end

  (* The legacy instance recurses through itself, and remembers each failure
     of the current goal.  When an eta-expanded body fails, a later rung
     (curried application, a bag count, ...) may translate the partial
     application again, and expanding it again would repeat the body with
     fresh variables forever.  Report the failing operand instead, or else
     the repetition. *)
  fun translate_term known_finite images z3_numbers
      regime apply_operator
      (input as (acc, (bounds, tm))) =
  if known_finite tm then
    (acc, ([], (SmtLib_OutputFragments.text "true", Sort ("Bool",[]))))
  else let
    fun key () = (tm, Redblackmap.listItems bounds)
    val failures = !(current_translation_failures ())
    (* Term.compare is alpha-equivalence, but a let's function binders are
       stripped by name, so only an identical subterm reuses a failure. *)
    val _ =
      if Redblackmap.numItems failures = 0 then ()
      else
        case Redblackmap.peek (failures, key ()) of
          SOME (failed, e) =>
            if Term.identical failed tm then raise e else ()
        | NONE => ()
    fun remember e =
      (current_translation_failures () :=
         Redblackmap.insert
           (!(current_translation_failures ()), key (), (tm, e));
       raise e)
    fun expand (child as (acc, _)) =
      let val enclosing = !(current_eta_expansions ()) in
        if List.exists (fn t => Term.identical t tm) enclosing then
          (List.app (fn operand =>
             ignore (translate_term known_finite images
               z3_numbers regime apply_operator (acc, (bounds, operand))))
             (Lib.snd (boolSyntax.strip_comb tm));
           raise ERR "translate_term"
             "eta expansion of a partial application repeats")
        else
          (current_eta_expansions () := tm :: enclosing;
           Portable.finally (fn () => current_eta_expansions () := enclosing)
             (fn () => translate_term known_finite images
               z3_numbers regime apply_operator child) ())
      end
    fun translate (child as (_, (_, child_tm))) =
      if is_eta_expansion_of tm child_tm then expand child
      else translate_term known_finite images z3_numbers
        regime apply_operator child
  in
    translate_term_step images translate z3_numbers
      regime apply_operator input
    handle e as Feedback.HOL_ERR _ => remember e
         | e as NestedTranslation _ => remember e
  end

  datatype datatype_case_scan =
      NotDatatypeCase
    | DatatypeCase of string option

  fun first_reason scan [] = NONE
    | first_reason scan (tm :: tms) =
      (case scan tm of
         SOME reason => SOME reason
       | NONE => first_reason scan tms)

  (* Report higher-order shapes that the first-order translator rejects or
     would encode without preserving a built-in's semantics.  Binder, let,
     datatype-case, and update abstractions are encoding scaffolding rather
     than first-class function values. *)
  fun goal_ho_reason memoize (assumptions, goal) =
    let
      fun syntax_optional thunk =
        SOME (thunk ()) handle Feedback.HOL_ERR _ => NONE
      fun function_valued_conditional current =
        case syntax_optional (fn () =>
          let
            val (head,arguments) = boolSyntax.strip_comb current
            val conditional = case arguments of test::left::right::_ =>
                Term.list_mk_comb (head,[test,left,right])
              | _ => raise ERR "goal_ho_reason"
                  "partial conditional"
          in same_const head boolSyntax.conditional andalso
            is_function_type (Term.type_of conditional) end) of
          SOME result => result | NONE => false
      fun case_reason scan inherited current =
        let
          val (_, scrutinee, clauses) = TypeBase.dest_case current
          fun clause (pattern, body) =
            let val selectors = List.filter (is_function_type o Term.type_of)
                  (#2 (boolSyntax.strip_comb pattern))
            in scan (selectors @ inherited) body end
        in
          DatatypeCase (case scan inherited scrutinee of
              SOME reason => SOME reason
            | NONE => Lib.get_first clause clauses)
        end handle Feedback.HOL_ERR _ => NotDatatypeCase
      fun record_update current = syntax_optional (fn () =>
        let
          val (prefix,record) = Term.dest_comb current
          val (update,updater) = Term.dest_comb prefix
          fun dest_k term =
            let val (head,value) = Term.dest_comb term in
              if same_const head combinSyntax.K_tm then value else
                raise ERR "goal_ho_reason"
                  "not record update"
            end
          val value = case syntax_optional (fn () => dest_k updater) of
              SOME value => value
            | NONE =>
                let val (variable,body) = Term.dest_abs updater
                    val (function,argument) = Term.dest_comb body
                    val _ = if Term.aconv variable argument then () else
                      raise ERR "goal_ho_reason"
                        "not record update"
                in dest_k function end
          val record_ty = Term.type_of record val value_ty = Term.type_of value
          val fields = TypeBase.fields_of record_ty
          fun matches (_, {ty,fupd,...}:TypeBasePure.rcd_fieldinfo) =
            same_const update fupd andalso
            Lib.can (Type.match_type ty) value_ty
          val _ = case List.find matches fields of SOME _ => ()
            | NONE => raise ERR "goal_ho_reason"
                "not record update"
        in [record,value] end)
      fun sequence_ho current =
        let val (head, _) = boolSyntax.strip_comb current in
          same_const head seq_map_tm orelse same_const head seq_foldl_tm orelse
          same_const head smt_seq_mapi_tm orelse
          same_const head smt_seq_foldli_tm
        end
      fun partial_ranked head arguments = Term.is_const head andalso
        let val (theory,name) = constant_name head in
          length arguments < declared_const_arity head andalso
          Redblackset.member (builtin_const_names,(theory,name)) end
      fun scan inherited current = memoize inherited current (fn () =>
        if sequence_ho current then SOME "automatic:seq-ho-combinator"
        else if boolSyntax.is_forall current orelse boolSyntax.is_exists current
        then
          scan inherited (#2 (Term.dest_abs (#2 (Term.dest_comb current))))
        else case Lib.total dest_carrier_let current of
          SOME (bindings,body) => first_reason (scan inherited)
            (List.map #2 bindings @ [body])
        | NONE =>
            if function_valued_conditional current then
              SOME "automatic:function-valued-conditional"
            else case case_reason scan inherited current of
              DatatypeCase reason => reason
            | NotDatatypeCase =>
                (case Lib.total combinSyntax.dest_update_comb current of
                   SOME ((index,value),array) =>
                     first_reason (scan inherited) [array,index,value]
                 | NONE => (case record_update current of
                     SOME operands => first_reason (scan inherited) operands
                   | NONE =>
                       if Term.is_abs current then
                         SOME "automatic:surviving-abstraction"
                       else
                         let val (head, arguments) =
                               boolSyntax.strip_comb current in
                           if List.exists (Term.aconv head) inherited then
                             SOME "automatic:non-constant/non-variable-rator"
                           else if partial_ranked head arguments then
                             SOME "automatic:partial-ranked-builtin"
                           else if Term.is_const head orelse Term.is_var head
                           then
                             first_reason (scan inherited) arguments
                           else SOME
                             "automatic:non-constant/non-variable-rator"
                         end)))
    in first_reason (scan []) (assumptions @ [goal]) end

  fun select_regime known_finite dialect goal =
    let
      val recent = Array.array (4,NONE)
      val next = ref 0
      val branches = Array.array (127,NONE)
      fun same_scope (left,right) =
        Portable.pointer_eq (left,right) orelse
        ListPair.allEq Portable.pointer_eq (left,right)
      (* Retain likely expensive branches across intervening scans. Both
         caches use exact term identity and the inherited selector scope. *)
      fun memoize inherited current compute =
        if known_finite current then NONE
        else let
          fun matches (term,scope,_) =
            Portable.pointer_eq (term,current) andalso
            same_scope (scope,inherited)
          fun present NONE = false
            | present (SOME entry) = matches entry
          fun ordinary () =
            case Array.find present recent of
              SOME (SOME (_,_,reason)) => reason
            | _ =>
                let val reason = compute ()
                    val offset = !next
                    val _ = Array.update
                      (recent,offset,SOME (current,inherited,reason))
                    val _ = next := (offset + 1) mod Array.length recent
                in reason end
        in
          if Term.is_comb current then
            let val (operator,argument) = Term.dest_comb current
            in
              (* Preserve the tail call down ordinary unary spines. *)
              if not (Term.is_comb operator) then compute ()
              else if Term.is_comb (Term.rand operator) andalso
                      Term.is_comb argument then
                let
                  val bucket = SmtReplayImport.pointer_bucket 2
                    (Array.length branches) current
                  fun save () =
                    let val reason = compute ()
                        val _ = Array.update (branches,bucket,
                          SOME (current,inherited,reason))
                    in reason end
                in case Array.sub (branches,bucket) of
                    SOME (entry as (_,_,reason)) =>
                      if matches entry then reason else save ()
                  | NONE => save ()
                end
              else ordinary ()
            end
          else ordinary ()
        end
    in
      case goal_ho_reason memoize goal of
        NONE => (FirstOrder, "automatic:no-ho-trigger")
      | SOME reason => (HigherOrder dialect, reason)
    end

  (* Returns the selected translation and SMT-LIB text for the input goal;
     the conclusion is negated before emission.  A term-dictionary integer is
     the occurrence arity in FirstOrder.  HigherOrder uses a constant's
     declared rank, or zero for a function-valued variable, so partial and
     full applications share one symbol. *)
  fun outbound_select_logic_with_uf regime has_nonnullary_uf
      (policy:logic_selection_policy) features =
    let
      val (feature_logic, feature_reason) =
        infer_logic_from_features_for_regime regime has_nonnullary_uf features
      (* Z3's array-lambda extension is accepted uniformly under ALL, while
       narrower FO array logics reject lambda as quantified syntax on some
       supported Z3 versions.  The C1 replay corpus also uses ALL, so keeping
       that logic in the translation record gives proof parsing the same broad
       dictionaries as the solver.  Caller overrides still take precedence. *)
      val (inferred_logic, reason) =
        case regime of
          HigherOrder Z3LambdaArray =>
            ("ALL", "Z3 array-lambda lowering requires logic ALL; " ^
              feature_reason)
        | _ => (feature_logic, feature_reason)
      val (selected_logic, reason) =
        case policy {features = features, inferred_logic = inferred_logic,
                     reason = reason} of
          NONE => (inferred_logic, reason)
        | SOME {logic, reason} => (logic, reason)
    in {logic=selected_logic,reason=reason} end

  (* Only command assembly is parameterized. Semantic translation remains
     the existing shared dispatcher; declarations stay interleaved with
     their assertion, with identical native chunk and byte order. *)
  fun outbound_query_script {logic, assertions} =
    let
      val set_logic = "(set-logic " ^ logic ^ ")\n"
      val source = "(set-info :source |Automatically generated " ^
        "from HOL4 by SmtLib.goal_to_SmtLib.\n"
      val copyright =
        "Copyright (c) 2011 Tjark Weber. All rights reserved.|)\n"
      val version = "(set-info :smt-lib-version 2.7)\n"
      fun assertion ((declarations, expression), reversed) =
        ("(assert " ^ expression ^ ")\n") ::
          List.revAppend (declarations, reversed)
      val body = List.foldl assertion
        [version, copyright, source, set_logic] assertions
    in
      List.rev ("(check-sat)\n" :: body)
    end

  fun goal_to_SmtLib_aux_inner dialect
      apply_operator
      (policy : logic_selection_policy) target emit_sequences
      inventory scoped refused (goal as (original_ts, t))
      : translation * string list =
  let
    val _ = current_native_sequence_emission () := emit_sequences
    val _ = current_generated_forall_emissions () := 0
    val _ = emitted_term_sorts () := []
    val _ = generated_array_definitions () := []
    val _ = emitted_datatypes () := []
    val roots = t :: original_ts
    val ((set_terms,set_parameters),(bag_terms,bag_parameters)) =
      query_collection_closure dialect scoped roots inventory
    val marked_sets = Redblackset.addList (empty_marked_terms, set_terms)
    val marked_bags = Redblackset.addList (empty_marked_terms, bag_terms)
    val subterms = Susp.force inventory
    fun computed_applications marked =
      if Redblackset.isEmpty marked then []
      else CollectionApplications.computed_applications declared_const_arity
        (fn term => Redblackset.member (marked, term)) subterms
    val computed_set_applications = computed_applications marked_sets
    val computed_bag_applications = computed_applications marked_bags
    (* Keep lexical binder context separate from the supplied inventory. *)
    fun bound_collection_application check_marked_results marked roots =
      not (Redblackset.isEmpty marked) andalso
      CollectionApplications.has_bound_application declared_const_arity
        {check_marked_results=check_marked_results}
        (fn tm => Redblackset.member (marked, tm)) roots
    val bound_set = bound_collection_application false marked_sets
    val cvc5 = case target of SOME {solver="cvc5",...} => true | _ => false
    val {choose_backends,card_refusal,finite_set_term,finite_bag_term,...} =
      if cvc5 then new_term_backend_selection ()
      else uncached_term_backend_selection
    val refused_indices = Redblackset.addList
      (Redblackset.empty Int.compare, refused)
    val dropping = dropping_untranslatable ()
    val indexed_assumptions = Lib.mapi (fn i => fn tm => (i, tm)) original_ts
    (* dropping, cvc5's refusal of a bound function over a collection is
       about the conclusion only; an assumption with one is left out *)
    val bound_roots = if dropping then [t] else roots
    fun reject_bound check =
      if cvc5 andalso check bound_roots then
        raise ERR "goal_to_SmtLib_aux_inner"
          "higher-order cvc5 functions over Sets or Bags are unsupported"
      else ()
    val _ = reject_bound bound_set
    val backends as {set_backend=backend,bag_backend} =
      choose_backends cvc5
        {goal=goal,sets=set_terms,bags=bag_terms,
         computed_set=not (null computed_set_applications),
         computed_bag=not (null computed_bag_applications)}
    (* A native literal's representation also flows to its lexical aliases.
       Do not propagate this evidence through shared symbol positions. *)
    val marked_bags =
      if bag_backend = CVC5NativeBag then
        let val literal_result = bag_literal_results true scoped inventory in
          Redblackset.addList (marked_bags, List.filter
            (fn tm => is_bag_type tm andalso literal_result tm) subterms)
        end
      else marked_bags
    val bound_bag = bound_collection_application true marked_bags
    val _ = reject_bound bound_bag
    val raw_numbers =
      raw_num_terms (fn tm => Redblackset.member (marked_bags, tm)) roots
    val _ =
      case card_refusal backends bound_roots of
        SOME message => raise ERR "goal_to_SmtLib_aux_inner" message
      | NONE => ()
    fun left_out (index, tm) =
      Redblackset.member (refused_indices, index) orelse
      (dropping andalso cvc5 andalso
       (bound_set [tm] orelse bound_bag [tm] orelse
        Option.isSome (card_refusal backends [tm])))
    val _ = current_set_backend () := backend
    val _ = current_set_terms () := marked_sets
    val _ = current_raw_num_terms () := raw_numbers
    val _ = current_bag_backend () := bag_backend
    val _ = current_bag_terms () := marked_bags
    (* Finiteness is a semantic fact of cvc5's native finite collection
       models, including beneath Boolean connectives. Fold it at emission
       without changing the source terms used as collection keys. *)
    val native_finiteness =
      backend = CVC5NativeSet orelse bag_backend = CVC5NativeBag
    val known_finite =
      if not native_finiteness then Lib.K false
      else
        let
          val finite_sets = List.mapPartial finite_set_hypothesis original_ts
          val finite_bags = List.mapPartial finite_bag_hypothesis original_ts
        in fn tm =>
          Term.is_comb tm andalso
          let val (head, collection) = Term.dest_comb tm in
            (backend = CVC5NativeSet andalso
             same_const pred_setSyntax.finite_tm head andalso
             finite_set_term finite_sets collection) orelse
            (bag_backend = CVC5NativeBag andalso
             same_const finite_bag_tm head andalso
             finite_bag_term finite_bags collection)
          end
        end
    (* Opaque injected strings and floats are declared by their whole image.
       Fold proved FINITE leaves inside these atomic keys too, so an otherwise
       independent image is not keyed by a quantified variable. Do not apply
       this rewriting to terms translated as collections or applications. *)
    val normalize_image =
      if not native_finiteness then Lib.I
      else
        let
          val images = SmtPointerTable.new
            {hint = SmtReplayImport.pointer_code 4, initial = 31,
             plateau = 4093}
          fun fold_image tm =
            case SmtPointerTable.lookup images tm of
              SOME result => result
            | NONE =>
                let val result = fold tm
                    val _ = SmtPointerTable.insert images tm result
                in result end
          and fold tm =
            if known_finite tm then boolSyntax.T
            else if Term.is_comb tm then
              let
                val (rator, rand) = Term.dest_comb tm
                val rator' = fold_image rator
                val rand' = fold_image rand
              in
                if Portable.pointer_eq (rator,rator') andalso
                   Portable.pointer_eq (rand,rand') then tm
                else Term.mk_comb (rator',rand')
              end
            else if Term.is_abs tm then
              let val (var, body) = Term.dest_abs tm
                  val body' = fold_image body
              in
                if Portable.pointer_eq (body,body') then tm
                else Term.mk_abs (var,body')
              end
            else tm
        in fold_image end
    (* Closed images of atoms can stand for independent values. If an image
       has a structured source and there are two distinct sources, keep the
       arguments of that injection so equal sources have equal images. *)
    fun preserve_applications is_image = Susp.delay (fn () =>
      let
        val first = ref NONE
        val structured = ref false
        val distinct = ref false
        fun visit tm =
          if not (is_image tm) then false
          else
            let val source = Term.rand (normalize_image tm) in
              if stringSyntax.is_string_literal source then false
              else
                (structured := (!structured orelse
                   Term.is_comb source orelse Term.is_abs source);
                 (case !first of
                    NONE => first := SOME source
                  | SOME other => distinct := (!distinct orelse
                      not (Term.aconv source other)));
                 !structured andalso !distinct)
            end
      in List.exists visit subterms end)
    val mixed_strings = Susp.delay (fn () => List.exists (fn tm =>
      Term.is_comb tm andalso same_const (Term.rator tm) string_project_tm)
      subterms)
    val string_applications = preserve_applications is_injected_string
    val float_applications = preserve_applications is_injected_float
    fun abstract_image bounds tm =
      let
        val image = normalize_image tm
        val argument = Term.rand image
        val applications =
          if is_injected_string tm then string_applications
          else float_applications
      in
        if (is_injected_string tm andalso Susp.force mixed_strings) orelse
           Susp.force applications orelse
           List.exists (fn v => Option.isSome (Redblackmap.peek (bounds, v)))
             (Term.free_vars argument)
        then raise ERR "translate_term" "dependent carrier image"
        else image
      end
    val pairs = List.filter (fn (_, tm) =>
      not (backend = CVC5NativeSet andalso
           Option.isSome (finite_set_hypothesis tm)) andalso
      not (bag_backend = CVC5NativeBag andalso
           Option.isSome (finite_bag_hypothesis tm))) indexed_assumptions
    val preflight = List.map (fn pair =>
      (dropping andalso left_out pair, pair)) pairs
    fun sent_assumptions pairs =
      List.mapPartial (fn (excluded, (_, tm)) =>
        if excluded then NONE else SOME tm) pairs
    val ts =
      if dialect = Standard27 andalso dropping then sent_assumptions preflight
      else List.map #2 pairs
    val (regime, regime_reason) = select_regime known_finite dialect (ts, t)
    val higher_standard = regime = HigherOrder Standard27
    fun contextual_head head =
      Term.is_var head orelse
      (Term.is_const head andalso declared_const_arity head = 0 andalso
       collection_symbol head)
    fun is_collection tm = is_marked_set_term tm orelse is_marked_bag_term tm
    val signatures =
      if higher_standard andalso
         (not (null set_terms andalso null bag_terms) orelse
          bag_backend = CVC5NativeBag) then
        CollectionApplications.contextual_signatures
          {is_head=contextual_head, is_collection=is_collection,
           abstraction_children=parsed_bag_literal_children dialect,
           skip_term=known_finite} (t :: ts)
      else empty_contextual_signatures
    val _ = current_contextual_signatures () := signatures
    val parameters = set_parameters @ bag_parameters @
      computed_set_applications @ computed_bag_applications
    val _ = current_collection_function_arguments () :=
      index_collection_function_arguments
        (if higher_standard then
           List.filter (not o contextual_head o #1) parameters
         else parameters)
    val tydict = Redblackmap.mkDict Type.compare
    val tmdict = Redblackmap.mkDict
      (Lib.pair_compare (Term.compare, Int.compare))
    val bounds = Redblackmap.mkDict Term.compare
    val _ = current_translation_failures () := no_translation_failures
    val _ = current_eta_expansions () := []
    fun translate (acc, tm) =
      let
        val (acc, (declarations, expression)) =
          translate_term known_finite (abstract_image,
            fn () => Susp.force mixed_strings)
            (case target of SOME {solver="Z3",...} => true | _ => false)
            regime apply_operator
            (acc, (bounds, tm))
      in
        (* Keep each declaration and assertion in its original query chunk. *)
        let val (doc,sort) = expression
            val _ = if cvc5 andalso sort <> Sort ("Bool",[]) then
              raise ERR "translate_term" "non-Boolean assertion"
              else ()
        in (acc, (List.map render_output declarations, render_output doc)) end
      end
      handle NestedTranslation e => raise e
    (* Dropping, an assumption that fails to translate leaves the
       accumulator and the emission cells as they were before it.  No
       reachable input is known that changes a cell before failing. *)
    fun translate_assumption ((acc, kept, dropped), (index, tm)) =
      let
        val restorers = [
          save_cell (current_generated_forall_emissions ()),
          save_cell (emitted_term_sorts ()),
          save_cell (generated_array_definitions ()),
          save_cell (emitted_datatypes ()),
          save_cell (current_eta_expansions ()),
          save_cell (current_translation_failures ())
        ]
      in
        let val (acc', smtlib) = translate (acc, tm)
        in (acc', (tm, smtlib) :: kept, dropped) end
        handle Feedback.HOL_ERR _ =>
                 (restore_cells restorers; (acc, kept, index :: dropped))
             | NestedTranslation _ =>
                 (restore_cells restorers; (acc, kept, index :: dropped))
      end
    val (acc, ts, smtlibs, dropped) =
      if dropping then
        let
          val (acc, kept, dropped) =
            List.foldl (fn ((excluded, pair as (index, _)),
                            state as (acc, kept, dropped)) =>
                if excluded then (acc, kept, index :: dropped)
                else translate_assumption (state, pair))
              ((tydict, tmdict), [], []) preflight
          val (ts, smtlibs) = ListPair.unzip (List.rev kept)
        in (acc, ts, smtlibs, List.rev dropped) end
      else
        let val (acc, smtlibs) = Lib.foldl_map translate ((tydict, tmdict), ts)
        in (acc, ts, smtlibs, []) end
    val denied = boolSyntax.mk_neg t
    val (acc, negated) = translate (acc, denied)
    val terms = ts @ [denied]
    val smtlibs = smtlibs @ [negated]
    val (tydict, typed_terms) = acc
    val tmdict = Redblackmap.map (fn (_, (name,_)) => name) typed_terms
    val features =
      infer_features known_finite regime terms tydict tmdict
    (* QF_AX allows constants and free sorts, but no non-nullary UF. *)
    val has_nonnullary_uf = Redblackmap.existsi
      (fn ((_,arity),_) => arity > 0) tmdict
    val {logic=selected_logic,reason} =
      outbound_select_logic_with_uf regime has_nonnullary_uf policy features
    (* Metadata is public lazily, so retain the query's collection state for
       its eventual construction instead of consulting the restored ambient
       state. *)
    val record_sequence_emission = !(current_native_sequence_emission ())
    val record_generated_forall_emissions =
      !(current_generated_forall_emissions ())
    val record_set_backend = !(current_set_backend ())
    val record_bag_backend = !(current_bag_backend ())
    val recorded_sorts = emitted_sort_lookup (!(emitted_term_sorts ()))
    val datatype_records = emitted_datatype_records tydict
      (fn () => List.concat (List.map Lib.fst smtlibs))
    fun records () =
      let
        val restorers = [
          save_cell (current_native_sequence_emission ()),
          save_cell (current_generated_forall_emissions ()),
          save_cell (current_set_backend ()),
          save_cell (current_bag_backend ())
        ]
        fun work () =
          (current_native_sequence_emission () := record_sequence_emission;
           current_generated_forall_emissions () :=
             record_generated_forall_emissions;
           current_set_backend () := record_set_backend;
           current_bag_backend () := record_bag_backend;
           build_translation_records known_finite
             regime regime_reason terms selected_logic reason
             features tydict tmdict datatype_records
             recorded_sorts)
        fun restore () = restore_cells restorers
      in
        Portable.finally restore work ()
      end
    val saved_records = Portable.HOLSusp.delay records
    (* An emitted set operator in the declaration dictionary is opaque.
       Native Set arguments already have their set semantics at use sites. *)
    fun only_native_sets () =
      record_set_backend = CVC5NativeSet andalso null dropped andalso
      not (Redblackmap.existsi
        (fn ((tm,_),_) => Term.is_const tm andalso
          (#Thy (Term.dest_thy_const tm) = "pred_set" orelse
           same_const tm pred_setSyntax.in_tm)) tmdict)
    val translation = {logic = selected_logic, regime = regime,
      tydict = tydict, tmdict = tmdict,
      bag_array_sorts =
        if record_bag_backend = CVC5ArrayBag andalso
           not (Redblackset.isEmpty (!(current_bag_terms ()))) then
          SOME recorded_sorts
        else NONE,
      generated_array_definitions = List.rev (!(generated_array_definitions ())),
      only_native_sets = only_native_sets,
      records = fn () => Portable.HOLSusp.force saved_records,
      dropped = dropped}
  in
    (translation,outbound_query_script
      {logic=selected_logic,assertions=smtlibs})
  end

  fun with_saved_translation_context work =
  let
    val restorers = [
      save_cell (current_native_sequence_emission ()),
      save_cell (current_generated_forall_emissions ()),
      save_cell (emitted_term_sorts ()),
      save_cell (generated_array_definitions ()),
      save_cell (emitted_datatypes ()),
      save_cell (current_set_backend ()),
      save_cell (current_set_terms ()),
      save_cell (current_raw_num_terms ()),
      save_cell (current_bag_backend ()),
      save_cell (current_bag_terms ()),
      save_cell (current_collection_function_arguments ()),
      save_cell (current_contextual_signatures ()),
      save_cell (current_translation_failures ()),
      save_cell (current_eta_expansions ()),
      save_cell (current_type_names ())
    ]
    fun restore () = restore_cells restorers
  in
    Portable.finally restore
      (fn () =>
        (current_type_names () := SOME (ref NONE);
         work ())) ()
  end

  fun num_binder_to_int_once_conv tm =
  let
    fun is_num_var v = Type.compare (Term.type_of v, numSyntax.num) = EQUAL
    fun is_bag_var v =
      case Lib.total Type.dom_rng (Term.type_of v) of
        SOME (_, rng) => Type.compare (rng, numSyntax.num) = EQUAL
      | NONE => false
    val is_num_forall =
      boolSyntax.is_forall tm andalso
      is_num_var (Lib.fst (boolSyntax.dest_forall tm))
    val is_num_exists =
      boolSyntax.is_exists tm andalso
      is_num_var (Lib.fst (boolSyntax.dest_exists tm))
    val is_bag_forall =
      boolSyntax.is_forall tm andalso
      is_bag_var (Lib.fst (boolSyntax.dest_forall tm))
    val is_bag_exists =
      boolSyntax.is_exists tm andalso
      is_bag_var (Lib.fst (boolSyntax.dest_exists tm))
  in
    if is_num_forall then
      Conv.HO_REWR_CONV HolSmtTheory.NUM_FORALL_TO_INT tm
    else if is_num_exists then
      Conv.HO_REWR_CONV HolSmtTheory.NUM_EXISTS_TO_INT tm
    else if is_bag_forall then
      Conv.HO_REWR_CONV HolSmtTheory.BAG_FORALL_TO_INT tm
    else if is_bag_exists then
      Conv.HO_REWR_CONV HolSmtTheory.BAG_EXISTS_TO_INT tm
    else
      Conv.NO_CONV tm
  end

  fun NUM_BINDERS_TO_INT_CONV tm =
    (* TOP_DEPTH_CONV uses SUB_CONV/ABS_CONV, so surviving first-class
       abstractions are traversed as well as quantifier binders. *)
    Conv.THENC
      (Conv.TOP_DEPTH_CONV num_binder_to_int_once_conv,
       Conv.TOP_DEPTH_CONV Thm.BETA_CONV) tm
    handle Conv.UNCHANGED => Thm.REFL tm

  (* A bare occurrence of f fixes the minimum at zero. An abstraction
     that binds f shadows it in the body but not in application arguments. *)
  fun minimum_occurrence_arity f limit tm =
  let
    fun scan 0 _ = 0
      | scan bound tm =
          let
            val (head, args) = boolSyntax.strip_comb tm
            val here =
              if Term.term_eq head f then Int.min (bound, List.length args)
              else if Term.is_abs head then
                let val (bv, body) = Term.dest_abs head
                in if Term.term_eq bv f then bound else scan bound body end
              else bound
          in scan_args here args end
    and scan_args 0 _ = 0
      | scan_args bound [] = bound
      | scan_args bound (arg :: rest) = scan_args (scan bound arg) rest
  in scan limit tm end

  fun num_transfer_round_trip (g, lift, unlift) =
    Conv.EVERY_CONV [Conv.DEPTH_CONV Thm.BETA_CONV,
      Rewrite.PURE_REWRITE_CONV [integerTheory.NUM_OF_INT],
      Conv.DEPTH_CONV Drule.ETA_CONV]
    (Term.subst [{redex = g, residue = unlift}] lift)

  (* An encoding is onto when lifting its inverse returns the source
     function. Transport the quantified body using that checked equation. *)
  fun quantified_num_transfer tm (f, body) (encoding as (g, lift, unlift)) =
  let
    val universal = boolSyntax.is_forall tm
    val round_trip = num_transfer_round_trip encoding
    val _ = Term.term_eq (boolSyntax.rhs (Thm.concl round_trip)) f orelse
      raise ERR "quantified_num_transfer" "round trip"
    val v = Term.genvar (Term.type_of f)
    val template = Term.subst [{redex = f, residue = v}] body
    val lifted_body = Term.subst [{redex = f, residue = lift}] body
    val tm' = (if universal then boolSyntax.mk_forall
      else boolSyntax.mk_exists) (g, lifted_body)
    (* body[lift[unlift/g]/f] |- body and back *)
    fun unlift_rule th =
      Thm.SUBST [{redex = v, residue = round_trip}] template th
    fun lift_rule th =
      Thm.SUBST [{redex = v, residue = Thm.SYM round_trip}] template th
    val (forward, backward) =
      if universal then
        (Thm.GEN g (Thm.SPEC lift (Thm.ASSUME tm)),
         Thm.GEN f (unlift_rule (Thm.SPEC unlift (Thm.ASSUME tm'))))
      else
        (Thm.CHOOSE (f, Thm.ASSUME tm)
           (Thm.EXISTS (tm', unlift) (lift_rule (Thm.ASSUME body))),
         Thm.CHOOSE (g, Thm.ASSUME tm')
           (Thm.EXISTS (tm, lift) (Thm.ASSUME lifted_body)))
  in
    Drule.IMP_ANTISYM_RULE (Thm.DISCH tm forward) (Thm.DISCH tm' backward)
  end

  (* Relativizes the num arguments of a bound function variable f: of its
     first k argument types, k the fewest arguments any occurrence of f
     takes, those that are num become int.  So
       (!f. P f) <=> (!g. P (\xs. g ys))
     with ys the xs, &x for each num one.  The inverse \zs. f ws (Num z
     for each lifted one) proves the reverse direction by NUM_OF_INT.  A
     bare occurrence of f (a set passed whole, say) leaves it alone, so
     beta-reduction leaves no lifting abstraction behind. *)
  fun num_args_to_int_once_conv tm =
  let
    val universal = boolSyntax.is_forall tm
    val (f, body) =
      if universal then boolSyntax.dest_forall tm
      else boolSyntax.dest_exists tm
    fun is_num ty = Type.compare (ty, numSyntax.num) = EQUAL
    val (arg_tys, rng) = boolSyntax.strip_fun (Term.type_of f)
    val _ = List.exists is_num arg_tys orelse
      raise ERR "num_args_to_int_once_conv" "no num argument"
    val k = minimum_occurrence_arity f (List.length arg_tys) body
    val (lifted, rest) = Lib.split_after k arg_tys
    val _ = List.exists is_num lifted orelse
      raise ERR "num_args_to_int_once_conv" "no applied num argument"
    val int_tys =
      List.map (fn ty => if is_num ty then intSyntax.int_ty else ty) lifted
    val g = Term.variant (Term.free_vars tm)
      (Term.mk_var (Lib.fst (Term.dest_var f),
         boolSyntax.list_mk_fun (int_tys, boolSyntax.list_mk_fun (rest, rng))))
    val xs = List.map Term.genvar lifted
    val zs = List.map Term.genvar int_tys
    val lift = boolSyntax.list_mk_abs (xs, Term.list_mk_comb (g,
      List.map (fn x =>
        if is_num (Term.type_of x) then intSyntax.mk_injected x else x) xs))
    val unlift = boolSyntax.list_mk_abs (zs, Term.list_mk_comb (f,
      ListPair.map (fn (z, ty) =>
        if is_num ty then intSyntax.mk_Num z else z) (zs, lifted)))
  in quantified_num_transfer tm (f,body) (g,lift,unlift) end

  fun NUM_ARGS_TO_INT_CONV tm =
    Conv.THENC
      (Conv.TOP_DEPTH_CONV num_args_to_int_once_conv,
       Conv.TOP_DEPTH_CONV Thm.BETA_CONV) tm
    handle Conv.UNCHANGED => Thm.REFL tm

  val REAL_POW_3 = HolSmtTheory.REAL_POW_3

  (* Unfold a real power with an arbitrary numeral exponent.  The recursive
     equations only syntactically match zero/SUC, whereas HOL numerals are
     binary terms; specialize the step equation to the predecessor and reduce
     that numeral before descending into the remaining power. *)
  fun REAL_POW_NUMERAL_CONV tm =
  let
    val (rator, args) = boolSyntax.strip_comb tm
    val _ =
      if Term.same_const rator realSyntax.exp_tm then ()
      else raise Conv.UNCHANGED
    val (x, n) = Lib.pair_of_list args
    val n = numSyntax.dest_numeral n
    val th =
      if n = Arbnum.zero then
        Thm.SPEC x (Thm.CONJUNCT1 realTheory.pow)
      else
        numLib.REDUCE_RULE
          (Thm.SPEC (numSyntax.mk_numeral (Arbnum.- (n, Arbnum.one)))
            (Thm.SPEC x (Thm.CONJUNCT2 realTheory.pow)))
    val rhs = boolSyntax.rhs (Thm.concl th)
    val rhs_th = Conv.DEPTH_CONV REAL_POW_NUMERAL_CONV rhs
      handle Conv.UNCHANGED => Thm.REFL rhs
  in
    Thm.TRANS th rhs_th
  end

  (* Discharge a positive real power with a concrete base before its symbolic
     nat exponent reaches the serializer.  This uses the general REAL_POW_LT
     theorem; only its closed arithmetic side-goal is evaluated here. *)
  fun REAL_POW_POS_LITERAL_CONV tm =
  let
    val (rel, args) = boolSyntax.strip_comb tm
    val _ =
      if Term.same_const rel realSyntax.less_tm then ()
      else raise Conv.UNCHANGED
    val (zero, pow_tm) = Lib.pair_of_list args
    val (pow_const, pow_args) = boolSyntax.strip_comb pow_tm
    val _ =
      if Term.same_const pow_const realSyntax.exp_tm then ()
      else raise Conv.UNCHANGED
    val (base, exponent) = Lib.pair_of_list pow_args
    val positive =
      Tactical.TAC_PROOF
        (([], realSyntax.mk_less (zero, base)),
         Tactical.THEN
           (simpLib.SIMP_TAC pureSimps.pure_ss
             [Conv.GSYM intrealTheory.real_of_int_num,
              intrealTheory.real_of_int_lt],
            intLib.ARITH_TAC))
    val pow_positive =
      Thm.MP
        (Thm.SPEC exponent (Thm.SPEC base realTheory.REAL_POW_LT)) positive
    val _ =
      if Term.aconv (Thm.concl pow_positive) tm then ()
      else raise Conv.UNCHANGED
  in
    Drule.EQT_INTRO pow_positive
  end
  handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED

  fun thm_rhs_is_true th =
  let
    val (_, rhs) = boolSyntax.dest_eq (Thm.concl th)
  in
    Term.aconv rhs boolSyntax.T
  end

  fun INT_DIVIDES_LITERAL_MOD_CONV tm =
  let
    val (divisor, _) = intSyntax.dest_divides tm
    val zero = intSyntax.term_of_int Arbint.zero
    val _ =
      if intSyntax.is_int_literal divisor then ()
      else raise ERR "INT_DIVIDES_LITERAL_MOD_CONV" "non-literal divisor"
    val pos_th =
      simpLib.SIMP_CONV intLib.int_ss []
        (intSyntax.mk_less (zero, divisor))
    val _ =
      if thm_rhs_is_true pos_th then ()
      else raise ERR "INT_DIVIDES_LITERAL_MOD_CONV" "non-positive divisor"
    val nz_th =
      simpLib.SIMP_CONV intLib.int_ss []
        (boolSyntax.mk_neg (boolSyntax.mk_eq (divisor, zero)))
    val z_th =
      simpLib.SIMP_CONV intLib.int_ss []
        (boolSyntax.mk_eq (divisor, zero))
  in
    Conv.THENC
      (Conv.REWR_CONV integerTheory.INT_DIVIDES_MOD0,
       simpLib.SIMP_CONV pureSimps.pure_ss [
         pos_th, nz_th, z_th, integerTheory.INT_MOD_EMOD,
         boolTheory.COND_CLAUSES, boolTheory.AND_CLAUSES,
         boolTheory.OR_CLAUSES
       ]) tm
  end

  val num_transfer_rewrites = SmtLib_NumericStock.rewrites

  (* 0 <= i ==> body  or  0 <= i /\ body: an argument &Num i of a function
     variable in body becomes i by NUM_TO_INT_GUARDED under the guard,
     before the total &Num i = ABS i rewrite would turn it into an
     if-then-else.  Other occurrences of &Num i keep the total encoding:
     cancelling only the int side of real_of_int (&n) = &n would leave a
     rewrite that the solvers' goal simplification loops on. *)
  fun guarded_num_cancel_conv tm =
  let
    val is_imp = boolSyntax.is_imp_only tm
    val (guard, body) =
      if is_imp then boolSyntax.dest_imp tm else boolSyntax.dest_conj tm
    val (zero, i) = intSyntax.dest_leq guard
    val _ = Term.is_var i andalso Term.term_eq zero intSyntax.zero_tm orelse
      raise ERR "guarded_num_cancel_conv" "no guard"
    val cancel = Thm.MP (Thm.SPEC i HolSmtTheory.NUM_TO_INT_GUARDED)
      (Thm.ASSUME guard)
    (* the arguments of a function variable's application *)
    fun arguments_conv t =
      if Term.is_comb t andalso
         Term.is_var (Lib.fst (boolSyntax.strip_comb t)) then
        Conv.THENC (Conv.RATOR_CONV arguments_conv,
          Conv.RAND_CONV (Conv.TRY_CONV (Conv.REWR_CONV cancel))) t
      else raise Conv.UNCHANGED
    (* guard |- body = body' *)
    val body_eq = Conv.DEPTH_CONV arguments_conv body
  in
    if is_imp then
      Drule.MATCH_MP boolTheory.IMP_CONG
        (Thm.CONJ (Thm.REFL guard) (Thm.DISCH guard body_eq))
    else
      Drule.MATCH_MP boolTheory.AND_CONG
        (Thm.CONJ (Thm.DISCH body (Thm.REFL guard))
           (Thm.DISCH guard body_eq))
  end

  (* Argument lifting goes first: it then sees each function variable as
     the goal binds it, so a bag's fresh codomain binder, whose occurrences
     are all applied, is never lifted in place of a bare original.  The
     guarded cancellation turns a lifted argument g (&Num i) into g i. *)
  fun NUM_TO_INT_CONV tm =
    Conv.EVERY_CONV
      [NUM_ARGS_TO_INT_CONV, NUM_BINDERS_TO_INT_CONV,
       Conv.DEPTH_CONV guarded_num_cancel_conv,
       simpLib.SIMP_CONV pureSimps.pure_ss num_transfer_rewrites] tm
    handle Conv.UNCHANGED => Thm.REFL tm

  (* Mixed word goals retain HOL num. Give their numerals an integer image
     without rewriting the literal indices consumed by native operators. *)
  fun NUMERAL_TO_INT_CONV tm =
  let
    val (head, arguments) = boolSyntax.strip_comb tm
    val indexed = List.exists (same_const head)
      [wordsSyntax.word_extract_tm, wordsSyntax.word_replicate_tm,
       wordsSyntax.word_rol_tm, wordsSyntax.word_ror_tm, smtstr_char_tm,
       smtstring_const "reglan_power", smtstring_const "reglan_loop"]
  in
    if intSyntax.is_int_literal tm orelse ratSyntax.is_literal tm orelse
       realSyntax.is_real_literal tm orelse wordsSyntax.is_word_literal tm
       orelse Lib.can native_string_literal tm then
      raise Conv.UNCHANGED
    else if indexed then
      let
        fun operand argument =
          if numSyntax.is_numeral argument then Thm.REFL argument
          else NUMERAL_TO_INT_CONV argument
            handle Conv.UNCHANGED => Thm.REFL argument
      in
        List.foldl (fn (argument, theorem) =>
          Thm.MK_COMB (theorem, operand argument)) (Thm.REFL head) arguments
      end
    else if numSyntax.is_numeral tm then
      Thm.SYM (Thm.SPEC tm integerTheory.NUM_OF_INT)
    else
      Conv.SUB_CONV NUMERAL_TO_INT_CONV tm
  end

  type native_float_transfer_info = {
    surface : string list,
    theorem : Thm.thm
  }

  (* The complete audited surface of the native binary_ieee transfer kit.
     Keep names and proofs together so extending preprocessing cannot silently
     outrun its coverage record. *)
  val native_float_transfer_infos : native_float_transfer_info list = [
    {surface = ["float record constructor"],
     theorem = smtfloatTheory.native_float_bits_transfer},
    {surface = ["universal float binder"],
     theorem = smtfloatTheory.native_float_forall_transfer},
    {surface = ["existential float binder"],
     theorem = smtfloatTheory.native_float_exists_transfer},
    {surface = ["float_plus_zero", "float_minus_zero",
                "float_plus_infinity", "float_minus_infinity",
                "float_some_qnan"],
     theorem = smtfloatTheory.native_float_special_transfer},
    {surface = ["float_is_nan", "float_is_infinite", "float_is_normal",
                "float_is_subnormal", "float_is_zero"],
     theorem = smtfloatTheory.native_float_classification_transfer},
    {surface = ["float_is_finite", "float_is_integral"],
     theorem = smtfloatTheory.native_float_finite_integral_transfer},
    {surface = ["float_is_signalling at canonical representative"],
     theorem = smtfloatTheory.native_float_signalling_transfer},
    {surface = ["negative sign predicate", "positive sign predicate"],
     theorem = smtfloatTheory.native_float_sign_transfer},
    {surface = ["float_abs"],
     theorem = smtfloatTheory.native_float_abs_transfer},
    {surface = ["float_negate"],
     theorem = smtfloatTheory.native_float_neg_transfer},
    {surface = ["float_less_than", "float_less_equal",
                "float_greater_than", "float_greater_equal",
                "float_equal", "float_unordered"],
     theorem = smtfloatTheory.native_float_comparison_transfer},
    {surface = ["float_add"],
     theorem = smtfloatTheory.native_float_add_transfer},
    {surface = ["float_sub"],
     theorem = smtfloatTheory.native_float_sub_transfer},
    {surface = ["float_mul"],
     theorem = smtfloatTheory.native_float_mul_transfer},
    {surface = ["float_div"],
     theorem = smtfloatTheory.native_float_div_transfer},
    {surface = ["float_sqrt"],
     theorem = smtfloatTheory.native_float_sqrt_transfer},
    {surface = ["float_mul_add"],
     theorem = smtfloatTheory.native_float_fma_transfer},
    {surface = ["float_to_real on finite input"],
     theorem = smtfloatTheory.native_float_to_real_transfer},
    {surface = ["float_to_ubv", "float_to_sbv"],
     theorem = smtfloatTheory.native_float_word_conversion_transfer},
    {surface = ["float_from_ieee_bv", "float_pack_ieee_bv at canon"],
     theorem = smtfloatTheory.native_float_ieee_bv_transfer},
    {surface = ["float_min"],
     theorem = smtfloatTheory.native_float_min_transfer},
    {surface = ["float_max"],
     theorem = smtfloatTheory.native_float_max_transfer},
    {surface = ["float_rem"],
     theorem = smtfloatTheory.native_float_rem_transfer},
    {surface = ["float_round with nonzero result or matching zero sign"],
     theorem = smtfloatTheory.native_float_round_transfer},
    {surface = ["real_to_float with nonzero result or matching zero sign"],
     theorem = smtfloatTheory.native_real_to_float_transfer},
    {surface = ["float_round_to_integral outside overflow, nonzero result"],
     theorem = smtfloatTheory.native_float_round_to_integral_transfer}
  ]

  val native_float_transfer_theorems =
    List.map #theorem native_float_transfer_infos

  val native_float_transfer_rewrites =
    native_float_transfer_theorems @
    [smtfloatTheory.smtfp_is_finite_expansion,
     smtfloatTheory.smtfp_unordered_expansion,
     smtfloatTheory.smtfp_is_signalling_expansion,
     smtfloatTheory.smtfp_is_integral_expansion,
     smtfloatTheory.smt_float_integral_overflow_RTZ,
     smtfloatTheory.smt_float_integral_overflow_safe,
     smtfloatTheory.smtfp_rounding_of_binary_def,
     binary_ieeeTheory.rounding_case_def]

  (* Conditional transfers must see their native guards before the general
     pass lowers those guards to the smtfp surface. *)
  val native_float_guarded_context_rewrites =
    [smtfloatTheory.native_float_to_real_guarded_transfer,
     smtfloatTheory.native_float_round_sign_guarded_transfer,
     smtfloatTheory.native_float_round_guarded_transfer,
     smtfloatTheory.native_real_to_float_sign_guarded_transfer,
     smtfloatTheory.native_real_to_float_guarded_transfer,
     smtfloatTheory.native_float_round_to_integral_guarded_transfer]

  val native_float_guarded_transfer_rewrites =
    [smtfloatTheory.native_float_to_real_transfer,
     smtfloatTheory.native_float_round_transfer,
     smtfloatTheory.native_real_to_float_transfer,
     smtfloatTheory.native_float_round_to_integral_transfer,
     smtfloatTheory.smt_float_integral_overflow_RTZ,
     smtfloatTheory.smt_float_integral_overflow_safe,
     smtfloatTheory.smtfp_rounding_of_binary_def]

  val native_float_ground_guard_transfers =
    [smtfloatTheory.native_float_round_transfer,
     smtfloatTheory.native_real_to_float_transfer]

  fun guarded_context_pattern theorem =
    let
      val (lhs, _) = boolSyntax.dest_eq
        (Lib.snd (boolSyntax.strip_imp (Thm.concl theorem)))
      val (antecedent, predicate_application) = boolSyntax.dest_imp lhs
      val (predicate, arguments) =
        boolSyntax.strip_comb predicate_application
      val _ = List.length arguments = 1 orelse
        raise ERR "guarded_context_pattern"
          "guarded transfer predicate is not unary"
    in
      (antecedent, predicate, List.hd arguments)
    end

  fun abstract_guarded_result name consequent occurrence =
    let
      val hole = Term.variant (Term.free_vars consequent)
        (Term.mk_var (name, Term.type_of occurrence))
    in
      Term.mk_abs (hole,
        Term.subst [{redex = occurrence, residue = hole}] consequent)
    end

  (* Keep the original left-to-right occurrence order. An opened binder
     introduces a new scope: an occurrence depending on its variable is
     not a free occurrence of the result in the surrounding context. *)
  fun first_guarded_occurrence select root =
    let
      fun search bound term =
        let
          val seen = Susp.delay SmtReplayCanon.new_pointer_table
          fun visit tm =
            if Term.is_comb tm orelse Term.is_abs tm then
              SmtPointerTable.memo (Susp.force seen) tm (fn () =>
                if Term.is_comb tm then
                  case select tm (fn () =>
                      not (List.exists (fn v => Term.free_in v tm) bound)) of
                    result as SOME _ => result
                  | NONE =>
                      let
                        val (operator, operand) = Term.dest_comb tm
                      in
                        case visit operator of
                          result as SOME _ => result
                        | NONE => visit operand
                      end
                else
                  let
                    val (v, body) = Term.dest_abs tm
                  in
                    search (v :: bound) body
                  end)
            else NONE
        in visit term end
    in search [] root end

  val raw_float_result_predicates =
    [binary_ieeeSyntax.is_float_to_real,
     binary_ieeeSyntax.is_float_round,
     binary_ieeeSyntax.is_real_to_float,
     binary_ieeeSyntax.is_float_round_to_integral]

  fun count_raw_float_results tm =
    let
      val seen = Susp.delay SmtReplayCanon.new_pointer_table
      fun count term =
        if Term.is_comb term orelse Term.is_abs term then
          SmtPointerTable.memo (Susp.force seen) term (fn () =>
            if Term.is_comb term then
              let
                val (operator, operand) = Term.dest_comb term
                val below = Arbnum.+ (count operator, count operand)
              in
                if List.exists (fn pred => pred term)
                     raw_float_result_predicates
                then Arbnum.plus1 below else below
              end
            else count (Term.body term))
        else Arbnum.zero
    in count tm end

  fun recognize_native_float_guarded_context tm =
    let
      fun prove proposition =
        let val evaluated = bossLib.EVAL proposition in
          if Term.aconv (boolSyntax.rhs (Thm.concl evaluated)) boolSyntax.T
          then SOME (Drule.EQT_ELIM evaluated)
          else NONE
        end

      fun prove_integral_guard guard =
        case Lib.total (Drule.PART_MATCH
            (Lib.snd o boolSyntax.dest_imp)
            smtfloatTheory.smt_float_integral_overflow_safe) guard of
          NONE => NONE
        | SOME sufficient =>
            let
              val (format, _) = boolSyntax.dest_imp (Thm.concl sufficient)
              val x = Term.rand (boolSyntax.dest_neg guard)
            in
              case prove format of
                SOME safe => SOME (Thm.MP sufficient safe)
              | NONE =>
                  if smtfloatLib.is_ground_float x then prove guard
                  else NONE
            end

      fun instantiate theorem match =
        Drule.INST_TY_TERM match theorem

      fun guarded_implication antecedent consequent theorem =
        let
          val (guard_pattern, predicate, raw_pattern) =
            guarded_context_pattern theorem

          fun abstract matched occurrence =
            let
              val (_, hole, _) = guarded_context_pattern matched
              val context = abstract_guarded_result "guarded_float_result"
                consequent occurrence
            in
              Conv.CONV_RULE (Conv.BINOP_CONV (Conv.RAND_CONV Thm.BETA_CONV))
                (Thm.INST [{redex = hole, residue = context}] matched)
            end

          fun find guard_match =
            let
              val fresh = Term.genvar (Term.type_of predicate)
              val theorem =
                Thm.INST [{redex = predicate, residue = fresh}] theorem
            in
              case Lib.total boolSyntax.dest_imp (Thm.concl theorem) of
                SOME _ =>
                  (* The integral guard fixes the mode and operand.
                     Discharge safety before looking at the consequent. *)
                  let
                    val matched = instantiate theorem guard_match
                    val (safety, _) = boolSyntax.dest_imp (Thm.concl matched)
                    val (_, _, raw_result) = guarded_context_pattern matched
                  in
                    case prove_integral_guard safety of
                      NONE => NONE
                    | SOME safe =>
                        first_guarded_occurrence (fn occurrence => fn free =>
                          if Term.aconv raw_result occurrence andalso free ()
                          then SOME (abstract (Thm.MP matched safe) occurrence)
                          else NONE) consequent
                  end
              | NONE =>
                  (* A sign guard alone may leave some result parameters
                     unspecified. Fix those at a matching free occurrence. *)
                  first_guarded_occurrence (fn occurrence => fn free =>
                    if FCNet.can_match_term raw_pattern occurrence then
                      let
                        val matched = instantiate theorem
                          (Term.match_term raw_pattern occurrence)
                        val (guard, _, _) = guarded_context_pattern matched
                      in
                        if Term.aconv guard antecedent andalso free ()
                        then SOME (abstract matched occurrence)
                        else NONE
                      end
                    else NONE) consequent
            end
        in
          if FCNet.can_match_term guard_pattern antecedent
          then find (Term.match_term guard_pattern antecedent)
          else NONE
        end

      fun ground_instantiation theorem =
        let
          val (_, transfer) = boolSyntax.dest_imp (Thm.concl theorem)
          val pattern = boolSyntax.lhs transfer
          fun select occurrence free =
            if FCNet.can_match_term pattern occurrence then
              let
                val instantiated = instantiate theorem
                  (Term.match_term pattern occurrence)
                val (guard, _) = boolSyntax.dest_imp (Thm.concl instantiated)
              in
                if null (Term.free_vars guard) andalso free () then
                  Option.map (fn safe =>
                    let
                      val context = abstract_guarded_result
                        "ground_guarded_float_result" tm occurrence
                    in
                      Conv.CONV_RULE (Conv.BINOP_CONV Thm.BETA_CONV)
                        (Thm.AP_TERM context (Thm.MP instantiated safe))
                    end) (prove guard)
                else NONE
              end
            else NONE
        in first_guarded_occurrence select tm end

      fun first choose [] = NONE
        | first choose (theorem :: rest) =
            (case choose theorem of SOME result => SOME result
             | NONE => first choose rest)

      val implication =
        case Lib.total boolSyntax.dest_imp tm of
          NONE => NONE
        | SOME (antecedent, consequent) =>
            first (guarded_implication antecedent consequent)
              native_float_guarded_context_rewrites
    in
      case implication of
        SOME result => SOME result
      | NONE => first ground_instantiation native_float_ground_guard_transfers
    end

  fun native_float_guarded_context_match_conv_with prove tm =
    case recognize_native_float_guarded_context tm of
      NONE => raise Conv.UNCHANGED
    | SOME instantiated =>
    let
      val result = prove instantiated tm
      val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl result)
      val _ = Term.aconv lhs tm orelse
        raise ERR "native_float_guarded_context_match_conv_with"
          "admitted proof theorem has the wrong left-hand side"
      val count_before = count_raw_float_results tm
      val count_after = count_raw_float_results rhs
      val _ = Arbnum.< (count_after, count_before) orelse
        raise ERR "native_float_guarded_context_match_conv_with"
          "admitted proof theorem does not strictly reduce raw FP results"
    in
      result
    end

  fun rewrite_preprocessing_binder visit tm =
    let val (variable, body) = Term.dest_abs tm
    in Option.map (Thm.ABS variable) (visit body) end

  fun anchor_preprocessing tm theorem =
    if Portable.pointer_eq (tm, boolSyntax.lhs (Thm.concl theorem))
    then theorem else Thm.TRANS (Thm.REFL tm) theorem

  fun native_float_guarded_context_match_conv tm =
    anchor_preprocessing tm
      (native_float_guarded_context_match_conv_with Lib.K tm)

  (* Intern application spines by child ID and construct checked transport
     to the chosen representative only when a conversion uses it. *)
  fun new_application_sharer {share_abstractions, memoize} =
    let
      val atom_order =
        SmtReplayTermBridge.new_term_order_with_binder_order Term.compare ()
      val atoms = ref (Redblackmap.mkDict atom_order)
      val nodes = ref (Redblackmap.mkDict
        (Lib.pair_compare (Int.compare, Int.compare)))
      val memo_visit =
        if memoize then
          SmtPointerTable.memo (SmtReplayCanon.new_pointer_table ())
        else fn _ => fn compute => compute ()
      val defer_transport =
        if memoize then
          fn derive => let val result = Susp.delay derive
                       in fn () => Susp.force result end
        else Lib.I
      val next = ref 0
      fun fresh tm =
        let val id = !next in next := id + 1; (id, tm) end
      fun intern table key make =
        case Redblackmap.peek (!table, key) of
          SOME found => found
        | NONE =>
            let val entry = fresh (make ())
            in table := Redblackmap.insert (!table, key, entry); entry end
      fun equality tm NONE = Thm.REFL tm
        | equality _ (SOME derive) = derive ()
      fun visit tm = memo_visit tm (fn () =>
        if Term.is_comb tm then
          let
            val (operator, argument) = Term.dest_comb tm
            val ((f, fn_term), derive_fn) = visit operator
            val ((x, arg_term), derive_arg) = visit argument
            val entry as (_, representative) = intern nodes (f, x)
              (fn () => if Portable.pointer_eq (operator, fn_term) andalso
                          Portable.pointer_eq (argument, arg_term)
                        then tm else Term.mk_comb (fn_term, arg_term))
            fun transport () =
              let val theorem = Thm.MK_COMB (equality operator derive_fn,
                                            equality argument derive_arg)
              in Thm.TRANS (anchor_preprocessing tm theorem)
                   (Thm.REFL representative) end
          in (entry, if Portable.pointer_eq (tm, representative)
                     then NONE else SOME (defer_transport transport)) end
        else if Term.is_abs tm andalso not share_abstractions
        then (fresh tm, NONE)
        else
          let val entry as (_, representative) =
            intern atoms tm (fn () => tm)
          in (entry, if Portable.pointer_eq (tm, representative) then NONE
                     else SOME (defer_transport
                       (fn () => Thm.ALPHA tm representative))) end)
    in fn body =>
      let
        val ((_, representative), derive) = visit body
        fun restore theorem =
          case derive of
            NONE => theorem
          | SOME equality => Thm.TRANS (equality ()) theorem
      in (representative, restore) end
    end

  fun reshare {share_abstractions} rewrite tm =
    let
      val share = new_application_sharer
        {share_abstractions = share_abstractions,
         memoize = share_abstractions}
      val (shared, restore) = share tm
    in Option.map restore (rewrite shared) end

  fun new_shared_preprocessor node =
    SmtReplayCanon.new_shared_rewriter_with_binders
      rewrite_preprocessing_binder anchor_preprocessing
      {whole = fn _ => fn _ => NONE, node = node}

  fun continue_normalization visit theorem =
    case visit (boolSyntax.rhs (Thm.concl theorem)) of
      NONE => theorem
    | SOME rest => Thm.TRANS theorem rest

  fun native_float_guarded_postorder_conv root_conversion tm =
    let
      fun applicable term =
        List.exists (fn pred => pred term) raw_float_result_predicates
      fun node visit current =
        let
          val theorem = root_conversion current
          val rhs = boolSyntax.rhs (Thm.concl theorem)
        in
          if Term.aconv current rhs then NONE
          else SOME (continue_normalization visit theorem)
        end handle Conv.UNCHANGED => NONE
    in
      if Library.exists_shared_subterm applicable tm then
        Option.getOpt (new_shared_preprocessor node tm, Thm.REFL tm)
      else Thm.REFL tm
    end

  val native_float_transfer_ss =
    simpLib.++
      (simpLib.++ (pureSimps.pure_ss, wordsLib.SIZES_ss),
       numSimps.REDUCE_ss)

  val native_float_guarded_transfer_ss =
    simpLib.++ (native_float_transfer_ss, realSimps.REAL_ARITH_ss)

  fun NATIVE_FLOAT_TO_SMT_CONV tm =
    let
      fun apply_or_refl conversion input = conversion input
        handle Conv.UNCHANGED => Thm.REFL input
      (* A single checked implication rewrite on shared native nodes avoids
         expanding two mode-dependent subtraction circuits. *)
      val cancellation = Drule.EQT_INTRO
        smtfloatTheory.float_sub_finite_equal_modes
      fun semantic_node _ current =
        if boolSyntax.is_imp_only current then
          Lib.total (Conv.REWR_CONV cancellation) current
        else NONE
      val semantic = Option.getOpt
        (new_shared_preprocessor semantic_node tm, Thm.REFL tm)
      val semantic_rhs = Lib.snd (boolSyntax.dest_eq (Thm.concl semantic))
      val guarded = native_float_guarded_postorder_conv
        native_float_guarded_context_match_conv semantic_rhs
      val guarded_rhs = Lib.snd (boolSyntax.dest_eq (Thm.concl guarded))
      val lowered_guards = apply_or_refl
        (simpLib.SIMP_CONV native_float_guarded_transfer_ss
          native_float_guarded_transfer_rewrites) guarded_rhs
      val lowered_guards_rhs =
        Lib.snd (boolSyntax.dest_eq (Thm.concl lowered_guards))
      val lowered = apply_or_refl
        (simpLib.SIMP_CONV native_float_transfer_ss
          native_float_transfer_rewrites) lowered_guards_rhs
    in
      Thm.TRANS semantic
        (Thm.TRANS guarded (Thm.TRANS lowered_guards lowered))
    end

  val hol_string_content_rewrites = [
    Conv.GSYM smtstringTheory.str_inj_STRLEN,
    smtstringTheory.str_inj_STRCAT,
    smtstringTheory.str_inj_isPREFIX,
    smtstringTheory.str_inj_IS_SUFFIX,
    smtstringTheory.str_inj_IS_SUBLIST,
    (* A string is not a datatype for a solver. *)
    HolSmtTheory.string_case_smt,
    stringTheory.string_gt_def,
    stringTheory.string_ge_def,
    smtstringTheory.str_inj_string_lt,
    smtstringTheory.str_inj_string_le
  ]

  val hol_string_transfer_rewrites =
    Conv.GSYM smtstringTheory.str_inj_11 :: hol_string_content_rewrites

  val hol_string_observers =
    let
      fun observer theorem =
        let
          val left = boolSyntax.lhs (Lib.snd (boolSyntax.strip_forall
            (Thm.concl theorem)))
          val (head, arguments) = boolSyntax.strip_comb left
        in
          case arguments of
            [source] =>
              if same_const head str_inj_tm orelse
                 same_const head int_of_num_tm
              then Lib.fst (boolSyntax.strip_comb source)
              else head
          | _ => head
        end
    in str_inj_tm :: List.map observer hol_string_content_rewrites end

  (* Replay sees SmtStr literals in solver proofs. Normalize the HOL side
     to the same form, leaving symbolic injection images intact. *)
  val hol_string_ss =
    let
      val inj = Drule.SPEC_ALL smtstringTheory.str_inj_def
      fun literal tm =
        if stringSyntax.is_string_literal (Term.rand tm) then
          Conv.RIGHT_CONV_RULE computeLib.EVAL_CONV (Conv.REWR_CONV inj tm)
        else raise Conv.UNCHANGED
    in
      simpLib.++ (pureSimps.pure_ss, simpLib.conv_ss {
        name = "str_inj_literal", trace = 2,
        key = SOME ([], boolSyntax.lhs (Thm.concl inj)),
        conv = Lib.K (Lib.K literal)})
    end

  fun HOL_STRING_TO_SMT_CONV tm =
    simpLib.SIMP_CONV hol_string_ss hol_string_transfer_rewrites tm
    handle Conv.UNCHANGED => Thm.REFL tm

  (* Boolean cases are already SMT's native `ite`; treating COND as a
     datatype case would recursively lower each generated conditional. *)
  fun datatype_normalization_excluded ty =
    datatype_translation_excluded ty orelse same_type (ty, Type.bool)

  fun explicit_depth_conv conversion tm =
    let
      fun changed theorem =
        let val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl theorem)
        in not (Term.aconv lhs rhs) end
      fun descend input =
        let
          val children =
            if Term.is_comb input then
              let val (rator, rand) = Term.dest_comb input
              in Thm.MK_COMB (descend rator, descend rand) end
            else if Term.is_abs input then
              let val (variable, body) = Term.dest_abs input
              in Thm.ABS variable (descend body) end
            else Thm.REFL input
          val (_, current) = boolSyntax.dest_eq (Thm.concl children)
          val root = conversion current
            handle Conv.UNCHANGED => Thm.REFL current
        in
          if changed children then Thm.TRANS children root else root
        end
    in
      descend tm
    end

  fun admitted_beta_conv tm =
    if Term.is_comb tm andalso Term.is_abs (Lib.fst (Term.dest_comb tm)) then
      Thm.BETA_CONV tm
    else
      raise Conv.UNCHANGED

  fun admitted_k_conv tm =
    if combinSyntax.is_K tm then Conv.REWR_CONV combinTheory.K_THM tm
    else raise Conv.UNCHANGED

  fun admitted_eta_conv tm =
    if Term.is_abs tm then
      let
        val (variable, body) = Term.dest_abs tm
      in
        if Term.is_comb body then
          let
            val (function, argument) = Term.dest_comb body
          in
            if Term.aconv argument variable andalso
               not (Term.free_in variable function) then
              Drule.ETA_CONV tm
            else
              raise Conv.UNCHANGED
          end
        else
          raise Conv.UNCHANGED
      end
    else
      raise Conv.UNCHANGED

  fun eta_expansion_reduction label function domains =
    let
      val variables = List.map Term.genvar domains
      val expanded = Term.list_mk_abs
        (variables, Term.list_mk_comb (function, variables))
      fun contract_introduced [] tm = Thm.REFL tm
        | contract_introduced (_ :: remaining) tm =
            if Term.is_abs tm then
              let
                val (variable, body) = Term.dest_abs tm
                val children = Thm.ABS variable
                  (contract_introduced remaining body)
                val (_, current) = boolSyntax.dest_eq (Thm.concl children)
                val step = admitted_eta_conv current
                val (step_lhs, step_rhs) =
                  boolSyntax.dest_eq (Thm.concl step)
                val _ = Term.aconv step_lhs current orelse
                  raise ERR label
                    "eta step theorem has the wrong left-hand side"
                val _ = not (Term.aconv step_lhs step_rhs) orelse
                  raise ERR label "eta step theorem made no progress"
              in
                Thm.TRANS children step
              end
            else
              raise ERR label "introduced eta binder was lost"
      val reduction = contract_introduced variables expanded
      val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl reduction)
      val _ = Term.aconv lhs expanded orelse
        raise ERR label "eta theorem has the wrong left-hand side"
      val _ = not (Term.aconv lhs rhs) orelse
        raise ERR label "eta theorem made no progress"
      val _ = Term.aconv rhs function orelse
        raise ERR label "eta proof did not reduce to the admitted function"
    in
      reduction
    end

  fun datatype_case_equality ty scrutinee extra_rewrites lhs_for rhs_for =
    let
      val tyinfo =
        case TypeBase.fetch ty of
          SOME info => info
        | NONE => raise ERR "datatype_case_equality"
            "missing TypeBase entry"
      val x = Term.genvar ty
      val equality = boolSyntax.mk_eq (lhs_for x, rhs_for x)
      val predicate = Term.mk_abs (x, equality)
      val type_subst = Type.match_type (TypeBasePure.ty_of tyinfo) ty
      val forall_cases = Thm.INST_TYPE type_subst
        (DatatypeSimps.mk_type_forall_thm_tyinfo tyinfo)
      val expanded = Thm.SPEC predicate forall_cases
      val rewrites = TypeBasePure.case_def_of tyinfo :: extra_rewrites tyinfo
      val constructor_cases =
        Lib.snd (boolSyntax.dest_eq (Thm.concl expanded))
      val beta = explicit_depth_conv admitted_beta_conv constructor_cases
      val beta_cases = Lib.snd (boolSyntax.dest_eq (Thm.concl beta))
      val simplified = simpLib.SIMP_CONV pureSimps.pure_ss
        (boolTheory.COND_CLAUSES :: boolTheory.REFL_CLAUSE ::
         boolTheory.FORALL_SIMP :: boolTheory.AND_CLAUSES :: rewrites)
        beta_cases
      val constructor_theorem =
        if boolSyntax.is_eq (Thm.concl simplified) then
          let
            val closed = Thm.TRANS beta simplified
            val closed_rhs = Lib.snd (boolSyntax.dest_eq (Thm.concl closed))
          in
            if Term.aconv closed_rhs boolSyntax.T then
              Drule.EQT_ELIM closed
            else
              raise ERR "datatype_case_equality"
                ("constructor cases did not close: " ^
                 Library.thm_to_string closed)
          end
        else
          Thm.EQ_MP (Thm.SYM beta) simplified
      val theorem = Thm.EQ_MP (Thm.SYM expanded) constructor_theorem
      val specialized0 = Thm.SPEC scrutinee theorem
      val specialized = Conv.CONV_RULE
        (explicit_depth_conv admitted_beta_conv) specialized0
    in
      Conv.CONV_RULE
        (Conv.RAND_CONV (explicit_depth_conv
          admitted_k_conv))
        specialized
    end

  (* A partial HOL destructor has no theorem fixing its value on constructors
     outside the owning branch.  Preserve such constructor applications
     literally: replacing them by the parser selector's ARB choice would be
     stronger than the registered theorem.  The resulting outer case is the
     parser's exact generic case form, and no destructor remains applied to a
     symbolic native-datatype value. *)
  fun datatype_destructor_case destructor theorem data_ty scrutinee =
    let
      fun clause constructor =
        let
          val (domains, _) = boolSyntax.strip_fun (Term.type_of constructor)
          val arguments = List.map Term.genvar domains
          val pattern = Term.list_mk_comb (constructor, arguments)
          val application = Term.mk_comb (destructor, pattern)
          val result =
            Lib.snd (boolSyntax.dest_eq (Thm.concl
              (simpLib.SIMP_CONV pureSimps.pure_ss [theorem] application)))
            handle Conv.UNCHANGED => application
        in
          (pattern, result)
        end
      val raw_case = TypeBase.mk_case
        (scrutinee, List.map clause (datatype_constructors data_ty))
    in
      datatype_case_normal_form raw_case
    end

  fun recognize_datatype_destructor tm =
    if not (Term.is_comb tm) then raise Conv.UNCHANGED
    else let
      val (destructor, scrutinee) = Term.dest_comb tm
      val data_ty = Term.type_of scrutinee
      val _ = not (datatype_normalization_excluded data_ty) orelse
        raise Conv.UNCHANGED
      val tyinfo =
        case TypeBase.fetch data_ty of
          SOME info => info
        | NONE => raise Conv.UNCHANGED
      val constructors = List.map (TypeBasePure.cinst data_ty)
        (TypeBasePure.constructors_of tyinfo)
      val theorem =
        case datatype_destructor_theorem tyinfo destructor of
          SOME theorem => theorem
        | NONE => raise Conv.UNCHANGED
      val (scrutinee_head, _) = boolSyntax.strip_comb scrutinee
      val constructor_headed = Term.is_const scrutinee_head andalso
        List.exists (Term.same_const scrutinee_head) constructors
      val constructor_reduces =
        not constructor_headed orelse
        theorem_reduces_exact_application theorem tm
      val _ = constructor_reduces orelse
        raise Conv.UNCHANGED
    in
      (destructor, theorem, scrutinee, data_ty)
    end

  fun datatype_destructor_normalize_conv_with proof tm =
    let
      val admitted = recognize_datatype_destructor tm
      val theorem = proof admitted
      val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl theorem)
      val _ = Term.aconv lhs tm orelse
        raise ERR "datatype_destructor_normalize_conv"
          "admitted proof theorem has the wrong left-hand side"
      val _ = not (Term.aconv lhs rhs) orelse
        raise ERR "datatype_destructor_normalize_conv"
          "admitted proof theorem is alpha-unchanged"
    in
      theorem
    end

  fun prove_datatype_destructor
      (destructor, theorem, scrutinee, data_ty) =
    let
      fun lhs x = Term.mk_comb (destructor, x)
      fun rhs x = datatype_destructor_case destructor theorem data_ty x
    in
      (* Recognition is complete above.  A failure here is a malformed
         registered family member and must remain a named proof error,
         never be relabelled as an inapplicable rung. *)
      datatype_case_equality data_ty scrutinee
        (fn _ => [theorem]) lhs rhs
    end

  val datatype_destructor_normalize_conv =
    datatype_destructor_normalize_conv_with prove_datatype_destructor

  fun record_accessor_normalize_conv tm =
    let
      val recognized =
        SOME (let
          val (accessor, record) = Term.dest_comb tm
          val record_ty = Term.type_of record
          val _ = not (datatype_normalization_excluded record_ty) orelse
            raise ERR "record_accessor_normalize_conv" "excluded datatype"
          val fields = TypeBase.fields_of record_ty
          val _ = if List.null fields then
              raise ERR "record_accessor_normalize_conv" "not a record"
            else ()
          val selector_index = Lib.index
            (fn (_, {accessor = candidate, ...} :
                     TypeBasePure.rcd_fieldinfo) =>
              Term.same_const accessor candidate) fields
          val constructor =
            case datatype_constructors record_ty of
              [constructor] => constructor
            | _ => raise ERR "record_accessor_normalize_conv"
                "record constructor count"
        in
          (accessor, record, record_ty, constructor, selector_index)
        end)
        handle Feedback.HOL_ERR _ => NONE
    in
      case recognized of
        NONE => raise Conv.UNCHANGED
      | SOME (accessor, record, record_ty, constructor, selector_index) =>
          let
            fun lhs x = Term.mk_comb (accessor, x)
            fun rhs x = datatype_selector_term record_ty constructor
              selector_index x
          in
            datatype_case_equality record_ty record
              TypeBasePure.accessors_of lhs rhs
          end
    end

  fun record_update_normalize_conv tm =
    let
      val recognized =
        SOME (let
          val (update_f, record) = Term.dest_comb tm
          val (update, updater) = Term.dest_comb update_f
          val record_ty = Term.type_of record
          val result_ty = Term.type_of tm
          val _ = not (datatype_normalization_excluded record_ty) andalso
                  not (datatype_normalization_excluded result_ty) orelse
            raise ERR "record_update_normalize_conv" "excluded datatype"
          val input_fields = TypeBase.fields_of record_ty
          val result_fields = TypeBase.fields_of result_ty
          val _ = if List.null input_fields orelse
                     List.length input_fields <> List.length result_fields then
              raise ERR "record_update_normalize_conv" "not matching records"
            else ()
          val update_index = Lib.index
            (fn (_, {fupd, ...} : TypeBasePure.rcd_fieldinfo) =>
              Term.same_const update fupd) input_fields
          val input_constructor =
            case datatype_constructors record_ty of
              [constructor] => constructor
            | _ => raise ERR "record_update_normalize_conv"
                "input record constructor count"
          val result_constructor =
            case datatype_constructors result_ty of
              [constructor] => constructor
            | _ => raise ERR "record_update_normalize_conv"
                "result record constructor count"
        in
          (update, updater, record, record_ty, result_fields, update_index,
           input_constructor, result_constructor)
        end)
        handle Feedback.HOL_ERR _ => NONE
    in
      case recognized of
        NONE => raise Conv.UNCHANGED
      | SOME (update, updater, record, record_ty, result_fields,
              update_index, input_constructor, result_constructor) =>
        let
      fun lhs x = Term.list_mk_comb (update, [updater, x])
      fun rhs x =
        let
          fun field selector_index =
            let
              val selected = datatype_selector_term record_ty
                input_constructor selector_index x
            in
              if selector_index = update_index then
                Term.mk_comb (updater, selected)
              else
                selected
            end
          val values = List.map field
            (List.tabulate (List.length result_fields, fn n => n))
        in
          Term.list_mk_comb (result_constructor, values)
        end
        in
          datatype_case_equality record_ty record
            (fn tyinfo => TypeBasePure.accessors_of tyinfo @
              TypeBasePure.updates_of tyinfo) lhs rhs
        end
    end

  (* Once the term has been admitted as a case over a constructor, proof
     construction is no longer a recognition probe.  In particular, never
     turn a proof-conversion failure into [UNCHANGED]: it is a checked-path
     failure and must retain its original diagnostic. *)
  fun admitted_datatype_constructor_case_reduce_conv proof_conv tm =
    let
      val theorem = proof_conv tm
      val (_, rhs) = boolSyntax.dest_eq (Thm.concl theorem)
    in
      if Term.aconv tm rhs then
        raise ERR "datatype_constructor_case_reduce_conv"
          "admitted proof conversion returned an alpha-unchanged result"
      else
        theorem
    end

  (* Reduce every TypeBase case whose scrutinee is already a constructor.
     Parser selectors and testers are cases too, so the datatype's own case
     theorem is the single generic proof source for all three forms. *)
  fun datatype_constructor_case_reduce_conv_with proof_conv tm =
    let
      val recognized =
        SOME (let
          val (_, scrutinee, _) = TypeBase.dest_case tm
          val data_ty = Term.type_of scrutinee
          val _ = not (datatype_normalization_excluded data_ty) orelse
            raise ERR "datatype_constructor_case_reduce_conv"
              "excluded datatype"
          val tyinfo =
            case TypeBase.fetch data_ty of
              SOME info => info
            | NONE => raise ERR "datatype_constructor_case_reduce_conv"
                "missing TypeBase entry"
          val (head, _) = boolSyntax.strip_comb scrutinee
          val constructors = List.map (TypeBasePure.cinst data_ty)
            (TypeBasePure.constructors_of tyinfo)
          val _ = List.exists (Term.same_const head) constructors orelse
            raise ERR "datatype_constructor_case_reduce_conv"
              "case scrutinee is not a constructor application"
        in
          tyinfo
        end)
        handle Feedback.HOL_ERR _ => NONE
    in
      case recognized of
        NONE => raise Conv.UNCHANGED
      | SOME tyinfo =>
          admitted_datatype_constructor_case_reduce_conv
            (proof_conv tyinfo) tm
    end

  val datatype_constructor_case_reduce_conv =
    datatype_constructor_case_reduce_conv_with (fn tyinfo =>
      simpLib.SIMP_CONV pureSimps.pure_ss
        [TypeBasePure.case_def_of tyinfo])

  (* [TypeBase.dest_case] requires every constructor branch to be presented
     as a syntactic lambda.  Direct uses of a case constant may instead pass
     a function-valued branch (for example option_CASE ... n s).  Eta-expand
     those branches from the current TypeBase constructor arities, with a
     kernel theorem, so the generic case normalizer below sees the same case
     rather than letting the emitter lower an unnormalized source term. *)
  fun recognize_datatype_case_branch_eta tm =
    let
      val (case_const, arguments) = boolSyntax.strip_comb tm
      fun candidate [] = NONE
        | candidate (scrutinee :: branches) =
            let
              val data_ty = Term.type_of scrutinee
            in
              if datatype_normalization_excluded data_ty then NONE
              else
                case TypeBase.fetch data_ty of
                  NONE => NONE
                | SOME tyinfo =>
                    let
                      val constructors = List.map
                        (TypeBasePure.cinst data_ty)
                        (TypeBasePure.constructors_of tyinfo)
                    in
                      if List.null constructors then NONE
                      else
                      let
                        val registered_case = TypeBasePure.cinst data_ty
                          (TypeBasePure.case_const_of tyinfo)
                      in
                      if not (Term.same_const case_const registered_case) then
                        NONE
                      else if List.length branches < List.length constructors
                      then NONE
                      else if List.length branches > List.length constructors
                      then NONE (* normalize the saturated rator prefix *)
                      else
                        let
                          fun needs_eta (constructor, branch) =
                            let
                              val (domains, _) = boolSyntax.strip_fun
                                (Term.type_of constructor)
                              val (variables, _) = Term.strip_abs branch
                            in
                              List.length variables < List.length domains
                            end
                        in
                          if List.exists needs_eta
                              (ListPair.zipEq (constructors, branches)) then
                            SOME (case_const, scrutinee,
                              constructors, branches)
                          else NONE
                        end
                      end
                    end
            end
    in
      case candidate arguments of
        NONE => raise Conv.UNCHANGED
      | SOME admitted => admitted
    end

  fun eta_expand_branch (constructor, branch) =
    let
      val (domains, _) = boolSyntax.strip_fun (Term.type_of constructor)
      val (existing_variables, body) = Term.strip_abs branch
      val constructor_arity = List.length domains
      val existing_arity = List.length existing_variables
    in
      if existing_arity >= constructor_arity then Thm.REFL branch
      else
        let
          val missing_domains = List.drop (domains, existing_arity)
          val body_expansion = Thm.SYM (eta_expansion_reduction
            "datatype_case_branch_eta_conv" body missing_domains)
        in
          List.foldr (fn (variable, theorem) =>
            Thm.ABS variable theorem) body_expansion existing_variables
        end
    end

  fun prove_datatype_case_branch_eta
      (case_const, scrutinee, constructors, branches) =
    let
      val branch_theorems = ListPair.mapEq eta_expand_branch
        (constructors, branches)
      val changed = List.exists (fn theorem =>
        let val (left, right) = boolSyntax.dest_eq (Thm.concl theorem)
        in not (Term.aconv left right) end) branch_theorems
      val _ = changed orelse raise ERR "datatype_case_branch_eta_conv"
        "admitted case had no eta-expandable branch"
    in
      List.foldl (fn (argument, application) =>
        Thm.MK_COMB (application, argument))
        (Thm.MK_COMB (Thm.REFL case_const, Thm.REFL scrutinee))
        branch_theorems
    end

  fun datatype_case_branch_eta_conv_with proof tm =
    let
      val admitted = recognize_datatype_case_branch_eta tm
      val theorem = proof admitted
      val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl theorem)
      val _ = Term.aconv lhs tm orelse
        raise ERR "datatype_case_branch_eta_conv"
          "admitted proof theorem has the wrong left-hand side"
      val _ = not (Term.aconv lhs rhs) orelse
        raise ERR "datatype_case_branch_eta_conv"
          "admitted proof theorem is alpha-unchanged"
    in
      theorem
    end

  val datatype_case_branch_eta_conv =
    datatype_case_branch_eta_conv_with prove_datatype_case_branch_eta

  fun datatype_case_normalize_conv tm =
    let
      val recognized =
        SOME (let
          val (_, scrutinee, clauses) = TypeBase.dest_case tm
          val data_ty = Term.type_of scrutinee
          val _ = not (datatype_normalization_excluded data_ty) orelse
            raise ERR "datatype_case_normalize_conv" "excluded datatype"
          val _ =
            case parser_datatype_case tm of
              SOME _ => raise ERR "datatype_case_normalize_conv"
                "already in parser normal form"
            | NONE => ()
        in
          (scrutinee, clauses, data_ty)
        end)
        handle Feedback.HOL_ERR _ => NONE
    in
      case recognized of
        NONE => raise Conv.UNCHANGED
      | SOME (scrutinee, clauses, data_ty) =>
          let
            fun lhs x = TypeBase.mk_case (x, clauses)
            fun rhs x = datatype_case_normal_form (lhs x)
          in
            datatype_case_equality data_ty scrutinee (fn _ => []) lhs rhs
          end
    end

  (* The case branches that are the constant predicates reach the lowering as
     applications of UNIV and EMPTY. *)
  val constant_predicate_conv =
    let
      val empty = Conv.REWR_CONV pred_setTheory.EMPTY_applied
      val univ = Conv.REWR_CONV
        (Drule.EQT_INTRO (Drule.SPEC_ALL pred_setTheory.UNIV_applied))
    in
      fn tm =>
        Conv.ORELSEC (empty, univ) tm
        handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
    end

  (* A quantifier applied to a predicate that is not an abstraction is not a
     binder of the translation, which would leave [!] and [?]
     uninterpreted. *)
  fun quantifier_eta_conv tm =
    let
      val (quantifier, predicate) = Term.dest_comb tm
      val _ =
        if (Term.same_const quantifier boolSyntax.universal orelse
            Term.same_const quantifier boolSyntax.existential) andalso
           not (Term.is_abs predicate)
        then () else raise Conv.UNCHANGED
      val bound = Term.genvar
        (Lib.fst (Type.dom_rng (Term.type_of predicate)))
      val eta = Term.mk_abs (bound, Term.mk_comb (predicate, bound))
    in
      Thm.AP_TERM quantifier (Thm.SYM (Drule.ETA_CONV eta))
    end
    handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED

  val datatype_normalization_rungs = [
    quantifier_eta_conv,
    constant_predicate_conv,
    datatype_destructor_normalize_conv,
    record_accessor_normalize_conv,
    record_update_normalize_conv,
    datatype_case_branch_eta_conv,
    datatype_constructor_case_reduce_conv,
    datatype_case_normalize_conv
  ]

  fun first_datatype_normalization_rung [] _ = raise Conv.UNCHANGED
    | first_datatype_normalization_rung (rung :: rungs) tm =
        rung tm
        handle Conv.UNCHANGED =>
          first_datatype_normalization_rung rungs tm

  fun DATATYPE_TO_SMT_CONV tm =
    let
      fun changed theorem =
        let val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl theorem)
        in not (Term.aconv lhs rhs) end
      fun validate input theorem =
        let
          val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl theorem)
          val _ = Term.aconv lhs input orelse
            raise ERR "DATATYPE_TO_SMT_CONV"
              "normalization theorem has the wrong left-hand side"
          val _ = not (Term.aconv lhs rhs) orelse
            raise ERR "DATATYPE_TO_SMT_CONV"
              "normalization theorem made no progress"
        in rhs end
      fun reflexive term NONE = Thm.REFL term
        | reflexive _ (SOME theorem) = theorem
      (* NONE means no rewrite was applied anywhere in this subtree.
         A theorem can still be alpha-unchanged after multiple rewrites. *)
      fun normalize ancestors input =
        let
          val children =
            if Term.is_comb input then
              let
                val (rator, rand) = Term.dest_comb input
                val left = normalize ancestors rator
                (* An unchanged operator has already checked its operand. *)
                val right =
                  if not (Option.isSome left) andalso Term.is_comb rator
                     andalso Portable.pointer_eq (Term.rand rator, rand)
                  then NONE
                  else normalize ancestors rand
              in
                case (left, right) of
                  (NONE, NONE) => NONE
                | _ => SOME (Thm.MK_COMB
                    (reflexive rator left, reflexive rand right))
              end
            else if Term.is_abs input then
              let val (variable, body) = Term.dest_abs input
              in Option.map (Thm.ABS variable) (normalize ancestors body) end
            else NONE
          val current = case children of
              NONE => input
            | SOME theorem => boolSyntax.rhs (Thm.concl theorem)
          val root =
            (let
               val step = first_datatype_normalization_rung
                 datatype_normalization_rungs current
               val rhs = validate current step
               val _ = not (List.exists (Term.aconv rhs) ancestors) orelse
                 raise ERR "DATATYPE_TO_SMT_CONV"
                   "normalization revisited an earlier alpha-equivalent term"
             in
               case normalize (current :: ancestors) rhs of
                 NONE => SOME step
               | SOME next => SOME (Thm.TRANS step next)
             end
             handle Conv.UNCHANGED => NONE)
        in
          case children of
            NONE => root
          | SOME theorem =>
              if changed theorem then
                (case root of
                   NONE => children
                 | SOME next => SOME (Thm.TRANS theorem next))
              else SOME (reflexive current root)
        end
    in
      reflexive tm (normalize [] tm)
    end

  fun num_free_concl_vars (asms, concl) =
  let
    fun is_num_var v =
      Term.is_var v andalso
      Type.compare (Term.type_of v, numSyntax.num) = EQUAL
    fun is_bag_var v =
      Term.is_var v andalso
      (case Lib.total Type.dom_rng (Term.type_of v) of
         SOME (_, rng) => Type.compare (rng, numSyntax.num) = EQUAL
       | NONE => false)
    fun has_num_arg v =
      Term.is_var v andalso
      List.exists (fn ty => Type.compare (ty, numSyntax.num) = EQUAL)
        (Lib.fst (boolSyntax.strip_fun (Term.type_of v)))
    val candidates =
      List.filter (fn v => is_num_var v orelse is_bag_var v orelse
                           has_num_arg v)
        (Term.free_vars concl)
  in
    if null candidates then []
    else
      let val asm_fvs = Term.FVL asms Term.empty_tmset
      in List.filter (fn v => not (HOLset.member (asm_fvs, v))) candidates
      end
  end

  fun SPEC_NUM_FREE_VARS_TAC_EXCEPT exclude g =
  let
    val vars = List.filter (not o exclude) (num_free_concl_vars g)
  in
    Tactical.MAP_EVERY (fn v => Tactic.SPEC_TAC (v, v)) vars g
  end

  val thms_per_const =
    SmtLib_NumericStock.for_head_preserving_num

  (* Prepends the conclusion of a theorem to the list of its hypothesis and
     returns the resulting list of terms *)
  fun thm_terms thm =
  let
    val (hyps, concl) = Thm.dest_thm thm
  in
    concl :: hyps
  end

  (* Compares two theorems *)
  fun thm_compare (thm1, thm2) =
    List.collate Term.compare (thm_terms thm1, thm_terms thm2)

  (* An empty set of theorems *)
  val empty_thmset = HOLset.empty thm_compare

  (* Computes the list of theorems to add to the goal, given a list of all the
     terms in the goal. Since the resulting list of theorems might require more
     theorems to be added (for the SMT solvers to properly solve the goal), this
     function calls itself recursively until no new theorems are needed anymore. *)
  fun constants_outside_literals terms =
    let
      val consts = ref Term.empty_tmset
      fun numeric_literal tm =
        intSyntax.is_int_literal tm orelse realSyntax.is_real_literal tm
      fun collect atom =
        (if Term.is_const atom then consts := HOLset.add (!consts, atom)
         else ();
         false)
    in
      List.app
        (ignore o Library.exists_shared_atom numeric_literal collect) terms;
      !consts
    end

  fun get_thms preserve_num ([], acc) = HOLset.listItems acc
    | get_thms preserve_num (terms, acc) =
      let
        (* Create a set of the constants used in the provided terms.  Numeric
           literals translate natively, so their injections need no laws. *)
        val consts = constants_outside_literals terms

        (* Generate a set of all the theorems we want to add, based on these
           constants *)
        fun const_thms (const, acc) =
          HOLset.addList (acc, thms_per_const preserve_num const)
        val wanted_thms = HOLset.foldl const_thms empty_thmset consts

        (* Retained naturals need the numeral-only conversion: the semantic
           transfer would erase their bridge laws. Both conversions can
           introduce constants requiring further theorem discovery. *)
        val convert =
          if preserve_num then NUMERAL_TO_INT_CONV else NUM_TO_INT_CONV
        fun conv_thm (thm, acc) =
          let
            val thm = Conv.CONV_RULE convert thm
            val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl thm)
          in
            if Term.aconv lhs rhs then acc else HOLset.add (acc, thm)
          end
          handle Feedback.HOL_ERR _ => HOLset.add (acc, thm)
        val wanted_thms = HOLset.foldl conv_thm empty_thmset wanted_thms

        (* Since some of the theorems might have already been added in a
           previous recursive call, here we compute the theorems that will
           actually be newly added in this iteration *)
        val thms_to_add = HOLset.difference (wanted_thms, acc)

        (* Now we compute the new terms that will have to be analyzed in the
           next recursive call, which correspond to the terms used in the
           theorems newly added in this iteration *)
        fun add_new_terms (thm, acc) = HOLset.addList (acc, thm_terms thm)
        val new_terms = HOLset.foldl add_new_terms Term.empty_tmset thms_to_add
      in
        get_thms preserve_num
          (HOLset.listItems new_terms, HOLset.union (acc, thms_to_add))
      end

in

  (* The datatype update of a field: [selected] is a selector of the parser
     applied to a value [x].  The result is [x] with that field replaced by
     [value] if [x] has the selector's constructor, and [x] otherwise. *)
  fun datatype_update_term selected value =
    let
      fun fail problem tm = raise ERR "datatype_update_term"
        (problem ^ ": " ^ Hol_pp.term_to_string tm)
    in
      case parser_datatype_case selected of
        SOME (ParserSelector {constructor, selector_index, scrutinee}) =>
          let
            val ty = Term.type_of scrutinee
            val domains =
              Lib.fst (boolSyntax.strip_fun (Term.type_of constructor))
            val _ =
              Type.compare (List.nth (domains, selector_index),
                Term.type_of value) = EQUAL
              orelse fail "wrong sort of the new field value" value
            fun field i =
              if i = selector_index then value
              else datatype_selector_term ty constructor i scrutinee
            val fields = List.tabulate (List.length domains, field)
          in
            boolSyntax.mk_cond
              (datatype_tester_term ty constructor scrutinee,
               Term.list_mk_comb (constructor, fields), scrutinee)
          end
      | _ => fail "not a datatype selector application" selected
    end

  (* Controls whether HolSmt will try to include relevant theorems when trying
     to prove the goal, including theorems necessary for solving goals that
     have terms of type `num`. Unfortunately, these theorems may also hinder
     SMT performance in some cases, hence this escape hatch. *)
  val include_theorems = ref true

  (* Whether a solver translation drops each assumption it cannot translate
     (one a solver operator is missing for, say) instead of failing, as set
     for the calling thread with Thread_Data.setmp (off by default).  The
     encoding choices (native sequences, collection backends, regime) are
     made once for the whole goal, so the kept assumptions are encoded as
     they are next to the dropped ones; the solver gets only the kept ones,
     so a proof it returns uses only those.  The conclusion is never
     dropped. *)
  val drop_untranslatable_assumptions = drop_untranslatable_assumptions
  fun translation_records ({records, ...} : translation) = records ()

  (* [goal] without the assumptions [translation] left out: replay may use
     only those the solver was given *)
  fun sent_goal ({dropped, ...} : translation)
      (goal as (assumptions, conclusion)) =
    if null dropped then goal
    else
      let
        val indices = Redblackset.addList (Redblackset.empty Int.compare,
          dropped)
        val sent = List.mapPartial Lib.I
          (Lib.mapi (fn index => fn asm =>
            if Redblackset.member (indices, index) then NONE else SOME asm)
            assumptions)
      in (sent, conclusion) end

  val replay_datatype_destructor_theorems = datatype_destructor_theorems

  val outbound_collection_symbol = collection_symbol

  (* This is the closed registry of unconditional definitions for HOL heads
     that checked proof parsers use to represent emitted SMT operators.  An
     entry is enabled only by an EncodedSymbol from the current translation.
     Matching uses HOL constant identity and arity, never an SMT or HOL name.

     Integer div/mod illustrate why [emitted_head] and [replay_head] may
     differ: translation emits HOL ediv/emod as SMT div/mod, while CPC parses
     their specified total semantics as smt_ediv_total/smt_emod_total.  Their
     compute theorems are the unconditional unfolding identities: they also
     expose the underlying HOL div/mod operation in one mechanically selected
     rewrite.  Real smt_rdiv is deliberately absent because its zero-divisor
     value is underspecified and therefore has no sound unconditional
     unfolding. *)
  type emitted_definition_spec = {
    emitted_head : Term.term,
    arity : int,
    replay_head : Term.term,
    unfolding : Thm.thm
  }

  val emitted_definition_specs : emitted_definition_spec list = [
    {emitted_head = wordsSyntax.word_compare_tm, arity = 2,
     replay_head = wordsSyntax.word_compare_tm,
     unfolding = wordsTheory.word_compare_def},
    {emitted_head = int_ediv_tm, arity = 2,
     replay_head = Term.prim_mk_const
       {Thy = "HolSmt", Name = "smt_ediv_total"},
     unfolding = HolSmtTheory.smt_ediv_total_compute},
    {emitted_head = int_emod_tm, arity = 2,
     replay_head = Term.prim_mk_const
       {Thy = "HolSmt", Name = "smt_emod_total"},
     unfolding = HolSmtTheory.smt_emod_total_compute},
    {emitted_head = Term.prim_mk_const {Thy = "HolSmt", Name = "smt_bvudiv"},
     arity = 2,
     replay_head = Term.prim_mk_const {Thy = "HolSmt", Name = "smt_bvudiv"},
     unfolding = HolSmtTheory.smt_bvudiv_def},
    {emitted_head = Term.prim_mk_const {Thy = "HolSmt", Name = "smt_bvsdiv"},
     arity = 2,
     replay_head = Term.prim_mk_const {Thy = "HolSmt", Name = "smt_bvsdiv"},
     unfolding = HolSmtTheory.smt_bvsdiv_def},
    {emitted_head = Term.prim_mk_const {Thy = "HolSmt", Name = "smt_bvsmod"},
     arity = 2,
     replay_head = Term.prim_mk_const {Thy = "HolSmt", Name = "smt_bvsmod"},
     unfolding = HolSmtTheory.smt_bvsmod_def}
  ]

  fun definition_for_record
      (record as EncodedSymbol {hol_term, arity = emitted_arity, ...}) =
    let
      fun matches ({emitted_head, arity, ...} : emitted_definition_spec) =
        arity = emitted_arity andalso Term.same_const emitted_head hol_term
      fun attach ({replay_head, unfolding, ...} : emitted_definition_spec) =
        EmittedDefinition {emitted_symbol = record,
          replay_head = replay_head, unfolding = unfolding}
    in
      case List.filter matches emitted_definition_specs of
        [] => NONE
      | [spec] => SOME (attach spec)
      | _ => raise ERR "definition_for_record"
          "duplicate emitted-definition registry entry"
    end
    | definition_for_record _ = NONE

  fun emitted_definitions_for_records records =
    List.mapPartial definition_for_record records

  fun translation_definitions translation =
    emitted_definitions_for_records (translation_records translation)
  fun emitted_definition_head (EmittedDefinition {replay_head, ...}) =
    replay_head
  fun emitted_definition_theorem (EmittedDefinition {unfolding, ...}) =
    unfolding

  (* TASK_12's completeness audit may inspect the closed registry, but replay
     must use [translation_definitions] so an absent per-run emission cannot
     enable an unfolding. *)
  fun all_emitted_definition_specs () = emitted_definition_specs

  fun translation_dicts ({tydict, tmdict, ...} : translation) = (tydict, tmdict)

  fun parser_dicts_for_solver_translation solver =
    parser_dicts_for_translation_aux (SOME solver)

  local
    fun ignore sequence_emission head = not sequence_emission andalso
      List.exists (fn sequence_head => Term.same_const head sequence_head
        handle Feedback.HOL_ERR _ => false)
        [smt_seq_update_tm,smt_seq_replace_all_tm,seq_lupdate_tm,
         seq_reverse_tm,seq_map_tm,seq_foldl_tm]
  in
    (* Operators on recursive lists are emitted algebraically. *)
    fun counts_for_operator_availability head =
      native_sequence_signature (same_const head smt_seq_nth_tm)
        (Term.type_of head)
    (* The fixed Seq decision belongs to the caller's emission context.
       The registry, version matching and diagnostic order remain shared. *)
    fun outbound_check_operator_availability {sequence_emission} target
        occurs =
      check_operator_availability_unless (ignore sequence_emission)
        occurs target
  end

  fun option_logic_policy logic
      ({features, inferred_logic, reason} : {
        features : logic_features, inferred_logic : string, reason : string}) =
    case logic of
      NONE => NONE
    | SOME selected_logic =>
        SOME {logic = selected_logic, reason = "caller override"}

  (* A constructor walk visits the first application of the equality
     constant directly, including when it is used as a partial function. *)
  fun check_reglan_application (head,left) =
    if same_const head boolSyntax.equality andalso
       same_type (Term.type_of left,reglan_ty) then
      raise ERR "reject_reglan_hol_equalities"
        ("HOL equality on smtstring$reglan is intensional; " ^
         "SMT-LIB RegLan equality is language equivalence")
    else ()

  fun reject_reglan_hol_equalities (assumptions, conclusion) =
    if null assumptions then
      let
        fun check tm =
          (if Term.is_comb tm then check_reglan_application (Term.dest_comb tm)
           else ();
           false)
      in
        ignore (Library.exists_shared_subterm check conclusion)
      end
    else let
      val seen = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 1,
         plateau = Array.maxLen}
      fun compound term = Term.is_comb term orelse Term.is_abs term
      fun visit term =
        if Term.is_comb term then
          let val (operator,operand) = Term.dest_comb term in
            if compound operator orelse compound operand then
              SmtPointerTable.memo seen term (fn () =>
                (check_reglan_application (operator,operand);
                 visit operator;
                 visit operand))
            else check_reglan_application (operator,operand)
          end
        else if Term.is_abs term then
          SmtPointerTable.memo seen term (fn () => visit (Term.body term))
        else ()
    in
      List.app visit (conclusion :: assumptions)
    end

  (* smtstring$reglan is a free datatype in HOL and a language in SMT-LIB:
     two expressions with one language are equal for a solver, and not for
     HOL.  A goal is sound for a solver's verdict only if nothing but the
     regular-expression operators and [reglan_equiv] can look at such a
     value: those, and binding it, are the positions a value of a type that
     contains reglan may be in.  Checked replay proves the theorem in HOL, so
     that it needs no more than the equality check above. *)
  local
    val native_heads = List.map (smtstring_const o #hol_name)
      native_string_infos

    fun refuse () = raise ERR "reject_reglan_positions"
      ("smtstring$reglan is a datatype in HOL and a language in SMT-LIB: " ^
       "a goal for an oracle may use it only as an argument of the " ^
       "regular-expression operators and of reglan_equiv")
  in
    fun reject_reglan_positions (assumptions, conclusion) =
      let
        val types = ref (Redblackmap.mkDict Type.compare)
        fun contains ty =
          let
            fun search seen [] =
                  (types := HOLset.foldl (fn (t, table) =>
                     Redblackmap.insert (table, t, false)) (!types) seen;
                   false)
              | search seen (t :: rest) =
                  case Redblackmap.peek (!types, t) of
                    SOME true => true
                  | SOME false => search seen rest
                  | NONE =>
                      if same_type (t, reglan_ty) then true
                      else if HOLset.member (seen, t) then search seen rest
                      else
                        let
                          val children =
                            if Type.is_vartype t then []
                            else Lib.snd (Type.dest_type t) @
                                 constructor_field_types t
                        in search (HOLset.add (seen, t)) (children @ rest) end
            val result = search (HOLset.empty Type.compare) [ty]
          in
            types := Redblackmap.insert (!types, ty, result);
            result
          end
        fun binds tm =
          Term.is_abs tm andalso
          same_type (Term.type_of (Term.bvar tm), reglan_ty)
        fun is_value tm = same_type (Term.type_of tm, reglan_ty)
        fun allowed head arguments argument =
          if same_const head boolSyntax.equality then false
          else if same_const head boolSyntax.universal orelse
                  same_const head boolSyntax.existential then binds argument
          else if same_const head boolSyntax.conditional then is_value argument
          else if same_const head boolSyntax.let_tm then
            (case arguments of
               [function, _] => binds function
             | _ => false)
          else
            is_value argument andalso
            List.exists (same_const head) native_heads
        val seen = SmtPointerTable.new
          {hint = SmtReplayImport.pointer_code 4, initial = 31,
           plateau = Array.maxLen}
        fun visit tm =
          if not (SmtPointerTable.mark seen tm) then ()
          else if Term.is_comb tm then
            let val (head, arguments) = boolSyntax.strip_comb tm in
              List.app (fn argument =>
                if contains (Term.type_of argument) andalso
                   not (allowed head arguments argument)
                then refuse ()
                else visit argument) arguments;
              visit head
            end
          else if Term.is_abs tm then visit (Term.body tm)
          else ()
        val roots = conclusion :: assumptions
      in
        (* a value of such a type needs an atom of such a type *)
        if List.exists (Library.exists_shared_subterm (fn tm =>
             (Term.is_var tm orelse Term.is_const tm) andalso
             contains (Term.type_of tm))) roots
        then List.app visit roots
        else ()
      end
  end

  fun goal_to_SmtLib_translation_for_solver
      {policy, dialect, apply_operator, get_proof, target} input =
    let
      val (goal as (asms, concl), scoped) = scope_bag_variables dialect input
      fun inventory_of terms = Susp.delay (fn () => query_subterms terms)
      val inventory = inventory_of (concl :: asms)
      val sequence_emission = Susp.delay
        (fn () => native_sequence_query (concl :: asms))
      fun preflight inventory =
        case target of
          NONE => NONE
        | SOME solver_target =>
            let
              val sequence_emission = Susp.force sequence_emission
              val subterms = Susp.force inventory
              val constants = Susp.delay (fn () =>
                List.filter Term.is_const subterms)
              fun occurs head = List.exists (fn constant =>
                Term.same_const constant head andalso
                counts_for_operator_availability constant)
                (Susp.force constants)
            in
              outbound_check_operator_availability
                {sequence_emission = sequence_emission} solver_target occurs;
              (* Availability has already forced the whole inventory. *)
              SOME subterms
            end
      fun check (goal, inventory) =
        (if get_proof then () else reject_reglan_positions goal;
         case preflight inventory of
          NONE => reject_reglan_hol_equalities goal
        | SOME subterms =>
            List.app (fn term =>
              if Term.is_comb term then
                check_reglan_application (Term.dest_comb term)
              else ()) subterms)
      (* dropping, each assumption is checked on its own, under the
         sequence emission chosen for the whole goal; those refused are
         left out of the translation *)
      fun refuses asm =
        (check (([], asm), inventory_of [asm]); false)
        handle Feedback.HOL_ERR _ => true
      val refused =
        if dropping_untranslatable () then
          (check (([], concl), inventory_of [concl]);
           List.mapPartial Lib.I (Lib.mapi (fn index => fn asm =>
             if refuses asm then SOME index else NONE) asms))
        else (check (goal, inventory); [])
      val tail = if get_proof then ["(get-proof)\n", "(exit)\n"]
                 else ["(exit)\n"]
    in
      Lib.apsnd (fn xs => xs @ tail)
        (with_saved_translation_context (fn () =>
           goal_to_SmtLib_aux_inner dialect apply_operator policy target
             (Susp.force sequence_emission) inventory scoped refused goal))
    end

  fun goal_to_SmtLib logic goal =
    Lib.apfst translation_dicts
      (goal_to_SmtLib_translation_for_solver
        {dialect = Standard27, apply_operator = ApplyUnderscore,
         policy = option_logic_policy logic, get_proof = false, target = NONE}
        goal)

  (* Gate solver-specific symbols before serialization. *)
  val _ = List.app (fn (head, name) =>
    register_operator_availability {
      hol_head = head, operator = name, solver = "cvc5", versions = ["1.3.4"]
    })
    [(pred_setSyntax.card_tm, "set.card"), (bagSyntax.BAG_CARD_tm, "bag.card"),
     (smt_seq_update_tm, "seq.update"),
     (smt_seq_replace_all_tm, "seq.replace_all"),
     (seq_lupdate_tm, "seq.update"), (seq_reverse_tm, "seq.rev"),
     (smtstr_update_tm, "str.update"), (smtstr_rev_tm, "str.rev")]

  (* Z3 accepts these higher-order Seq combinators at every supported anchor;
     cvc5 accepts neither.  The printer deliberately uses only `seq.foldl`:
     `seq.fold_left` is a version-gated parser alias, never an output name. *)
  val z3_seq_ho_versions = ["4.11.2", "4.12.4", "4.13.0", "4.14.1",
                            "4.15.3", "4.16.0"]

  val _ = List.app (fn (head, name) =>
    register_operator_availability {
      hol_head = head, operator = name, solver = "Z3",
      versions = z3_seq_ho_versions
    }) ((seq_map_tm, "seq.map") :: (seq_foldl_tm, "seq.foldl") ::
        z3_sequence_operators)

  val NUM_TO_INT_CONV = NUM_TO_INT_CONV
  val NUM_BINDERS_TO_INT_CONV = NUM_BINDERS_TO_INT_CONV
  val NUM_ARGS_TO_INT_CONV = NUM_ARGS_TO_INT_CONV
  val HOL_STRING_TO_SMT_CONV = HOL_STRING_TO_SMT_CONV
  val NATIVE_FLOAT_TO_SMT_CONV = NATIVE_FLOAT_TO_SMT_CONV
  val DATATYPE_TO_SMT_CONV = DATATYPE_TO_SMT_CONV
  val unsupported_smtfloat_constant_diagnostic =
    unsupported_smtfloat_constant_diagnostic
  val native_float_transfer_theorems = native_float_transfer_theorems

  fun type_mentions_num ty =
    let
      fun children ty =
        case Lib.total Type.dom_rng ty of
          SOME (dom, rng) => [dom, rng]
        | NONE => []
    in
      Library.type_contains_pure_with children
        (fn ty => Type.compare (ty, numSyntax.num) = EQUAL) ty
    end

  fun is_num_transfer_const tm =
    if not (Term.is_const tm) orelse not (type_mentions_num (Term.type_of tm))
    then false
    else
      case Lib.total Term.dest_thy_const tm of
        SOME {Thy = "arithmetic", Name, ...} =>
          List.exists (fn n => n = Name)
            ["*", "+", "-", "<=", ">", ">=", "DIV", "EXP", "MAX", "MIN",
             "MOD"]
      | SOME {Thy = "num", Name = "SUC", ...} => true
      | SOME {Thy = "integer", Name = "int_exp", ...} => true
      | SOME {Thy = "prim_rec", Name = "<", ...} => true
      | SOME {Thy = "integer", Name = "Num", ...} => true
      | SOME {Thy = "integer", Name = "int_of_num", ...} => true
      | SOME {Thy = "realax", Name = "NUM_FLOOR", ...} => true
      | SOME {Thy = "realax", Name = "NUM_CEILING", ...} => true
      | SOME {Thy = "pred_set", Name = "CARD", ...} => true
      | SOME {Thy = "bag", Name = "BAG_CARD", ...} => true
      | SOME {Thy = "list", Name = "LENGTH", ...} => true
      | _ => false

  fun atom_needs_num_transfer atom =
    (Term.is_var atom andalso type_mentions_num (Term.type_of atom)) orelse
    is_num_transfer_const atom

  fun goal_entangles_num_and_word (asms, concl) =
    List.exists Library.term_entangles_num_and_word (concl :: asms)

  local
    fun mentions_shared skip counts (asms, concl) =
      List.exists (Library.exists_shared_atom skip counts) (concl :: asms)
  in
    val goal_mentions_num =
      mentions_shared intSyntax.is_int_literal
        (type_mentions_num o Term.type_of)
    val goal_mentions_num_or_int_literal =
      mentions_shared (fn _ => false) atom_needs_num_transfer
  end

  (* STRIP_ALL_THEN minus DISJ_CASES_THEN: flattens conjunctions and
     skolemizes existentials but never case-splits, because preprocessing
     must produce at most one subgoal (SolverSpec.simplify). *)
  val NO_SPLIT_STRIP_ASSUME_TAC =
    Thm_cont.REPEAT_TCL
      (Thm_cont.ORELSE_TCL (Thm_cont.CONJUNCTS_THEN, Thm_cont.CHOOSE_THEN))
      (fn th =>
        Tactical.FIRST [Tactic.CONTR_TAC th, Tactic.ACCEPT_TAC th,
                        Tactic.ASSUME_TAC th])

  fun held_assumption held =
    let val set = Redblackset.addList (Redblackset.empty Term.compare, held)
    in fn a => Redblackset.member (set, a) end
  (* Runs the proved num-to-int transfer on the conclusion and the
     assumptions that mention num.  These assumptions are first moved into
     the conclusion so free num variables anywhere in them are made explicit
     and get a non-negativity guard.  Assumptions that mention no num stay
     as they are: the transfer's simplification doesn't rewrite with them,
     so a solver proof still names those it uses. *)
  fun NUM_TO_INT_TAC_EXCEPT exclude g =
  let open Tactic Tactical in
    if goal_mentions_num_or_int_literal g andalso
       not (goal_entangles_num_and_word g)
    then let
      val (num_asms, held) =
        List.partition (fn a => goal_mentions_num ([], a)) (#1 g)
      val is_held = held_assumption held
      (* Strip each transferred assumption once, leaving the others in
         scope for fresh witness names. *)
      fun STRIP_TRANSFERRED_TAC (asl, w) =
        MAP_EVERY (fn a => Thm_cont.UNDISCH_THEN a NO_SPLIT_STRIP_ASSUME_TAC)
          (List.filter (not o is_held) asl) (asl, w)
      (* Transfer-generated or discharged-antecedent guards can rewrite the
         conclusion, but no transferred premise or held assumption rewrites
         another premise. *)
      fun is_num_guard tm =
        case Lib.total intSyntax.dest_leq tm of
            SOME (left, right) =>
              Term.aconv left intSyntax.zero_tm andalso Term.is_var right
          | NONE => false
      fun TRANSFER_SIMP_TAC (asl, w) =
        let
          val guard_rewrites =
            List.map Thm.ASSUME
              (List.filter (fn a => not (is_held a) andalso
                                  is_num_guard a) asl)
          val assumption_rewrites = num_transfer_rewrites
          val goal_rewrites = guard_rewrites @ num_transfer_rewrites
          fun simplify thm =
            if is_held (Thm.concl thm) orelse
               is_num_guard (Thm.concl thm) then
              ASSUME_TAC thm
            else
              ASSUME_TAC
                (simpLib.SIMP_RULE pureSimps.pure_ss
                   assumption_rewrites thm)
        in
          (POP_ASSUM_LIST (MAP_EVERY simplify o List.rev) THEN
           CONV_TAC
             (simpLib.SIMP_CONV pureSimps.pure_ss goal_rewrites)) (asl, w)
        end
    in
      (MAP_EVERY UNDISCH_TAC (Lib.op_mk_set Term.term_eq num_asms) THEN
       SPEC_NUM_FREE_VARS_TAC_EXCEPT exclude THEN
       CONV_TAC NUM_TO_INT_CONV THEN
       REPEAT (GEN_TAC ORELSE DISCH_TAC) THEN
       TRANSFER_SIMP_TAC THEN
       STRIP_TRANSFERRED_TAC) g
    end
    else
      ALL_TAC g
  end

  val NUM_TO_INT_TAC = NUM_TO_INT_TAC_EXCEPT (fn _ => false)

  fun has_count_result min_arity variable =
    Term.is_var variable andalso
    (let val (args, result) = boolSyntax.strip_fun (Term.type_of variable)
     in result = numSyntax.num andalso List.length args >= min_arity end)

  fun needs_bag_count_range entangled variable =
    Term.is_var variable andalso
    (case boolSyntax.strip_fun (Term.type_of variable) of
       (_ :: _ :: _, result) => result = numSyntax.num
     | ([index], result) =>
         result = numSyntax.num andalso
         (Library.type_contains_word index orelse Susp.force entangled)
     | _ => false)

  fun has_bag_operator roots =
    let
      fun candidate head =
        Term.is_const head andalso #Thy (Term.dest_thy_const head) = "bag"
        andalso (is_native_bag_head head orelse same_const head finite_bag_tm)
    in
      List.exists (Library.exists_shared_atom intSyntax.is_int_literal
        candidate) roots
    end

  fun has_bag_count_ranges needs_range (asms, concl) =
    let val roots = concl :: asms
    in List.exists (Library.exists_shared_atom intSyntax.is_int_literal
         needs_range) roots andalso has_bag_operator roots end

  (* Share lifted equations by operator and argument spine after scoping. *)
  fun curried_bag_applications relevant =
    let
      val cond_rator = Conv.REWR_CONV boolTheory.COND_RATOR
      val let_conv = Conv.REWR_CONV boolTheory.LET_THM
      fun hint (operator,args) =
        List.foldl (fn (arg,hash) =>
          Word.xorb (Word.<< (hash,0w1), SmtResource.pointer_code arg))
          (SmtResource.pointer_code operator) args
      val apply_cache = SmtPointerTable.new
        {hint = hint, initial = 31, plateau = 4093}
      fun same ((f,xs),(g,ys)) = Portable.pointer_eq (f,g) andalso
        ListPair.allEq Portable.pointer_eq (xs,ys)
      fun apply th x = Thm.MK_COMB (th, Thm.REFL x)
      fun expose (operator,args) =
        SmtPointerTable.memo_with same apply_cache (operator,args) (fn () =>
          if boolSyntax.is_cond operator andalso not (null args) andalso
             relevant operator then
            let
              val (_,yes,no) = boolSyntax.dest_cond operator
              fun at (x, theorem) =
                let val application = apply theorem x
                in Thm.TRANS application
                     (cond_rator (boolSyntax.rhs (Thm.concl application)))
                end
              val distributed = List.foldl at (Thm.REFL operator) args
              val current = boolSyntax.rhs (Thm.concl distributed)
              val (_, left, right) = boolSyntax.dest_cond current
              fun branch tm source =
                case expose (source,args) of
                  NONE => Thm.REFL tm
                | SOME eq => Thm.TRANS (Thm.REFL tm) eq
              val head = Term.rator (Term.rator current)
              val rewritten = Thm.MK_COMB
                (Thm.MK_COMB (Thm.REFL head, branch left yes),
                 branch right no)
            in SOME (Thm.TRANS distributed rewritten) end
          else if boolSyntax.is_let operator then
            (continue_adding
              (Conv.THENC (let_conv, admitted_beta_conv) operator) args
             handle Conv.UNCHANGED => NONE)
          else if Term.is_abs operator andalso not (null args) then
            continue_adding (admitted_beta_conv
              (Term.mk_comb (operator,List.hd args))) (List.tl args)
          else if Term.is_comb operator then
            let val (f,x) = Term.dest_comb operator
            in expose (f,x::args) end
          else NONE)
      and continue_adding theorem args =
        let
          val expanded = List.foldl (fn (x,th) => apply th x) theorem args
          val operator = boolSyntax.rhs (Thm.concl theorem)
        in
          case expose (operator,args) of
            SOME further => SOME (Thm.TRANS expanded further)
          | NONE => SOME expanded
        end
      fun node _ tm =
        if Term.is_comb tm andalso relevant tm then
          let val (f,x) = Term.dest_comb tm in
            if is_bag_type tm orelse is_bag_type f then expose (f,[x])
            else NONE
          end
        else NONE
    in new_shared_preprocessor node end

  fun indexed_z3_bag_terms roots =
    let
      val inventory = ref []
      fun note term = inventory := term :: !inventory
      fun children depth term =
        case collection_let_children term of
          SOME terms => terms
        | NONE => SmtResource.term_children_under (depth > 0) term
      val _ = List.app
        (ignore o SmtResource.walk_dag children note (Lib.K true)) roots
      val terms = List.rev (!inventory)
      val operations = bag_marker_operations Z3LambdaArray (Lib.K false)
      val seeds = SmtLib_CollectionMarkers.indexed_seeds operations terms
    in
      if null seeds then [] else
        #1 (SmtLib_CollectionMarkers.close_indexed operations collection_symbol
          terms seeds)
    end

  fun curried_bag_result_heads needs_range goal =
    let
      val bags = indexed_z3_bag_terms [goal]
      val seen = SmtReplayCanon.new_pointer_table ()
      fun remove v heads =
        if HOLset.member (heads,v) then HOLset.delete (heads,v) else heads
      fun supplying term = SmtPointerTable.memo seen term (fn () =>
        if Term.is_var term then
          if has_count_result 1 term then
            HOLset.singleton Term.compare term else Term.empty_tmset
        else if boolSyntax.is_cond term then
          let val (_, yes, no) = boolSyntax.dest_cond term
          in HOLset.union (supplying yes, supplying no) end
        else if boolSyntax.is_let term then
          let val (bindings,body) = dest_carrier_let term
          in instantiate (supplying body) bindings end
        else if Term.is_comb term then
          let val (operator, argument) = Term.dest_comb term in
            if Term.is_abs operator then
              let
                val (v, body) = SmtResource.term_binder_under false operator
              in instantiate (supplying body) [(v,argument)] end
            else supplying operator
          end
        else if Term.is_abs term then
          let val (v, body) = SmtResource.term_binder_under false term
          in remove v (supplying body) end
        else Term.empty_tmset)
      and instantiate required bindings =
        List.foldl (fn ((v, value), heads) =>
          if HOLset.member (required,v) then
            HOLset.union (remove v heads, supplying value) else heads)
          required bindings
      val marked = HOLset.addList (Term.empty_tmset,bags)
      val heads = List.foldl (fn (bag, heads) =>
        HOLset.union (supplying bag,heads)) Term.empty_tmset bags
      (* Word contexts can leave a marked num-valued bag untransferred. *)
      val selected = case HOLset.find needs_range heads of
          SOME _ => heads
        | NONE => Term.empty_tmset
      fun carries_counts source =
        HOLset.member (marked,source) orelse Option.isSome
          (HOLset.find (fn v => HOLset.member (selected,v)) (supplying source))
    in (selected,carries_counts) end

  (* An observed natural count may be a marked bag application or a
     complete read of an integer carrier introduced by range transfer. *)
  fun bag_count_observations projected marked =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val inject = same_const intSyntax.int_injection
      val lower_cast = Conv.REWR_CONV integerTheory.Num_EQ_ABS
      val lower_cond = Conv.REWR_CONV int_arithTheory.INT_NUM_COND
      val less = Conv.REWR_CONV (Conv.GSYM integerTheory.INT_LT)
      val leq = Conv.REWR_CONV (Conv.GSYM integerTheory.INT_LE)
      val compare = [
        (numSyntax.less_tm, less), (numSyntax.leq_tm, leq),
        (numSyntax.greater_tm,
         Conv.THENC (Conv.REWR_CONV arithmeticTheory.GREATER_DEF, less)),
        (numSyntax.geq_tm,
         Conv.THENC (Conv.REWR_CONV arithmeticTheory.GREATER_EQ, leq)),
        (boolSyntax.equality,
         Conv.REWR_CONV (Conv.GSYM integerTheory.INT_INJ))]
      fun observed term = SmtPointerTable.memo seen term (fn () =>
        Term.is_comb term andalso Term.type_of term = numSyntax.num andalso
        (if boolSyntax.is_cond term then
           let val (_, left, right) = boolSyntax.dest_cond term
           in observed left orelse observed right end
         else
           let val (bag,index) = Term.dest_comb term in
             if same_const intSyntax.Num_tm bag then projected index
             else marked bag
           end))
      (* Cache the image of the natural operand, since distributing its
         cast creates fresh applications even when the branches are shared. *)
      val images = SmtReplayCanon.new_pointer_table ()
      fun cast operand = SmtPointerTable.memo images operand (fn () =>
        let val injected = intSyntax.mk_injected operand in
          if not (observed operand) then Thm.REFL injected
          else if boolSyntax.is_cond operand then
            lower_arguments (lower_cond injected)
          else if intSyntax.is_Num operand then lower_cast injected
          else Thm.REFL injected
        end)
      and lower_arguments theorem =
        Conv.RIGHT_CONV_RULE (Conv.BINOP_CONV (cast o Term.rand)) theorem
    in
      fn _ => fn term =>
        if Term.is_comb term then
          let val (operator, right) = Term.dest_comb term in
            if inject operator then
              if (boolSyntax.is_cond right orelse intSyntax.is_Num right)
                 andalso observed right then SOME (cast right)
              else NONE
            else if Term.is_comb operator then
              let val (head, left) = Term.dest_comb operator in
                case List.find (fn (opn,_) => same_const opn head) compare of
                  SOME (_, convert) =>
                    if observed left orelse observed right then
                      SOME (lower_arguments (convert term))
                    else NONE
                | NONE => NONE
              end
            else NONE
          end
        else NONE
    end

  fun bag_count_range f =
    let
      val (types, _) = boolSyntax.strip_fun (Term.type_of f)
      val g = Term.genvar (boolSyntax.list_mk_fun (types,intSyntax.int_ty))
      val args = List.map Term.genvar types
      fun image operator apply = Term.list_mk_abs (args,
        apply (Term.list_mk_comb (operator,args)))
    in (g, image g intSyntax.mk_Num, image f intSyntax.mk_injected) end

  fun bag_result_conversion selected initial tm =
    let
      val carriers = ref initial
      val seen = SmtReplayCanon.new_pointer_table ()
      fun carries term = SmtPointerTable.memo seen term (fn () =>
        if Term.is_comb term then carries (Term.rator term)
        else HOLset.member (!carriers,term))
      val observe = bag_count_observations carries (Lib.K false)
      fun lift _ tm =
        if boolSyntax.is_forall tm orelse boolSyntax.is_exists tm then
          let
            val (f, body) = if boolSyntax.is_forall tm then
                boolSyntax.dest_forall tm else boolSyntax.dest_exists tm
          in
            if HOLset.member (selected,f) then
              let
                val encoding as (g,_,_) = bag_count_range f
                val _ = carriers := HOLset.add (!carriers,g)
              in SOME (quantified_num_transfer tm (f,body) encoding) end
            else NONE
          end
        else NONE
      fun count_image tm =
        if Term.is_abs tm then count_image (Term.body tm)
        else intSyntax.is_Num tm andalso carries (intSyntax.dest_Num tm)
      fun apply_image (arg, theorem) =
        let val applied = Thm.MK_COMB (theorem, Thm.REFL arg)
        in Thm.TRANS applied
             (admitted_beta_conv (boolSyntax.rhs (Thm.concl applied))) end
      fun beta visit tm =
        if Term.is_comb tm andalso Term.is_abs (Term.rator tm) then
          SOME (continue_normalization visit (admitted_beta_conv tm))
        else if Term.is_comb tm andalso Term.type_of tm = numSyntax.num then
          (* The shared walk visits the head and arguments of each spine.
             Reduce a complete lifted read before its carrier leaves scope. *)
          let val (head, args) = boolSyntax.strip_comb tm in
            if Term.is_abs head andalso count_image head then
              SOME (continue_normalization visit
                (List.foldl apply_image (Thm.REFL head) args))
            else observe visit tm
          end
        else observe visit tm
      val convert = new_shared_preprocessor lift
      val reduce = new_shared_preprocessor beta
    in
      case convert tm of
        NONE => if HOLset.isEmpty initial then Thm.REFL tm
                else Option.getOpt (reduce tm, Thm.REFL tm)
      | SOME theorem => continue_normalization reduce theorem
    end

  fun curried_bag_result_conversion selected =
    bag_result_conversion selected Term.empty_tmset

  (* Free carriers are absent from the held hypotheses. Substitute all
     their images together, and restore the counts by checked round trips. *)
  fun free_bag_count_ranges free (held,current) =
    let
      val ranges = List.map (fn f => (f,bag_count_range f)) free
      val initial = HOLset.addList (Term.empty_tmset,
        List.map (fn (_, (g,_,_)) => g) ranges)
      val lifted = Term.subst (List.map (fn (f,(_,image,_)) =>
        {redex = f, residue = image}) ranges) current
      fun restore proof =
        let
          val inverse = List.map (fn (_,(g,_,unlift)) =>
            {redex = g, residue = unlift}) ranges
          val equations = List.map (fn (f,encoding) =>
            {redex = f, residue = num_transfer_round_trip encoding}) ranges
        in Thm.SUBST equations current (Thm.INST inverse proof) end
    in (ranges,initial,(held,lifted),restore) end

  val strip_bag_label = Conv.REWR_CONV markerTheory.label_def

  fun label_bag_scope tag tm =
    Thm.SYM (strip_bag_label
      (Term.list_mk_comb (markerSyntax.label_tm,[tag,tm])))

  (* Held hypotheses stay outside the scope, including their binder bodies.
     In the moved premises and goal, record bound names too: fallback may
     visit an opened abstraction. *)
  fun fresh_bag_scope_label (held, movable) =
    let
      val avoid = Susp.delay (fn () =>
        let
          val variables = ref Term.empty_tmset
          fun record t =
            if Term.type_of t = markerSyntax.label_ty
            then variables := HOLset.add (!variables,t) else ()
          fun collect descend roots =
            let
              val seen = SmtReplayCanon.new_pointer_table ()
              fun visit under t = SmtPointerTable.memo seen t (fn () =>
                if Term.is_var t then record t
                else if Term.is_comb t then
                  let val (f,x) = Term.dest_comb t
                  in visit under f; visit under x end
                else if descend andalso Term.is_abs t then
                  let val (v,body) = SmtResource.term_binder_under under t
                  in record v; visit true body end
                else ())
            in List.app (visit false) roots end
          val () = collect false held
          val () = collect true movable
        in !variables end)
      fun fresh () =
        let val tag = Term.genvar markerSyntax.label_ty in
          if HOLset.member (Susp.force avoid,tag) then fresh () else tag
        end
    in fresh end

  (* Restore the original premises and retire dead definitions before
     ordinary num transfer creates range facts for the named operands. *)
  fun simplify_bag_auxiliaries simplify (origins,boundary) census
      (checkpoint as (original_held,original_target)) context =
    let
      open Tactical Tactic
      fun split_label tm =
        case boolSyntax.strip_comb tm of
          (head,[tag,body]) =>
            if same_const head markerSyntax.label_tm
            then SOME (tag,body) else NONE
        | _ => NONE
      fun unlabel_defs [] tm =
            (case split_label tm of
               SOME (tag,body) =>
                 if Term.term_eq tag boundary
                 then SOME ([],body,strip_bag_label tm) else NONE
             | NONE => NONE)
        | unlabel_defs ((owner,tag) :: rest) tm =
            case split_label tm of
              SOME (present,inside) =>
                if not (Term.term_eq tag present) then NONE
                else if boolSyntax.is_imp_only inside then
                  let val (fact,body) = boolSyntax.dest_imp inside in
                    Option.map (fn (facts,body',under) =>
                      ((owner,fact) :: facts,body',
                       Thm.TRANS (strip_bag_label tm)
                         (Thm.AP_TERM (Term.rator inside) under)))
                      (unlabel_defs rest body)
                  end
                else if Term.term_eq inside boolSyntax.T then
                  SOME ([],inside,strip_bag_label tm)
                else
                  Option.map (fn (facts,body,under) =>
                    (facts,body,Thm.TRANS (strip_bag_label tm) under))
                    (unlabel_defs rest inside)
            | NONE => NONE
      (* A contextual rewrite can copy a tag into an antecedent or under
         a binder even when the expected outer labels are intact. *)
      fun no_scope_tags (premises,body,_) =
        let
          exception Owned
          val tags = HOLset.addList
            (HOLset.singleton Term.compare boundary,List.map #2 origins)
          val seen = SmtReplayCanon.new_pointer_table ()
          fun visit under tm = SmtPointerTable.memo seen tm (fn () =>
            if Term.is_var tm then
              if HOLset.member (tags,tm) then raise Owned else ()
            else if Term.is_comb tm then
              let val (f,x) = Term.dest_comb tm
              in visit under f; visit under x end
            else if Term.is_abs tm then
              visit true (#2 (SmtResource.term_binder_under under tm))
            else ())
        in
          (List.app (visit false) (body :: List.map #2 premises); true)
          handle Owned => false
               | ex as Feedback.HOL_ERR detail =>
                   if SmtResource.is_limit detail then false else raise ex
        end
      fun restore_scope prune held (premises,body,unlabel) _ =
        let
          val defs = List.mapPartial (fn (owner,fact) =>
            Option.map (fn v => (v,fact)) owner) premises
          val source_facts = List.mapPartial (fn (owner,fact) =>
            if Option.isSome owner then NONE else SOME fact) premises
          fun live_names () =
            let
              val edges = List.foldl (fn ((v,fact),table) =>
                Redblackmap.insert (table,v,fact))
                (Redblackmap.mkDict Term.compare) defs
              val vars = SmtReplayImport.FVL_dag
              val held_vars =
                case census of
                  SOME (previous,known) =>
                    if ListPair.allEq Portable.pointer_eq (previous,held)
                    then known else vars held Term.empty_tmset
                | NONE => vars held Term.empty_tmset
              fun visit (v, live) =
                if HOLset.member (live,v) then live
                else
                  case Redblackmap.peek (edges,v) of
                    NONE => live
                  | SOME fact => HOLset.foldl visit (HOLset.add (live,v))
                      (vars [fact] Term.empty_tmset)
            in HOLset.foldl visit Term.empty_tmset
                 (vars (body :: source_facts) held_vars)
            end
          val keep =
            if prune andalso not (null defs) then
              let val live = live_names ()
              in fn (v,_) => HOLset.member (live,v) end
            else Lib.K true
          val reduced = boolSyntax.list_mk_imp
            (List.map #2 (List.filter keep defs),body)
          fun strengthen proof =
            let
              val body_proof = List.foldl (fn (owned as (_,fact),th) =>
                if keep owned then Thm.MP th (Thm.ASSUME fact) else th)
                proof defs
              val expanded = List.foldr
                (fn ((_,fact),th) => Thm.DISCH fact th) body_proof premises
            in Thm.EQ_MP (Thm.SYM unlabel) expanded end
        in ([(List.revAppend (source_facts,held),reduced)], strengthen o hd)
        end
      fun from_checkpoint prune _ =
        case unlabel_defs origins original_target of
          SOME decoded => restore_scope prune original_held decoded
        | NONE => raise ERR "simplify_bag_auxiliaries"
                    "lost the original premise scope"
      fun finish (held,target) =
        if ListPair.allEq Portable.pointer_eq (original_held,held) then
          case unlabel_defs origins target of
            SOME decoded =>
              if Portable.pointer_eq (original_target,target) orelse
                 no_scope_tags decoded
              then SOME (fn _ => restore_scope true held decoded)
              else NONE
          | NONE => NONE
        else NONE
    in
      case simplify of
        NONE => from_checkpoint true checkpoint context
      | SOME next =>
          let
            val result as (goals,_) = next checkpoint context
            val finishes = List.map finish goals
          in
            if List.all Option.isSome finishes then
              ((fn _ => fn _ => result) THENL List.map valOf finishes)
                checkpoint context
            else
              (* Discard the speculative proof and simplify the unlabelled
                 checkpoint with all its definitions and source premises. *)
              (from_checkpoint false THEN next) checkpoint context
          end
    end

  (* New Int ranges are selected independently of the ordinary num transfer.
     In particular, word and natural arguments keep their original types. *)
  fun curried_bag_results simplify (input as (asms, concl)) context =
    let
      open Tactic Tactical

      val entangled = Susp.delay (fn () => goal_entangles_num_and_word input)
      val needs_range = needs_bag_count_range entangled

      fun transport (protect,record_transport)
          (selected,carries_counts) (held, current) context =
        let
          val uses = SmtReplayCanon.new_pointer_table ()
          fun relevant term = SmtPointerTable.memo uses term (fn () =>
            if boolSyntax.is_cond term then
              let val (_, left, right) = boolSyntax.dest_cond term
              in relevant left orelse relevant right end
            else if Term.is_comb term then
              let val (operator, argument) = Term.dest_comb term
              in relevant operator orelse relevant argument end
            else if Term.is_abs term then
              Option.isSome (HOLset.find (fn v => HOLset.member (selected,v))
                (SmtReplayImport.free_variables_dag term))
            else Term.is_var term andalso HOLset.member (selected,term))
          val expand = curried_bag_applications relevant
          (* Expose the bag applications before compacting nested sharing,
             so definitions use the same range as the observed reads. *)
          val (names, compact, restore) =
            case expand current of
              NONE => Option.getOpt
                (SmtCongruence.name_nested_with_sources protect NONE current,
                 ([],current,Lib.I))
            | SOME equation =>
                let
                  val exposed = boolSyntax.rhs (Thm.concl equation)
                  fun share tm =
                    let
                      val canonicalize = new_application_sharer
                        {share_abstractions = false, memoize = true}
                      val (shared, restore) = canonicalize tm
                      fun back theorem =
                        let val equality = Thm.TRANS equation
                              (restore (Thm.REFL shared))
                        in SmtReplayTermBridge.match_eq_mp (Thm.SYM equality)
                             theorem end
                    in (shared, back) end
                  fun unexpose theorem =
                    SmtReplayTermBridge.match_eq_mp (Thm.SYM equation) theorem
                in
                  Option.getOpt
                    (SmtCongruence.name_nested_with_sources protect
                       (SOME share) exposed,
                     ([],exposed,unexpose))
                end
          fun add_name ((v,source),heads) =
            if (has_count_result 1 v orelse Term.type_of v = numSyntax.num)
               andalso carries_counts source
            then HOLset.add (heads,v) else heads
          val selected = List.foldl add_name selected names
          val vars = SmtReplayImport.free_variables_dag compact
          val held_vars = SmtReplayImport.FVL_dag held Term.empty_tmset
          val free = HOLset.listItems (HOLset.difference
            (HOLset.intersection (selected,vars),held_vars))
          val (ranges, subgoals, restore_counts) =
            if null free then
              let val (subgoals, validate) =
                CONV_TAC (curried_bag_result_conversion selected)
                  (held,compact) context
              in ([],subgoals,validate) end
            else
              let
                val (ranges, initial, lifted, restore_free) =
                  free_bag_count_ranges free (held,compact)
                val (subgoals, validate) =
                  CONV_TAC (bag_result_conversion selected initial)
                    lifted context
              in (ranges,subgoals,restore_free o validate) end
          val () = if null names then () else
            record_transport (List.foldl (fn ((v,(g,_,_)),table) =>
              Redblackmap.insert (table,v,g))
              (Redblackmap.mkDict Term.compare) ranges, (held,held_vars))
        in (subgoals, restore o restore_counts) end

      fun prepare scope (goal as (_, current)) =
        let
          val ((_, named), _) = scope_bag_variables Z3LambdaArray ([],current)
          val plan as (selected,_) = curried_bag_result_heads needs_range named
        in
          if HOLset.isEmpty selected then raise Conv.UNCHANGED
          else
            let val name = if Portable.pointer_eq (named,current) then
                  Thm.REFL current else Thm.ALPHA current named
            in (CONV_TAC (fn _ => name) THEN transport scope plan) goal end
        end

      val next = Option.getOpt (simplify,ALL_TAC)
      fun work context =
        let
          val numeric = Lib.op_mk_set Term.term_eq
            (List.filter (fn a => goal_mentions_num ([],a)) asms)
          val scoped = Option.isSome simplify orelse not (null numeric)
          val held = List.filter (not o held_assumption numeric) asms
          val fresh_label = fresh_bag_scope_label (held,concl :: numeric)
          val boundary = Susp.delay fresh_label
          val source = List.map (fn a => (a,fresh_label ())) numeric
          val definitions = ref []
          val carriers = ref (Redblackmap.mkDict Term.compare)
          val census = ref NONE
          fun record_transport (vars,inventory) =
            (carriers := vars; census := SOME inventory)
          fun enclose tag = CONV_TAC (label_bag_scope tag)
          (* The labelled consequent distinguishes each constructed
             implication from a matching source subterm during naming. *)
          val move_source =
            if null source then ALL_TAC
            else enclose (Susp.force boundary) THEN MAP_EVERY
              (fn (a,tag) => UNDISCH_TAC a THEN enclose tag) source
          fun protect facts body =
            if not scoped orelse null facts then
              (boolSyntax.list_mk_imp (List.map #2 facts,body),Lib.I)
            else
              let
                val tagged = List.map (fn (v,a) => (v,a,fresh_label ()))
                  facts
                val () = definitions := List.map
                  (fn (v,_,tag) => (v,tag)) tagged
                val start = if null source then
                  label_bag_scope (Susp.force boundary) body
                  else Thm.REFL body
                fun prefix ((_,fact,tag),eq) =
                  let
                    val impl = Thm.AP_TERM
                      (Term.mk_comb (boolSyntax.implication,fact)) eq
                    val result = boolSyntax.rhs (Thm.concl impl)
                  in Thm.TRANS impl (label_bag_scope tag result)
                  end
                val eq = List.foldr prefix start tagged
              in (boolSyntax.rhs (Thm.concl eq),
                  Thm.EQ_MP (Thm.SYM eq))
              end
          val prepared = (move_source THEN
            prepare (protect,record_transport)) input context
          val origins = List.map (fn (v,tag) =>
            (SOME (Option.getOpt (Redblackmap.peek (!carriers,v),v)),tag))
            (!definitions) @ List.map (fn (_,tag) => (NONE,tag))
              (List.rev source)
          val finish =
            if null origins then next
            else
              let val scope = (origins,Susp.force boundary) in
                if null (!definitions)
                then simplify_bag_auxiliaries NONE scope NONE THEN next
                else simplify_bag_auxiliaries simplify scope (!census)
              end
        in (prepared,finish) end
      val outcome =
        if has_bag_count_ranges needs_range input then
          SOME (SmtResource.replay_step "curried bag preparation" work context)
          handle Conv.UNCHANGED => NONE
        else NONE
    in
      case outcome of
        NONE => next input context
      | SOME (prepared,finish) =>
          ((fn _ => fn _ => prepared) THEN finish) input context
    end

  val Z3_CURRIED_BAG_RESULTS_TAC = curried_bag_results NONE

  (* Lower comparisons and casts of marked bag reads before theorem
     discovery adds the opaque natural arithmetic bridge. *)
  fun Z3_WORD_BAG_COMPARE_TAC (goal as (asms,concl)) context =
    let
      open Tactic Tactical

      val roots = concl :: asms
      fun lower context =
        let
          val bags = Susp.delay (fn () => HOLset.addList
            (Term.empty_tmset,indexed_z3_bag_terms roots))
          fun marked bag = HOLset.member (Susp.force bags,bag)
          (* Beta reduction can leave the read of a marked lambda as
             Num (counts index). Match its bag before promoting it. *)
          fun projected index = Term.is_comb index andalso
            (let val (counts,element) = Term.dest_comb index
                 val v = Term.genvar (Term.type_of element)
             in marked (Term.mk_abs (v,
                  intSyntax.mk_Num (Term.mk_comb (counts,v)))) end)
          val rewrite = new_shared_preprocessor
            (bag_count_observations projected marked)
          fun conv term = Option.getOpt (rewrite term, Thm.REFL term)
        in
          (RULE_ASSUM_TAC (Conv.CONV_RULE conv) THEN CONV_TAC conv)
            goal context
        end
    in
      if has_bag_operator roots andalso goal_entangles_num_and_word goal then
        SmtResource.replay_step "bag count observations" lower context
      else ALL_TAC goal context
    end

  fun is_hol_string tm =
    same_type (Term.type_of tm, stringSyntax.string_ty)

  fun observes_hol_string tm =
    Term.is_const tm andalso
    List.exists (fn head => same_const tm head andalso
      Lib.can (Type.match_type (Term.type_of head)) (Term.type_of tm))
      hol_string_observers

  fun string_data_arguments (head, arguments) =
    if observes_hol_string head orelse List.exists (same_const head)
      [boolSyntax.equality, boolSyntax.conditional, boolSyntax.let_tm]
    then []
    else List.filter is_hol_string arguments

  fun has_string_data roots =
    List.exists (Library.exists_shared_subterm (fn tm =>
      Term.is_comb tm andalso not (stringSyntax.is_string_literal tm) andalso
      not (null (string_data_arguments (boolSyntax.strip_comb tm))))) roots

  val hol_string_content_conv =
    simpLib.SIMP_CONV hol_string_ss hol_string_content_rewrites

  (* Content operators use the code-point carrier. A mixed goal also
     compares strings as HOL data and retains those equalities. *)
  fun HOL_STRING_TO_SMT_TAC (goal as (asms, concl)) =
    let
      val roots = concl :: asms
      fun occurs predicate = List.exists
        (Library.exists_shared_subterm predicate) roots
      fun string_equality tm = boolSyntax.is_eq tm andalso
        is_hol_string (boolSyntax.lhs tm)
      fun transfer conv = Tactical.THEN
        (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv) goal
    in
      if not (occurs string_equality) then transfer HOL_STRING_TO_SMT_CONV
      else if not (List.exists
        (Library.exists_shared_atom (Lib.K false) observes_hol_string) roots)
      then Tactical.ALL_TAC goal
      else if has_string_data roots then transfer hol_string_content_conv
      else transfer HOL_STRING_TO_SMT_CONV
    end

  (* A left inverse links each observed string to its image. The image
     equation also connects applications of the injection to the native
     operators that express their contents. *)
  fun STRING_DATA_BRIDGE_TAC (goal as (asms, concl)) =
    let
      val roots = concl :: asms
      val observes = List.exists
        (Library.exists_shared_atom (Lib.K false) observes_hol_string) roots
    in
      if not observes orelse not (has_string_data roots) then
        Tactical.ALL_TAC goal
      else
        let
          val facts = ref empty_thmset
          val inverse = Drule.GEN_ALL smtstringTheory.smtstr_project_inj
          fun under bound =
            let
              val seen = SmtPointerTable.new
                {hint = SmtReplayImport.pointer_code 4, initial = 31,
                 plateau = Array.maxLen}
              fun record term =
                let
                  val variables = List.filter (fn v => HOLset.member (bound, v))
                    (Term.free_vars term)
                  fun add theorem =
                    let val fact = List.foldr (fn (v, th) => Thm.GEN v th)
                      theorem variables
                    in facts := HOLset.add (!facts, fact) end
                  val inverse_at_term = Thm.SPEC term inverse
                  val image =
                    Term.rand (boolSyntax.lhs (Thm.concl inverse_at_term))
                  fun describe_image () =
                    let val theorem = hol_string_content_conv image in
                      if Term.aconv image (boolSyntax.rhs (Thm.concl theorem))
                      then () else add theorem
                    end handle Conv.UNCHANGED => ()
                in
                  add inverse_at_term;
                  describe_image ()
                end
              fun visit tm =
                if not (SmtPointerTable.mark seen tm) then ()
                else if stringSyntax.is_string_literal tm then ()
                else if Term.is_abs tm then
                  let val (v, body) = Term.dest_abs tm
                  in under (HOLset.add (bound, v)) body end
                else if Term.is_comb tm then
                  let
                    val (head, arguments) = boolSyntax.strip_comb tm
                    val strings =
                      if is_injected_string tm orelse
                         (boolSyntax.is_eq tm andalso
                          is_hol_string (boolSyntax.lhs tm))
                      then arguments
                      else string_data_arguments (head, arguments)
                  in
                    List.app record strings;
                    visit head;
                    List.app visit arguments
                  end
                else ()
            in visit end
          val visit = under Term.empty_varset
          val _ = List.app visit roots
        in Tactical.MAP_EVERY Tactic.ASSUME_TAC (HOLset.listItems (!facts)) goal
        end
    end

  val NATIVE_FLOAT_TO_SMT_TAC =
    Tactical.THEN
      (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE NATIVE_FLOAT_TO_SMT_CONV),
       Tactic.CONV_TAC NATIVE_FLOAT_TO_SMT_CONV)

  val DATATYPE_TO_SMT_TAC =
    Tactical.THEN
      (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE DATATYPE_TO_SMT_CONV),
       Tactic.CONV_TAC DATATYPE_TO_SMT_CONV)

  (* Where [missing] says that a constant lacks arguments, it is stated as
     a function of them. *)
  fun expand_partial_conv missing =
    let
      val seen = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 31,
         plateau = Array.maxLen}
      fun eta 0 function = Thm.REFL function
        | eta count function =
            let
              val x = Term.genvar (Lib.fst (Type.dom_rng (Term.type_of function)))
              val expanded = Thm.SYM (Drule.ETA_CONV
                (Term.mk_abs (x, Term.mk_comb (function, x))))
            in
              Conv.RIGHT_CONV_RULE (Conv.ABS_CONV (eta (count - 1))) expanded
            end
      fun original tm NONE = Thm.REFL tm
        | original _ (SOME theorem) = theorem
      fun visit tm =
        SmtPointerTable.memo seen tm (fn () =>
          if Term.is_abs tm then
            let val (v, body) = Term.dest_abs tm
            in Option.map (Thm.ABS v) (visit body) end
          else
            let
              val (head, arguments) = boolSyntax.strip_comb tm
              val head_eq = if Term.is_abs head then visit head else NONE
              val inputs = List.map (fn argument => (argument, visit argument))
                arguments
              val changed = Option.isSome head_eq orelse
                List.exists (Option.isSome o Lib.snd) inputs
              val count =
                if Term.is_const head then missing head arguments else 0
            in
              if not changed andalso count = 0 then NONE
              else
                let
                  val theorem = if not changed then Thm.REFL tm
                    else List.foldl (fn ((argument, eq), th) =>
                      Thm.MK_COMB (th, original argument eq))
                      (original head head_eq) inputs
                in
                  SOME (if count = 0 then theorem
                        else Conv.RIGHT_CONV_RULE (eta count) theorem)
                end
            end)
    in fn tm => case visit tm of
      SOME theorem => theorem
    | NONE => raise Conv.UNCHANGED
    end

  (* The operations on num are arithmetic only where they are applied to all
     their arguments. *)
  fun missing_num_arguments head arguments =
    let
      fun lacks arity operation =
        if same_const head operation then
          SOME (Int.max (0, arity - List.length arguments))
        else NONE
      val operations =
        lacks 1 numSyntax.suc_tm ::
        List.map (lacks 2)
          [numSyntax.plus_tm, numSyntax.minus_tm, numSyntax.mult_tm,
           numSyntax.div_tm, numSyntax.mod_tm, numSyntax.exp_tm,
           numSyntax.min_tm, numSyntax.max_tm]
    in
      case List.mapPartial Lib.I operations of
        missing :: _ => missing
      | [] => 0
    end

  (* Data positions can retain HOL num values after arithmetic transfer.
     Give such a value its integer image at the consumer, so that a
     conditional in an opaque function argument can still use the ordinary
     residual arithmetic path. *)
  fun DATA_NUM_TAC dialect goal =
    let
      val entangled = goal_entangles_num_and_word goal
      val bags = Susp.delay (fn () => query_bag_terms dialect false goal)
      val ground = ref Term.empty_tmset
      val has_bound_image = ref false
      val roundtrip_facts = ref empty_thmset
      val choice_facts = ref ([] : Thm.thm list)
      val bound_nodes = SmtReplayCanon.new_pointer_table ()
      val next_bound_node = ref 0
      fun bound_node tm = SmtPointerTable.memo bound_nodes tm (fn () =>
        let val id = !next_bound_node in next_bound_node := id + 1; id end)
      (* Distinct abstractions may give duplicate facts. Comparing their
         bodies is unnecessary for deduplicating the common set spines. *)
      val compare_choices = Susp.delay (fn () =>
        SmtReplayTermBridge.new_term_order_with_binder_order
          (fn (l, r) => Int.compare (bound_node l, bound_node r)) ())
      fun choice_table () = Susp.delay (fn () => ref (Redblackset.empty
        (Lib.pair_compare (Susp.force compare_choices,
                           Portable.list_compare Term.compare))))
      val choice_ranges = choice_table ()
      val choice_values = choice_table ()
      val nat_set = pred_setSyntax.mk_set_type numSyntax.num
      val has_natural_singleton = Susp.delay (fn () =>
        List.exists (Library.exists_shared_subterm (fn tm =>
          pred_setSyntax.is_sing tm andalso
          same_type (Term.type_of (Term.rand tm), nat_set)))
          (#2 goal :: #1 goal))
      val lower = simpLib.SIMP_CONV pureSimps.pure_ss num_transfer_rewrites
      fun arithmetic tm =
        same_type (Term.type_of tm, numSyntax.num) andalso
        (numSyntax.is_numeral tm orelse
         not entangled andalso
         is_num_transfer_const (Lib.fst (boolSyntax.strip_comb tm)))
      fun scoped_variables bound tm =
        if HOLset.isEmpty bound then []
        else List.filter (fn v => HOLset.member (bound, v))
          (HOLset.listItems (SmtReplayImport.free_variables_dag tm))
      fun remember_image bound tm =
        let val argument = intSyntax.dest_Num tm in
          if not (null (scoped_variables bound argument))
          then has_bound_image := true
          else ground := HOLset.add (!ground, argument)
        end
      fun image_conversion bound =
        let
          val seen = Susp.delay SmtReplayCanon.new_pointer_table
          val share = Susp.delay (fn () => new_application_sharer
            {share_abstractions = false, memoize = true})
          fun conditional tm = same_type (Term.type_of tm, numSyntax.num)
            andalso boolSyntax.is_cond tm
          fun convert tm = SmtPointerTable.memo (Susp.force seen) tm (fn () =>
            if conditional tm then
              anchor_preprocessing tm (Conv.BINOP_CONV convert tm)
            else if intSyntax.is_Num tm then
              (remember_image bound tm; Thm.REFL tm)
            else if arithmetic tm then
              let
                val theorem = Thm.SYM (Thm.SPEC tm integerTheory.NUM_OF_INT)
                val theorem =
                  if numSyntax.is_numeral tm then theorem
                  else Conv.RIGHT_CONV_RULE (Conv.RAND_CONV lower) theorem
                val _ = remember_image bound
                  (boolSyntax.rhs (Thm.concl theorem))
              in theorem end
            else Thm.REFL tm)
        in fn tm =>
          if conditional tm then
            let val (shared, restore) = Susp.force share tm
            in restore (convert shared) end
          else convert tm
        end
      (* Keep native literal counts after visiting their element payloads.
         Array count reads already have an Int representation. *)
      fun body_image image abstraction v tm =
        if ((dialect = Standard27 andalso is_bag_type abstraction andalso
             is_parsed_bag_literal abstraction) orelse
            (intSyntax.is_Num tm andalso Term.is_comb (Term.rand tm) andalso
             Term.aconv (Term.rand (Term.rand tm)) v)) andalso
           HOLset.member (Susp.force bags, abstraction)
        then Thm.REFL tm
        else image tm
      val arithmetic_cache = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 31,
         plateau = Array.maxLen}
      fun arithmetic_operand tm =
        SmtPointerTable.memo arithmetic_cache tm (fn () =>
          if boolSyntax.is_cond tm then
            let val (_, left, right) = boolSyntax.dest_cond tm
            in arithmetic_operand left andalso arithmetic_operand right end
          else arithmetic tm)

      fun remember_data_facts bound tm theorems =
        let
          val variables = scoped_variables bound tm
          fun remember theorem =
            let val fact = List.foldr (fn (v, th) => Thm.GEN v th)
              (Thm.SPEC tm theorem) variables
            in roundtrip_facts := HOLset.add (!roundtrip_facts, fact) end
        in List.app remember theorems end

      (* A selector still has its HOL field sort in the datatype. Relate
         that field to its integer view when arithmetic reads it. *)
      fun selector_roundtrip bound tm =
        case parser_datatype_case tm of
          SOME (ParserSelector _) =>
            remember_data_facts bound tm [integerTheory.NUM_OF_INT]
        | _ => ()

      (* Arithmetic reads need the range of CHOICE. Its natural value
         also needs the roundtrip when used as data, such as a set index. *)
      fun choice_roundtrip bound application =
        let
          val value = Term.rand application
          val operator = Term.rator application
        in
          if pred_setSyntax.is_choice value andalso
             same_type (Term.type_of value, numSyntax.num) then
            let
              val set = Term.rand value
              val variables = scoped_variables bound set
              val key = (set, variables)
              fun remember table law =
                let val seen = Susp.force table in
                  if Redblackset.member (!seen, key) then ()
                  else
                    let val fact = List.foldr (fn (v, th) => Thm.GEN v th)
                      (Thm.SPEC value law) variables
                    in
                      seen := Redblackset.add (!seen, key);
                      choice_facts := fact :: !choice_facts
                    end
                end
            in
              remember choice_ranges integerTheory.INT_POS;
              if same_const operator int_of_num_tm orelse
                 same_const operator intSyntax.int_injection then ()
              else remember choice_values integerTheory.NUM_OF_INT
            end
          else ()
        end

      fun data_term bound image tm =
        let
          val (head, arguments) = boolSyntax.strip_comb tm
          val _ = choice_roundtrip bound tm
          fun image_arguments () = List.foldl (fn (argument, theorem) =>
            Thm.MK_COMB (theorem, image argument))
            (Thm.REFL head) arguments
        in
          if boolSyntax.is_eq tm then
            let val (left, right) = boolSyntax.dest_eq tm in
              if not entangled andalso
                 same_type (Term.type_of left, numSyntax.num) andalso
                 arithmetic_operand left andalso arithmetic_operand right
              then lower tm
              else image_arguments ()
            end
          else if same_const head pred_setSyntax.in_tm then
            (case arguments of
               [_, set] =>
                 if same_type (Term.type_of set, nat_set) andalso
                    Susp.force has_natural_singleton
                 then Conv.LAND_CONV image tm else Thm.REFL tm
             | _ => Thm.REFL tm)
          else if same_type (Term.type_of (Term.rator tm), nat_set)
          then
            if Susp.force has_natural_singleton
            then Conv.RAND_CONV image tm else Thm.REFL tm
          else if pred_setSyntax.is_insert tm orelse
             same_const head stringSyntax.chr_tm orelse
             (Term.is_const head andalso TypeBase.is_constructor head andalso
              not (Lib.mem (#Thy (Term.dest_thy_const head))
                     ["num", "smtstring"]))
          then image_arguments ()
          else
            (case arguments of
               [argument] =>
                 if same_const head int_of_num_tm orelse
                    same_const head intSyntax.int_injection
                 then selector_roundtrip bound argument
                 else ()
             | _ => ();
             Thm.REFL tm)
        end
      fun under_binders bound =
        let
          (* Reuse the image proofs only within this binder context, where
             their index terms induce the same range facts. *)
          val image = image_conversion bound
          val seen = SmtPointerTable.new
            {hint = SmtReplayImport.pointer_code 4, initial = 31,
             plateau = Array.maxLen}
          fun visit tm = SmtPointerTable.memo seen tm (fn () =>
            if stringSyntax.is_string_literal tm orelse
               Lib.can native_string_literal tm then Thm.REFL tm
            else if Term.is_abs tm then
              let
                val (v, body) = Term.dest_abs tm
                val inner = HOLset.add (bound, v)
                val (inner_image, inner_visit) = under_binders inner
              in
                Thm.ABS v (Conv.RIGHT_CONV_RULE (body_image inner_image tm v)
                  (inner_visit body))
              end
            else if Term.is_comb tm then
              Conv.THENC (Conv.COMB_CONV visit, data_term bound image) tm
            else Thm.REFL tm)
        in (image, visit) end
      val (_, data) = under_binders Term.empty_varset
      val conv =
        if entangled then data
        else Conv.THENC (expand_partial_conv missing_num_arguments, data)
      fun num_facts goal =
        let
          val facts = List.map (fn argument =>
            Thm.SPEC argument integerTheory.INT_OF_NUM)
            (HOLset.listItems (!ground))
          val facts =
            List.revAppend (!choice_facts,
              HOLset.listItems (!roundtrip_facts)) @
            (if !has_bound_image then integerTheory.INT_OF_NUM :: facts
             else facts)
        in Tactical.MAP_EVERY Tactic.ASSUME_TAC facts goal end
    in
      Tactical.THEN
        (Tactical.THEN
           (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv),
         num_facts) goal
    end

  (* A string that data holds is an opaque value to the solver, so the
     literals are told apart. *)
  fun DISTINCT_STRINGS_TAC (goal as (assumptions, conclusion)) =
    let
      val found = ref Term.empty_tmset
      val seen = SmtPointerTable.new
        {hint = SmtReplayImport.pointer_code 4, initial = 31,
         plateau = Array.maxLen}
      fun visit tm =
        if not (SmtPointerTable.mark seen tm) then ()
        else if stringSyntax.is_string_literal tm then
          found := HOLset.add (!found, tm)
        else if Lib.can native_string_literal tm then ()
        else if Term.is_comb tm then
          let val (operator, argument) = Term.dest_comb tm
          in visit operator; visit argument end
        else if Term.is_abs tm then visit (Term.body tm)
        else ()
      val _ = List.app visit (conclusion :: assumptions)
    in
      case HOLset.listItems (!found) of
        literals as _ :: _ :: _ =>
          let val distinct = listSyntax.mk_all_distinct
            (listSyntax.mk_list (literals, stringSyntax.string_ty))
          in Tactic.ASSUME_TAC
            (Drule.EQT_ELIM (computeLib.EVAL_CONV distinct)) goal end
      | _ => Tactical.ALL_TAC goal
    end

  (* This tactic calls ASSUME_TAC on theorems that are deemed necessary for SMT
     solvers to solve the goal (but only if `include_theorems` is true) *)
  fun ADD_THEOREMS_TAC g =
  let
    val (asms, concl) = g
    val goal_terms = concl :: asms

    val thms_to_add =
      if !include_theorems then
        get_thms (goal_entangles_num_and_word g) (goal_terms, empty_thmset)
      else
        []

    val tactic = Tactical.MAP_EVERY Tactic.ASSUME_TAC thms_to_add
  in
    tactic g
  end

  (* ADD_THEOREMS_TAC contributes global definition theorems as assumptions.
     Simplify each one in isolation afterwards: this removes definitions that
     have become reflexive after the semantic num-to-int transfer, without
     treating the assumptions themselves as rewrite rules. *)
  fun CLEANUP_ASSUMPTIONS_TAC g =
  let
    open Tactic Tactical
    val preserve_num = goal_entangles_num_and_word g
    fun is_true tm =
      Term.aconv tm boolSyntax.T orelse
      (let val (_, body) = boolSyntax.dest_forall tm
       in is_true body end
       handle Feedback.HOL_ERR _ => false)
    fun cleanup thm =
    let
      (* The transfer rewrites would erase the retained num bridge laws. *)
      val thm =
        if preserve_num then
          simpLib.SIMP_RULE pureSimps.pure_ss [boolTheory.REFL_CLAUSE]
            (Conv.CONV_RULE NUMERAL_TO_INT_CONV thm)
        else
          simpLib.SIMP_RULE pureSimps.pure_ss
            (boolTheory.REFL_CLAUSE :: num_transfer_rewrites) thm
    in
      if is_true (Thm.concl thm) then
        ALL_TAC
      else
        ASSUME_TAC thm
    end
  in
    (* each assumption once, in its order *)
    POP_ASSUM_LIST (MAP_EVERY cleanup o List.rev) g
  end

  fun has_applied_constant head =
    Library.exists_shared_subterm (fn tm =>
      Term.is_comb tm andalso Term.same_const (Term.rator tm) head)

  val has_set_complement = has_applied_constant pred_setSyntax.compl_tm

  val card_operand_cong = Thm.REFL (pred_setSyntax.mk_card
    (Term.mk_var ("card_set", pred_setSyntax.mk_set_type Type.alpha)))

local
  (* Checked CARD keeps finite set atoms native, while unrelated non-finite
     atoms still lower to predicates. Native-by-default mode only lowers
     operands outside the printer's native grammar. *)
  fun needs_set_expansion (native_set_term,finite_set_term) expand_native
      finite_terms tm =
  let
    val (rator, rands) = boolSyntax.strip_comb tm
    fun unsupported set = is_set_type set andalso
      (not (native_set_term set) orelse
       (expand_native andalso
        not (List.all (finite_set_term finite_terms)
          (collect_native_set_terms (set_marker_operations Standard27)
            set [set])) andalso
        not (has_set_complement tm)))
  in
    if same_const rator pred_setSyntax.in_tm then
      (case rands of [_, set] => unsupported set | _ => false)
    else if same_const rator pred_setSyntax.subset_tm then
      (case rands of [left, right] => unsupported left orelse unsupported right
       | _ => false)
    else if same_const rator boolSyntax.equality then
      (case rands of [left, right] =>
         is_set_type left andalso is_set_type right andalso
         (unsupported left orelse unsupported right)
       | _ => false)
    else
      false
  end

  fun new_set_expansion_test () =
    let val {native_set_term,finite_set_term,...} =
          new_term_backend_selection ()
    in needs_set_expansion (native_set_term,finite_set_term) end

  fun new_set_preprocess_conv expand_native finite_terms =
    let
      val needs_expansion = new_set_expansion_test () expand_native finite_terms
      fun convert tm =
        if needs_expansion tm then
          simpLib.SIMP_CONV
            (simpLib.mk_simpset [pred_setSimps.SET_SPEC_ss])
            [simpLib.Cong card_operand_cong,
             pred_setTheory.SPECIFICATION, pred_setTheory.GSPEC_ETA,
             pred_setTheory.EMPTY_DEF, pred_setTheory.UNIV_DEF,
             pred_setTheory.UNION_DEF, pred_setTheory.INTER_DEF] tm
        else
          raise Conv.UNCHANGED
    in convert end
in

  (* Set simplification rewrites the assumptions too.  An assumption left
     with IN or a bare EMPTY would mark a set as an SMT Array while the
     simplified conclusion uses the same set as a function. *)
  fun NATIVE_SET_SIMP_TAC g =
    let val conv =
          Conv.TOP_DEPTH_CONV (new_set_preprocess_conv false []) in
      Tactical.THEN
        (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv) g
    end

  (* The predicate encoding of checked mode, on the assumptions as well.
     Applied EMPTY and UNIV unfold.  The sets themselves stay EMPTY and UNIV,
     and a constant predicate that is the operand of a set operation or of an
     equation becomes one of them: {e} stays e INSERT EMPTY, because an SMT
     Array store cannot take a lambda.  A constant predicate anywhere else
     stays a function. *)
  val PREDICATE_SET_SIMP_TAC =
    let
      val ss = simpLib.mk_simpset [pred_setSimps.SET_SPEC_ss]
      val thms = [pred_setTheory.SPECIFICATION, pred_setTheory.GSPEC_ETA,
        pred_setTheory.EMPTY_applied,
        Drule.EQT_INTRO (Drule.SPEC_ALL pred_setTheory.UNIV_applied),
        pred_setTheory.UNION_DEF, pred_setTheory.INTER_DEF]
      val named_set_conv = Conv.ORELSEC
        (Conv.REWR_CONV (Conv.GSYM pred_setTheory.EMPTY_DEF),
         Conv.REWR_CONV (Conv.GSYM pred_setTheory.UNIV_DEF))
      fun operand_conv tm =
        let val (head, _) = boolSyntax.strip_comb (Term.rator tm) in
          if same_const boolSyntax.equality head orelse
             is_native_set_head head orelse
             same_const pred_setSyntax.finite_tm head then
            Conv.RAND_CONV named_set_conv tm
          else raise ERR "operand_conv" "not a set operation"
        end
      val conv = Conv.DEPTH_CONV operand_conv
    in
      Tactical.THEN
        (Tactical.THEN
           (Tactic.RULE_ASSUM_TAC (simpLib.SIMP_RULE ss thms),
            simpLib.SIMP_TAC ss thms),
         Tactical.THEN
           (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv))
    end

  fun CHECKED_SET_SIMP_TAC preserve_native_card g =
    if preserve_native_card andalso
        List.exists (has_applied_constant pred_setSyntax.card_tm)
          (#1 g @ [#2 g]) then
      let
        val finite_terms = List.mapPartial finite_set_hypothesis (#1 g)
        val conv =
          Conv.TOP_DEPTH_CONV (new_set_preprocess_conv true finite_terms)
      in
        Tactical.THEN
          (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv) g
      end
    else if List.exists has_set_complement (#1 g @ [#2 g]) then
      NATIVE_SET_SIMP_TAC g
    else
      PREDICATE_SET_SIMP_TAC g
end

  (* Constants of the supported theories that the translation has no symbol
     for, stated by the operations it has in the interpreted question.
     Partial applications can be expanded before these equations apply. *)
  val definition_rewrites =
    let open arithmeticTheory in
      [pred_setTheory.FINITE_EMPTY, pred_setTheory.FINITE_INSERT,
       pred_setTheory.FINITE_UNION, pred_setTheory.FINITE_DELETE,
       PRE_SUB1, ODD_EVEN, EVEN_MOD2, DIV2_def, ABS_DIFF_def,
       num_case_compute, CEILING_DIV_def, CEILING_MOD_def, bool_to_bit_def,
       HolSmtTheory.MODEQ_MOD, HolSmtTheory.divides_MOD,
       prim_recTheory.measure_thm, prim_recTheory.wellfounded_def,
       pred_setTheory.REST_DEF, pred_setTheory.partitions_def,
       pred_setTheory.countable_def, boolTheory.EXISTS_UNIQUE_DEF,
       intExtensionTheory.SGN_def,
       realTheory.real_sgn,
       realTheory.nonzerop_def, intrealTheory.frac_def,
       integerTheory.INT_DIVIDES_MOD0]
    end @
    let open HolSmtTheory in
      [IS_SOME_smt, optionTheory.IS_NONE_EQ_NONE, OPTION_ALL_smt,
       OPTION_APPLY_smt, OPTION_BIND_smt, OPTION_CHOICE_smt,
       OPTION_GUARD_smt, OPTION_IGNORE_BIND_smt, OPTION_JOIN_smt,
       OPTION_MAP_smt, OPTION_MAP2_smt, optionTheory.OPTION_MCOMP_def,
       OPTREL_smt, ISL_smt, ISR_smt, SUM_ALL_smt, SUM_MAP_smt,
       sumTheory.old_sum_case_def, SUM_REL_smt]
    end @
    let open pairTheory in
      [UNCURRY, HolSmtTheory.FORALL_UNCURRY_smt,
       HolSmtTheory.EXISTS_UNCURRY_smt, PAIR_MAP, PROD_ALL_def, SWAP_def,
       HolSmtTheory.LEX_smt, HolSmtTheory.RPROD_smt]
    end @
    let open combinTheory in
      [I_THM, K_THM, S_THM, C_THM, W_THM, o_THM, APP_DEF, FAIL_THM,
       RESTRICTION, ASSOC_DEF, COMM_DEF, FCOMM_DEF, LEFT_ID_DEF,
       RIGHT_ID_DEF, MONOID_DEF, EXTENSIONAL_def]
    end @
    [boolTheory.RES_FORALL_THM, boolTheory.RES_EXISTS_THM] @
    [listTheory.NULL_EQ, listTheory.SNOC_APPEND, listTheory.LIST_GUARD_def,
     listTheory.UNIQUE_DEF, listTheory.SET_REL_def, listTheory.oEL_THM,
     HolSmtTheory.smt_list_mem, HolSmtTheory.smt_list_el,
     HolSmtTheory.smt_list_hd,
     rich_listTheory.common_prefixes_def, HolSmtTheory.oHD_smt] @
    [ternaryComparisonsTheory.num_compare_def] @
    let open stringTheory in
      [isLower_def, isUpper_def, isDigit_def, isAlpha_def, isHexDigit_def,
       isAlphaNum_def, isPrint_def, isSpace_def, isGraph_def, isPunct_def,
       isAscii_def, isCntrl_def, toLower_def, toUpper_def, char_lt_def,
       char_le_def, char_gt_def, char_ge_def, char_size_def, STR_def, SUB_def,
       IMPLODE_EXPLODE_I, ORD_11, CHR_ORD, ORD_CHR_RWT,
       HolSmtTheory.char_eq_ORD, TOCHAR_def, char_compare_def,
       HolSmtTheory.DEST_STRING_smt]
    end @
    let open smtstringTheory in
      [smtstr_lower_code_def, smtstr_upper_code_def, smtstr_size_def, wfstr,
       re_nullable_correct,
       Conv.GSYM smtstringTheory.smt_in_re_star_digit]
    end

  (* The condition under which a character literal has its code. *)
  val character_code_ss = simpLib.conv_ss
    {name = "HolSmt character code", trace = 2,
     key = SOME ([], numSyntax.mk_less (Term.mk_var ("n", numSyntax.num),
       numSyntax.term_of_int 256)),
     conv = Lib.K (Lib.K reduceLib.LT_CONV)}

  (* How the solver has sets.  [NativeSetAlgebra] and
     [UninterpretedSetAlgebra] tell whether it has the union, intersection and
     difference of two sets as operators on sets that are equated or included.
     With [PredicateSets] a set is nothing but a function to bool: every set
     operation is unfolded, so that each type has one SMT sort. *)
  datatype set_algebra =
    NativeSetAlgebra | UninterpretedSetAlgebra | PredicateSets

  (* The interpreted question.  [simp_tac] leaves these constants
     uninterpreted; here they are unfolded by their definitions before it,
     and the sets that this applies to elements again after it.  This is only
     asked after the first question, because an unfolded constant is no longer
     connected to the same constant elsewhere in the goal where it is not
     unfolded, as in a partial application or an equation between sets. *)
  local
    open pred_setTheory

    val applied = Rewrite.PURE_REWRITE_RULE [SPECIFICATION]

    (* membership in the sets that only these equations interpret *)
    val derived_sets = [IN_IMAGE, IN_BIGUNION, IN_BIGINTER, IN_CROSS,
      IN_PREIMAGE, IN_COUNT, IN_POW, IN_disjUNION, IN_FUNSET, IN_DFUNSET,
      HolSmtTheory.IN_setFST_smt, HolSmtTheory.IN_setSND_smt,
      HolSmtTheory.IN_SUM_FIN_smt,
       HolSmtTheory.IN_setL_smt, HolSmtTheory.IN_setR_smt]

    val membership = [SPECIFICATION, DIFF_applied, DELETE_applied,
      INSERT_applied] @
      List.map applied ([IN_UNION, IN_INTER, IN_COMPL] @ derived_sets)

    val definitions = [DISJOINT_DEF, PSUBSET_DEF, INJ_DEF,
      SURJ_DEF, BIJ_DEF, SING_DEF, HAS_SIZE, pairwise_def, disjoint,
      relationTheory.RC_DEF, REL_RESTRICT_DEF, equiv_on_def,
      is_measure_maximal_def, refines_def, closure_comm_assoc_fun_def,
      partition_def, from_def]

    (* A set comprehension applied to an element. *)
    val comprehension_conv = Conv.THENC
      (Conv.REWR_CONV (Conv.GSYM SPECIFICATION),
       simpLib.SIMP_CONV
         (simpLib.mk_simpset [pred_setSimps.SET_SPEC_ss]) [])

    (* The first question has inclusion and equation of sets, but not every
       set operator under them.  A relation between sets is stated by
       membership where it mentions such an operator. *)
    val pred_set_const = List.map (fn name =>
      Term.prim_mk_const {Thy = "pred_set", Name = name})

    (* the operator of a theorem about membership *)
    fun set_of theorem =
      let
        val clause = List.hd (boolSyntax.strip_conj (Lib.snd
          (boolSyntax.strip_forall (Thm.concl theorem))))
        val member = boolSyntax.lhs (Lib.snd (boolSyntax.strip_forall clause))
      in
        Lib.fst (boolSyntax.strip_comb (Term.rand member))
      end

    val unfolded_sets =
      pred_set_const ["GSPEC"] @ List.map set_of derived_sets

    fun mentions operators tm =
      Lib.can (HolKernel.find_term (fn t => Term.is_const t andalso
        List.exists (Term.same_const t) operators)) tm

    fun unfold_relation relation_unfolds theorem tm =
      if relation_unfolds tm then Conv.REWR_CONV theorem tm
      else raise ERR "unfold_relation" "no operator to unfold"

    (* A set that no element is applied to, stated by the function that it
       is. *)
    val gspec_tm =
      Term.prim_mk_const {Thy = "pred_set", Name = "GSPEC"}

    val set_function_conv =
      let
        val rewrite_conv = Conv.FIRST_CONV (List.map Conv.REWR_CONV
          ([EMPTY_applied,
            Drule.EQT_INTRO (Drule.SPEC_ALL UNIV_applied)] @
           List.concat (List.map Drule.BODY_CONJUNCTS (List.tl membership))))
        fun applied_conv set application =
          if Term.is_comb set andalso
             same_const gspec_tm (Term.rator set) then
            comprehension_conv application
          else rewrite_conv application
      in
        fn tm =>
          let
            val (dom, _) = Type.dom_rng (Term.type_of tm)
            val x = Term.variant (Term.free_vars tm) (Term.mk_var ("x", dom))
            val application = Term.mk_comb (tm, x)
            val unfolded = Thm.ABS x (applied_conv tm application)
            val eta = Drule.ETA_CONV (Term.mk_abs (x, application))
          in
            Thm.TRANS (Thm.SYM eta) unfolded
          end
      end

    val membership_ss = simpLib.++ (pureSimps.pure_ss, simpLib.conv_ss
      {name = "HolSmt set comprehension", trace = 2,
       key = SOME ([], Term.list_mk_comb (Term.prim_mk_const
         {Thy = "pred_set", Name = "GSPEC"}, [Term.mk_var ("f",
         Type.--> (Type.beta, pairSyntax.mk_prod (Type.alpha, Type.bool))),
         Term.mk_var ("x", Type.alpha)])),
       conv = Lib.K (Lib.K comprehension_conv)})

    fun definition_ss relation_unfolds = List.foldl (simpLib.++ o Lib.swap)
      membership_ss
      [character_code_ss, Library.word_definition_ss, simpLib.std_conv_ss
      {name = "HolSmt set inclusion",
       pats = [pred_setSyntax.mk_subset
         (Term.mk_var ("s", Type.--> (Type.alpha, Type.bool)),
          Term.mk_var ("t", Type.--> (Type.alpha, Type.bool)))],
       conv = unfold_relation relation_unfolds SUBSET_DEF},
       simpLib.conv_ss
      {name = "HolSmt set equation", trace = 2,
       key = SOME ([], boolSyntax.mk_eq (Term.mk_var ("s",
         Type.--> (Type.alpha, Type.bool)), Term.mk_var ("t",
         Type.--> (Type.alpha, Type.bool)))),
       conv = Lib.K (Lib.K (unfold_relation relation_unfolds EXTENSION))}]

    val native_algebra_ss = definition_ss (mentions unfolded_sets)
    val uninterpreted_algebra_ss = definition_ss (mentions
      (pred_set_const ["UNION", "INTER", "DIFF"] @ unfolded_sets))
    val predicate_sets_ss = definition_ss (Lib.K true)

    fun unfold ss thms = Tactical.THEN
      (Tactic.RULE_ASSUM_TAC (simpLib.SIMP_RULE ss thms),
       simpLib.SIMP_TAC ss thms)
  in
    (* Divisibility by a literal is stated as in the first question, and not
       by the definition with its [%] by a variable divisor. *)
    val literal_divides_tac =
      let val conv = Conv.DEPTH_CONV INT_DIVIDES_LITERAL_MOD_CONV
      in
        Tactical.THEN
          (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv)
      end

    (* FINITE is inductive, so the solver keeps it uninterpreted: what is
       true of the sets that the goal applies it, or SUBSET, to is assumed.
       The equations for the other set operations are among
       [definition_rewrites]. *)
    local
      val finite_tm = pred_setSyntax.finite_tm
      fun is_app name arity tm =
        let val (head, arguments) = boolSyntax.strip_comb tm in
          Term.is_const head andalso
          #Thy (Term.dest_thy_const head) = "pred_set" andalso
          #Name (Term.dest_thy_const head) = name andalso
          List.length arguments = arity
        end
      (* [!s. FINITE s ==> !x. P] at [s] and [x], as an implication *)
      fun implication theorem set argument =
        let val at_set = Drule.ISPEC set theorem
        in
          Thm.DISCH (Lib.fst (boolSyntax.dest_imp (Thm.concl at_set)))
            (Drule.ISPEC argument (Drule.UNDISCH at_set))
        end
      fun inter_right set other =
        Conv.CONV_RULE
          (Conv.RAND_CONV (Conv.RAND_CONV (Conv.REWR_CONV
            (Drule.ISPECL [set, other] pred_setTheory.INTER_COMM))))
          (implication pred_setTheory.INTER_FINITE set other)
      fun set_facts seen set facts =
        if not (SmtPointerTable.mark seen set) then facts
        else
          let
            val arguments = Lib.snd (boolSyntax.strip_comb set)
            fun first () = List.hd arguments
            fun second () = List.nth (arguments, 1)
          in
            if is_app "IMAGE" 2 set then
              set_facts seen (second ())
                (implication pred_setTheory.IMAGE_FINITE
                  (second ()) (first ()) :: facts)
            else if is_app "DIFF" 2 set then
              set_facts seen (first ())
                (implication pred_setTheory.FINITE_DIFF
                  (first ()) (second ()) :: facts)
            else if is_app "INTER" 2 set then
              set_facts seen (first ()) (set_facts seen (second ())
                (implication pred_setTheory.INTER_FINITE
                   (first ()) (second ()) ::
                 inter_right (second ()) (first ()) :: facts))
            else if is_app "UNION" 2 set then
              set_facts seen (first ()) (set_facts seen (second ()) facts)
            else if is_app "INSERT" 2 set then set_facts seen (second ()) facts
            else if is_app "DELETE" 2 set then set_facts seen (first ()) facts
            else facts
          end
      fun subset_fact inclusion =
        let val (subset, set) = pred_setSyntax.dest_subset inclusion
        in implication pred_setTheory.SUBSET_FINITE set subset end
    in
      fun finite_facts_tac (goal as (assumptions, conclusion)) =
        let
          val terms = conclusion :: assumptions
          val seen = SmtPointerTable.new
            {hint = SmtReplayImport.pointer_code 4, initial = 31,
             plateau = Array.maxLen}
          val applications = ref []
          val subsets = ref []
          fun scan tm =
            if not (SmtPointerTable.mark seen tm) then ()
            else if Term.is_comb tm then
              let val (rator, rand) = Term.dest_comb tm in
                if same_const finite_tm rator then
                  applications := rand :: !applications
                else if pred_setSyntax.is_subset tm then
                  subsets := tm :: !subsets
                else ();
                scan rator;
                scan rand
              end
            else if Term.is_abs tm then scan (Term.body tm)
            else ()
          val _ = List.app scan terms
          val facts =
            if List.null (!applications) then []
            else
              let val sets = SmtPointerTable.new
                {hint = SmtReplayImport.pointer_code 4, initial = 31,
                 plateau = Array.maxLen}
              in List.foldl (fn (set, facts) => set_facts sets set facts)
                (List.map subset_fact (!subsets)) (!applications) end
          (* an occurrence under a binder has no instance *)
          val variables = Term.FVL terms Term.empty_tmset
          fun usable fact =
            List.all (fn v => HOLset.member (variables, v))
              (Term.free_vars (Thm.concl fact))
        in
          Tactical.MAP_EVERY Tactic.ASSUME_TAC (List.filter usable facts) goal
        end
    end

    (* The number of arguments of each constant that the equations above
       define. *)
    fun definition_arities theorems =
      let
        fun arity (theorem, arities) =
          List.foldl (fn (clause, arities) =>
            let
              val body = Lib.snd (boolSyntax.strip_forall
                (Lib.snd (boolSyntax.strip_imp_only
                  (Lib.snd (boolSyntax.strip_forall clause)))))
              val (head, arguments) =
                boolSyntax.strip_comb (boolSyntax.lhs body)
            in
              if Term.is_const head andalso not (List.null arguments) andalso
                 not (Lib.mem (#Thy (Term.dest_thy_const head))
                   ["bool", "min"])
              then
                (head, List.length arguments) :: arities
              else arities
            end
            handle Feedback.HOL_ERR _ => arities)
            arities (boolSyntax.strip_conj
              (Lib.snd (boolSyntax.strip_forall (Thm.concl theorem))))
      in
        List.foldl arity [] theorems
      end

    val defined_arities = definition_arities (definition_rewrites @ definitions)
    (* The word registrations are expanded at instantiated numeral widths. *)
    fun missing_arguments head arguments =
      let
        fun find arities = List.find (same_const head o Lib.fst) arities
        fun remaining (_, arity) = Int.max (0, arity - List.length arguments)
      in
        case find defined_arities of
          SOME arity => remaining arity
        | NONE =>
            case find Library.word_definition_arities of
              SOME arity =>
                if Library.fixed_word_widths head then remaining arity else 0
            | NONE => 0
      end

    (* No transfer reaches a num that a lambda binds, so an equation with a
       lambda of that domain is stated pointwise. *)
    fun is_num_lambda_equation tm =
      boolSyntax.is_eq tm andalso
      let val (left, right) = boolSyntax.dest_eq tm in
        (Term.is_abs left orelse Term.is_abs right) andalso
        Type.compare
          (Lib.fst (Type.dom_rng (Term.type_of left)), numSyntax.num) = EQUAL
      end

    fun pointwise_conv tm =
      if is_num_lambda_equation tm then
        Conv.THENC (Conv.FUN_EQ_CONV,
          Conv.STRIP_QUANT_CONV
            (Conv.BINOP_CONV (Conv.TRY_CONV Thm.BETA_CONV))) tm
      else raise Feedback.mk_HOL_ERR "SmtLib" "pointwise_conv" ""

    (* Translate conversions before num transfer, and again afterwards since
       that transfer can introduce &w2n. *)
    val INTERPRET_INT_BV_TAC =
      let
        val (minimum_left, minimum_right) =
          Drule.CONJ_PAIR arithmeticTheory.MIN_EQ_LE
        val addition_zero = Conv.QCONV (Conv.TRY_CONV (Conv.FIRST_CONV
          (List.map Conv.REWR_CONV [arithmeticTheory.ADD_0,
            Thm.CONJUNCT1 arithmeticTheory.ADD_CLAUSES])))
        val bound_conv = simpLib.SIMP_CONV
          (simpLib.++ (simpLib.++ (pureSimps.pure_ss, wordsLib.SIZES_ss),
            numSimps.REDUCE_ss)) []

        (* Shift lowering clamps its natural amount to the word width.
           A subtraction already bounded by that width needs no second cap. *)
        fun remove_bounded_min term =
          let
            val (left, right) = numSyntax.dest_min term
            fun remove amount cap operand minimum =
              let
                val without_zero = addition_zero amount
                val (k, m) = numSyntax.dest_minus
                  (boolSyntax.rhs (Thm.concl without_zero))
                val cap_bound = Drule.EQT_ELIM
                  (bound_conv (numSyntax.mk_leq (k, cap)))
                val subtraction_bound = Drule.SPECL [k, m]
                  arithmeticTheory.SUB_LESS_EQ
                val bounded = Drule.MATCH_MP arithmeticTheory.LESS_EQ_TRANS
                  (Thm.CONJ subtraction_bound cap_bound)
              in
                Thm.TRANS (operand (Lib.K without_zero) term)
                  (Drule.MATCH_MP minimum bounded)
              end
          in
            SmtResource.or_else
              (fn () => remove left right Conv.LAND_CONV minimum_left)
              (fn () => remove right left Conv.RAND_CONV minimum_right)
          end handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED

        (* [n2w] of a term that is not a numeral, at a numeric width *)
        fun n2w_conv tm =
          let val (n, width) = wordsSyntax.dest_n2w tm
          in
            if numSyntax.is_numeral n orelse
               not (fcpSyntax.is_numeric_type width)
            then raise Conv.UNCHANGED
            else Conv.THENC
              (Conv.RAND_CONV (Conv.QCONV remove_bounded_min),
               Conv.REWR_CONV HolSmtTheory.n2w_smt_int2bv) tm
          end
          handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED
        val conv =
          Conv.THENC
            (Conv.DEPTH_CONV n2w_conv,
             simpLib.SIMP_CONV pureSimps.pure_ss
               [HolSmtTheory.w2i_smt_bv2nat,
                Conv.GSYM HolSmtTheory.smt_bv2nat_def,
                Conv.GSYM HolSmtTheory.smt_int2bv_def])
      in
        Tactical.THEN
          (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv)
      end

    (* A native int_to_bv equality can be stated using the unsigned value
       of the word operand and the residue of the integer operand. *)
    val INTERPRET_INT_BV_EQUALITY_TAC =
      let
        fun is_cast tm =
          Term.is_comb tm andalso
          let val head = Term.rator tm in
            same_const head smt_int2bv_tm andalso Library.fixed_word_widths head
          end
        val modulus = Conv.RAND_CONV (Conv.RAND_CONV wordsLib.SIZES_CONV)
        fun normalize tm =
          if boolSyntax.is_eq tm then
            let val (left, right) = boolSyntax.dest_eq tm in
              if is_cast left then Conv.THENC
                (Conv.REWR_CONV HolSmtTheory.smt_int2bv_equality,
                 Conv.LAND_CONV modulus) tm
              else if is_cast right then Conv.THENC
                (Conv.REWR_CONV HolSmtTheory.smt_int2bv_equality_right,
                 Conv.RAND_CONV modulus) tm
              else raise Conv.UNCHANGED
            end
          else raise Conv.UNCHANGED
        val conv = Conv.DEPTH_CONV normalize
      in
        Tactical.THEN
          (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv)
      end

    fun INTERPRET_SIMP_TAC set_algebra simp_tac =
      let
        val rewrites = definition_rewrites @ definitions @ membership
        val definitions_tac =
          case set_algebra of
            NativeSetAlgebra => unfold native_algebra_ss rewrites
          | UninterpretedSetAlgebra =>
              unfold uninterpreted_algebra_ss rewrites
          | PredicateSets =>
              let val conv = Conv.TOP_DEPTH_CONV
                    (Conv.ORELSEC (set_function_conv, Thm.BETA_CONV))
              in
                Tactical.THEN
                  (unfold predicate_sets_ss rewrites,
                   Tactical.THEN
                     (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv),
                      Tactic.CONV_TAC conv))
              end
        (* The equations come first, so that those that are about a partial
           application, as for a predicate on the characters of a string,
           still find it. *)
        fun contains property (assumptions, conclusion) =
          List.exists (Library.exists_shared_subterm property)
            (conclusion :: assumptions)
        fun convert conv =
          Tactical.THEN
            (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv)
        fun partial_applications_tac goal =
          let
            val expand = expand_partial_conv missing_arguments
            val changed = ref false
            fun conv tm =
              let val theorem = expand tm
              in changed := true; theorem end
          in
            Tactical.THEN (convert conv, fn next =>
              if !changed then definitions_tac next else Tactical.ALL_TAC next)
              goal
          end
        fun pointwise_tac goal =
          if contains is_num_lambda_equation goal then
            convert (Conv.TRY_CONV (Conv.TOP_DEPTH_CONV pointwise_conv)) goal
          else Tactical.ALL_TAC goal
      in
        Tactical.THEN
          (Tactical.THEN
             (Tactical.THEN
                (literal_divides_tac,
                 Tactical.THEN
                   (finite_facts_tac,
                    Tactical.THEN
                      (definitions_tac,
                       Tactical.THEN
                         (partial_applications_tac, pointwise_tac)))),
              Tactical.THEN
                (Tactical.THEN (INTERPRET_INT_BV_TAC, simp_tac),
                 Tactical.THEN
                   (INTERPRET_INT_BV_TAC, INTERPRET_INT_BV_EQUALITY_TAC))),
           unfold membership_ss membership)
      end
  end

  local
    fun same_goal ((assumptions, conclusion), (assumptions', conclusion')) =
      Term.aconv conclusion conclusion' andalso
      ListPair.allEq (fn (a, b) => Term.aconv a b) (assumptions, assumptions')
  in
    (* The query of the interpreted question, if it differs from the first
       one's. *)
    fun interpreted_query interpreted_tac first_tac goal =
      let
        val (query, validation) = SolverSpec.simplify interpreted_tac goal
        val (first_query, _) = SolverSpec.simplify first_tac goal
      in
        if same_goal (query, first_query) then NONE
        else SOME (query, validation)
      end
  end

  fun checked_interpreted_retry prepare prover =
    let
      fun ask (query, validation) goal =
        prover (fn _ => fn _ => ([query], validation)) goal
        handle Feedback.HOL_ERR holerr =>
          raise Feedback.mk_HOL_ERR (Feedback.top_structure_of holerr)
            (Feedback.top_function_of holerr)
            ("in the interpreted question (definitions unfolded): " ^
             Feedback.message_of holerr)
    in
      SolverSpec.prepared_retry
        {after = [SolverSpec.Unknown, SolverSpec.Sat], prepare = prepare,
         ask = ask}
    end

  fun interpreted_retry set_algebra prover simp_tac =
    checked_interpreted_retry
      (interpreted_query (INTERPRET_SIMP_TAC set_algebra simp_tac) simp_tac)
      prover

  (* Allocate one group for each invocation. Its retries share the prepared
     query, and each prover reconstructs its own proof of that question. *)
  fun interpreted_retry_group set_algebra simp_tac =
    let
      val saved = ref NONE
      fun prepare goal =
        case !saved of
          SOME result => result
        | NONE =>
            let val result = interpreted_query
              (INTERPRET_SIMP_TAC set_algebra simp_tac) simp_tac goal
            in saved := SOME result; result end
      fun accepted accepts goal =
        case prepare goal of
          SOME (result as (query, _)) =>
            if accepts query then SOME result else NONE
        | NONE => NONE
    in
      fn accepts => checked_interpreted_retry (accepted accepts)
    end

  fun has_native_int_bv (assumptions, conclusion) =
    let
      fun native tm =
        if Term.is_comb tm then
          let val rator = Term.rator tm in
            (same_const rator smt_bv2nat_tm orelse
             same_const rator smt_int2bv_tm) andalso
            Library.fixed_word_widths rator
          end
        else false
    in List.exists (Library.exists_shared_subterm native)
         (conclusion :: assumptions) end

  fun has_theory_constant theory (assumptions, conclusion) =
    List.exists
      (Library.exists_shared_subterm (fn tm =>
         Term.is_const tm andalso #Thy (Term.dest_thy_const tm) = theory))
      (conclusion :: assumptions)

  val has_set_constant = has_theory_constant "pred_set"

  (* The retry of a checked prover that failed on a goal with sets, in
     particular because the goal has no translation with a set sort. *)
  fun predicate_sets_retry prover simp_tac =
    let
      val {prover = ask, applies, ...} =
        interpreted_retry PredicateSets prover simp_tac
    in
      {after = [SolverSpec.Failed],
       applies = fn goal => has_set_constant goal andalso applies goal,
       prover = ask} : SolverSpec.retry
    end

  (* Preserve equality on native collections.  FUN_EQ_THM would turn it into
     a predicate equality before collection discovery can select Set or Bag. *)
  fun fun_eq_preprocess_conv preserve_native_collections tm =
    let
      val (left, right) = boolSyntax.dest_eq tm
      val collection_equality =
        (is_set_type left andalso is_set_type right) orelse
        (is_bag_type left andalso is_bag_type right)
    in
      if preserve_native_collections andalso collection_equality then
        raise Conv.UNCHANGED
      else
        Conv.REWR_CONV boolTheory.FUN_EQ_THM tm
    end
    handle Feedback.HOL_ERR _ => raise Conv.UNCHANGED

  fun cvc_native_bag_goal input =
  let
    val (goal as (assumptions, conclusion), scoped) =
      scope_bag_variables Standard27 input
    val roots = conclusion :: assumptions
    val inventory = Susp.delay (fn () => query_subterms roots)
    val {cvc5_native_bags,...} = new_term_backend_selection ()
    val operations = bag_marker_operations Standard27
      (bag_literal_results false scoped inventory)
    val bag_terms = List.foldl
      (fn (term, terms) => collect_bag_markers operations term terms) [] roots
  in
    cvc5_native_bags goal bag_terms
  end

  fun scoped_bag_terms dialect input =
    let
      val (goal, scoped) = scope_bag_variables dialect input
    in (goal, Susp.delay (fn () => query_bag_terms dialect scoped goal)) end

  local
    val indexed_or_coercion_heads =
      [Term.prim_mk_const {Thy="realax", Name="real_of_num"},
       numSyntax.numeral_tm, numSyntax.bit1_tm, numSyntax.bit2_tm,
       listSyntax.take_tm, listSyntax.drop_tm, listSyntax.el_tm,
       pred_setSyntax.in_tm, stringSyntax.chr_tm]

    fun opaque_application (head, args) =
      Term.is_const head andalso
      length args = declared_const_arity head andalso
      not (is_num_transfer_const head orelse
           TypeBase.is_constructor head orelse
           List.exists (same_const head) indexed_or_coercion_heads) andalso
      collection_symbol head
  in
    fun residual_num_thms preserve_bound_arith dialect g =
      if goal_entangles_num_and_word g then []
      else
        let
          val (scoped_goal, bags) = scoped_bag_terms dialect g
          fun bag_count tm =
            if Term.is_comb tm then
              let
                val (head, args) = boolSyntax.strip_comb tm
                val function = Term.rator tm
              in
                Option.isSome
                  (native_bag_count_application head args) orelse
                (is_bag_type function andalso
                 (HOLset.member (Susp.force bags, function) orelse
                  (dialect = Standard27 andalso
                   is_parsed_bag_literal function)))
              end
            else false
        in
          List.map (Conv.CONV_RULE HOL_STRING_TO_SMT_CONV)
            (SmtLib_ResidualNum.for_goal
               {preserve_bound_arith = preserve_bound_arith,
                opaque = opaque_application, bag_count = bag_count,
                string_to_smt = HOL_STRING_TO_SMT_CONV} scoped_goal)
        end
      handle failure as Feedback.HOL_ERR error =>
        if SmtResource.is_limit error andalso
           Feedback.top_function_of error = "term_children" then []
        else raise failure
  end

  (* Only add range facts in the ordinary natural-number encoding.
     Collection and image translation can use a different representation. *)
  fun residual_num_range_plan arithmetic (asl, concl) =
    let
      val range = integerTheory.INT_POS
      val universal = Thm.concl range
      val prior = List.revAppend (List.map Thm.concl arithmetic, asl)
      val roots = concl :: prior
      fun special_type ty =
        listSyntax.is_list_type ty orelse ty = smtstr_ty orelse
        ty = reglan_ty orelse type_is_smtfp ty orelse
        type_is_binary_ieee_float ty orelse
        Option.isSome (seq_reglan_element ty)
      val seen_types = ref (HOLset.empty Type.compare)
      fun special_type_reachable ty =
        if special_type ty then true
        else if HOLset.member (!seen_types, ty) then false
        else
          (seen_types := HOLset.add (!seen_types, ty);
           List.exists special_type_reachable
             (#2 (Type.dest_type ty) handle Feedback.HOL_ERR _ => []) orelse
           case datatype_family ty of
             SOME family => List.exists
               (List.exists special_type_reachable o constructor_field_types)
               family
           | NONE => false)
      fun special_atom tm =
        same_const pred_setSyntax.in_tm tm orelse
        (case Lib.total Term.dest_thy_const tm of
           SOME {Thy,...} => List.exists (fn name => Thy = name)
             ["pred_set", "bag", "list", "string",
              "smtstring", "smtstringz3",
              "smtfloat", "binary_ieee"]
         | NONE => false) orelse
        special_type_reachable (Term.type_of tm)
      fun special_term tm =
        if Term.is_comb tm then
          boolSyntax.is_eq tm andalso is_set_type (boolSyntax.lhs tm)
        else if Term.is_abs tm then
          is_parsed_bag_literal tm orelse special_atom (Term.bvar tm)
        else special_atom tm
      fun has_cast tm =
        Library.exists_shared_atom intSyntax.is_int_literal
          (same_const int_of_num_tm) tm
      (* A cast in a binder body needs the universal fact only when its
         operand depends on that binder. Visit shared terms once per scope. *)
      fun free_operands () =
        let
          exception Universal
          val operands = ref Term.empty_tmset
          fun collect bound =
            let
              val seen = SmtPointerTable.new
                {hint = SmtReplayImport.pointer_code 4,
                 initial = 31, plateau = Array.maxLen}
              fun visit tm =
                if not (SmtPointerTable.mark seen tm) then ()
                else if Term.is_comb tm then
                  let val (operator, operand) = Term.dest_comb tm in
                    if same_const operator int_of_num_tm then
                      if numSyntax.is_numeral operand then ()
                      else
                        let
                          val captured = not (null bound) andalso
                            let val free = SmtReplayImport.free_variables_dag operand
                            in List.exists (fn v => HOLset.member (free, v)) bound
                            end
                        in
                          if captured then raise Universal
                          else (operands := HOLset.add (!operands, operand);
                                visit operand)
                        end
                    else (visit operator; visit operand)
                  end
                else if Term.is_abs tm then
                  let val (v, body) = Term.dest_abs tm
                  in collect (v :: bound) body end
                else if same_const tm int_of_num_tm then raise Universal
                else ()
            in visit end
        in
          (List.app (collect []) roots;
           SOME (HOLset.listItems (!operands))) handle Universal => NONE
        end
    in
      if !include_theorems andalso
         not (List.exists (Term.aconv universal) prior) andalso
         List.exists has_cast roots andalso
         not (goal_entangles_num_and_word (prior, concl)) andalso
         not (List.exists (Library.exists_shared_subterm special_term) roots)
      then
        case free_operands () of
          SOME operands =>
            let
              val present = HOLset.addList (Term.empty_tmset, prior)
              val facts = List.map (fn tm => Thm.SPEC tm range) operands
            in
              (arithmetic, List.filter
                (fn th => not (HOLset.member (present, Thm.concl th))) facts)
            end
        | NONE =>
            let
              val body = #2 (boolSyntax.strip_forall universal)
              fun covered th = Lib.can (Term.match_term body)
                (#2 (boolSyntax.strip_forall (Thm.concl th)))
            in (List.filter (not o covered) arithmetic, [range]) end
      else (arithmetic, [])
    end

  (* Contract explicit singleton equations before numeric transfer. The
     compact form shares preprocessing with the original SING predicate. *)
  val singleton_equation = Thm.SYM (Drule.SPEC_ALL HolSmtTheory.sing_choice)
  val symmetric_singleton_equation = Conv.CONV_RULE
    (Conv.LAND_CONV (Conv.REWR_CONV boolTheory.EQ_SYM_EQ)) singleton_equation

  local
    datatype set_application = Singleton | Choice | Empty | Insert

    fun is_singleton tm =
      pred_setSyntax.is_insert tm andalso
      pred_setSyntax.is_empty (Term.rand tm)

    fun application tm =
      if Term.is_comb tm then
        let val head = Term.rator tm in
          if Term.same_const head pred_setSyntax.sing_tm then SOME Singleton
          else if Term.same_const head pred_setSyntax.choice_tm andalso
                  is_singleton (Term.rand tm) then SOME Choice
          else if Term.same_const head pred_setSyntax.empty_tm then SOME Empty
          else if pred_setSyntax.is_insert head then SOME Insert
          else NONE
        end
      else NONE

    val sing = Conv.REWR_CONV HolSmtTheory.sing_choice
    val sing_pointwise = Conv.REWR_CONV HolSmtTheory.sing_choice_pointwise
    val sing_num = Conv.REWR_CONV HolSmtTheory.sing_choice_num_range
    val sing_literal = Conv.REWR_CONV
      (Drule.EQT_INTRO (Drule.SPEC_ALL pred_setTheory.SING))
    val choice = Conv.REWR_CONV pred_setTheory.CHOICE_SING
    val empty = Conv.REWR_CONV pred_setTheory.EMPTY_applied
    val insert = Conv.REWR_CONV (Rewrite.PURE_REWRITE_RULE
      [pred_setTheory.SPECIFICATION] pred_setTheory.INSERT_applied)

    fun rewrite_set_binder visit tm =
      if Thm.kernelid <> "stdknl" then rewrite_preprocessing_binder visit tm
      else
        let val (variable, body) = Term.dest_abs tm
        in
          Option.map (Thm.ABS variable)
            (reshare {share_abstractions = false} visit body)
        end

    fun has_shared_applications tm =
      let
        fun children t =
          if Term.is_comb t then [Term.rator t, Term.rand t] else []
      in SmtPointerTable.shared_enough 32 children
        {hint = SmtResource.pointer_code, same = Portable.pointer_eq} [tm] end

    fun rewrite_set_root rewrite tm =
      if has_shared_applications tm then rewrite tm
      else reshare {share_abstractions = false} rewrite tm

    fun set_rewriter pointwise =
      let
        fun applied_literal set =
          pred_setSyntax.is_empty set orelse pred_setSyntax.is_insert set

        (* Normalize the newly exposed reads using a schematic INSERT
           chain. The actual elements and tail enter after the local
           conversion, so its binder never opens a shared set operand. *)
        fun normalize_singleton visit unfold tm set =
          let
            fun abstract term =
              let val variable = Term.genvar (Term.type_of term)
              in (variable, [{redex = variable, residue = term}]) end
            fun literal term =
              if pred_setSyntax.is_insert term then
                let
                  val (element, tail) = pred_setSyntax.dest_insert term
                  val (element, element_inst) = abstract element
                  val (tail, tail_inst) = literal tail
                in (pred_setSyntax.mk_insert (element, tail),
                    element_inst @ tail_inst) end
              else if pred_setSyntax.is_empty term then (term, [])
              else abstract term
            val (template, inst) = literal set
            val theorem = unfold (Term.mk_comb (Term.rator tm, template))
          in Thm.INST inst (continue_normalization visit theorem) end

        fun singleton visit tm =
          let
            val set = Term.rand tm
            fun pointwise_proof unfold =
              if applied_literal set
              then normalize_singleton visit unfold tm set else unfold tm
          in
            if is_singleton set then sing_literal tm
            else if set_element_type set = numSyntax.num then
              pointwise_proof sing_num
            else if pointwise then pointwise_proof sing_pointwise
            else sing tm
          end
        fun node visit tm =
          case application tm of
            SOME Singleton => SOME (singleton visit tm)
          | SOME Choice => SOME (choice tm)
          | SOME Empty => SOME (empty tm)
          | SOME Insert => SOME (continue_normalization visit (insert tm))
          | NONE => NONE
      in
        SmtReplayCanon.new_shared_rewriter_with_binders
          rewrite_set_binder anchor_preprocessing
          {whole = fn _ => fn _ => NONE, node = node}
      end
  in
    fun CONTRACT_SINGLETON_ASSUMPTIONS_TAC (goal as (asms, _)) =
      let
        val nat_set = pred_setSyntax.mk_set_type numSyntax.num
        val contract = Conv.ORELSEC (Conv.REWR_CONV singleton_equation,
          Conv.REWR_CONV symmetric_singleton_equation)
        fun literal tm =
          is_singleton tm andalso
          pred_setSyntax.is_choice (Term.rand (Term.rator tm))
        fun candidate tm =
          case binary_application tm of
            SOME (head, left, right) =>
              same_const head boolSyntax.equality andalso
              same_type (Term.type_of left, nat_set) andalso
              (literal left orelse literal right)
          | _ => false
        fun choice_set single = Term.rand (Term.rand (Term.rator single))
        fun matched set single = literal single andalso
          Portable.pointer_eq (set, choice_set single)
        fun node _ tm =
          if candidate tm then
            let val (left, right) = boolSyntax.dest_eq tm in
              if matched left right orelse matched right left then
                Lib.total contract tm
              else reshare {share_abstractions = true} (Lib.total contract) tm
            end
          else NONE
        val rewrite = new_shared_preprocessor node
        fun conv tm =
          if Library.exists_shared_subterm candidate tm then
            Option.getOpt (rewrite tm, Thm.REFL tm)
          else Thm.REFL tm
      in
        if null asms then Tactical.ALL_TAC goal
        else Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv) goal
      end

    (* Delay set expansion until the other preprocessing has run. The
       conclusion follows the same functional equality convention as
       explicit singleton equations. Assumptions keep native set equality. *)
    fun SET_LITERAL_TAC pointwise goal =
      let
        fun conv rewrite tm =
          if Library.exists_shared_subterm (Option.isSome o application) tm
          then Option.getOpt (rewrite_set_root rewrite tm, Thm.REFL tm)
          else Thm.REFL tm
        val assumptions = conv (set_rewriter false)
        val conclusion = if pointwise then conv (set_rewriter true)
                         else assumptions
      in
        Tactical.THEN
          (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE assumptions),
           Tactic.CONV_TAC conclusion) goal
      end
  end

  (* Eliminates some HOL terms that are not supported by the SMT-LIB
     translation. It also adds some useful theorems to the list of assumptions
     so that SMT solvers can reason about some symbols defined in HOL4 theories. *)
  fun SIMP_TAC_WITH {preserve_native_bags, preserve_bound_arith} simp_let g =
  let
    open Tactical simpLib
    fun num_to_int query =
      if preserve_native_bags andalso cvc_native_bag_goal query
      then NUM_TO_INT_TAC_EXCEPT is_bag_type query
      else NUM_TO_INT_TAC query
    fun record_selector tm =
      case parser_datatype_case tm of
        SOME (ParserSelector (selector as {scrutinee, ...})) =>
          if TypeBase.is_record_type (Term.type_of scrutinee)
          then SOME selector else NONE
      | _ => NONE
    fun residual_ranges (g as (asms, _)) =
      let
        val arithmetic = residual_num_thms preserve_bound_arith
          (if preserve_native_bags then Standard27 else Z3LambdaArray) g
        val (kept, ranges) = residual_num_range_plan arithmetic g
        val prior = kept @ ranges
        val images =
          if simp_let then SmtLib_ResidualNum.cast_value_facts record_selector g
          else []
        val fresh =
          if null images orelse goal_entangles_num_and_word g then []
          else
            let val present = HOLset.addList
                  (Term.empty_tmset, asms @ List.map Thm.concl prior)
            in List.filter
                 (fn th => not (HOLset.member (present, Thm.concl th))) images
            end
      in
        MAP_EVERY Tactic.ASSUME_TAC (prior @ fresh) g
      end
    val simplify_before_fun_eq =
      Tactic.CONV_TAC (Conv.DEPTH_CONV REAL_POW_NUMERAL_CONV) THEN
      (SIMP_TAC pureSimps.pure_ss [
        (* FIXME: Polymorphic functions in theory facts such as FST and SND
           can have a different type instantiation from the goal. Simplify
           the corresponding terms before translation. *)
        pairTheory.PAIR_EQ, pairTheory.FST, pairTheory.SND,
        combinTheory.UPDATE_APPLY1, combinTheory.APPLY_UPDATE_THM,
        combinTheory.UPDATE_EQ, boolTheory.REFL_CLAUSE,
        HolSmtTheory.ALL_DISTINCT_NIL, HolSmtTheory.ALL_DISTINCT_CONS,
        listTheory.MEM, realTheory.POW_1, realTheory.POW_2, REAL_POW_3,
        Thm.CONJUNCT1 realTheory.pow, Thm.CONJUNCT2 realTheory.pow,
        integerTheory.INT_MAX, integerTheory.INT_MIN,
        HolSmtTheory.real_div_smt_rdiv, HolSmtTheory.smt_rdiv_zero
      ]) THEN
      (SIMP_TAC realSimps.real_ss
        [HolSmtTheory.smt_rdiv_zero, HolSmtTheory.smt_rdiv_refl,
         HolSmtTheory.smt_rdiv_one, HolSmtTheory.smt_rdiv_neg_refl,
         HolSmtTheory.smt_rdiv_neg_one]) THEN
      SIMP_TAC pureSimps.pure_ss [boolTheory.REFL_CLAUSE]
  in
    (HOL_STRING_TO_SMT_TAC THEN
    NATIVE_FLOAT_TO_SMT_TAC THEN
    (* Proved special divisors keep wide remainder circuits out of the
       solver query, for both checked solver paths. *)
    SIMP_TAC pureSimps.pure_ss
      [smtfloatWordRemTheory.smtfp_rem_pzero,
       smtfloatWordRemTheory.smtfp_rem_pinf] THEN
    (* This must precede num transfer: the native real numeral form lets the
       closed positivity proof erase the whole pow term, including its nat
       exponent. *)
    Tactic.CONV_TAC (Conv.DEPTH_CONV REAL_POW_POS_LITERAL_CONV) THEN
    (* Close algebraic natural identities while their saturated subtraction
       is still in its native form, before lowering introduces nested ites. *)
    (SIMP_TAC pureSimps.pure_ss
      [singleton_equation, symmetric_singleton_equation,
       HolSmtTheory.num_sub_assoc, HolSmtTheory.num_floor_zero,
       HolSmtTheory.num_ceiling_zero, arithmeticTheory.MAX_0,
       arithmeticTheory.MIN_0, boolTheory.REFL_CLAUSE]) THEN
    CONTRACT_SINGLETON_ASSUMPTIONS_TAC THEN
    num_to_int THEN
    HOL_STRING_TO_SMT_TAC THEN
    (if simp_let then Library.LET_SIMP_TAC else ALL_TAC) THEN
    (if preserve_native_bags then simplify_before_fun_eq
     else curried_bag_results (SOME simplify_before_fun_eq)) THEN
    Tactic.CONV_TAC
      (Conv.DEPTH_CONV (fun_eq_preprocess_conv preserve_native_bags)) THEN
    Library.WORD_SIMP_TAC THEN
    (* Word simplification still needs literal shift amounts and bit indices.
       Normalize retained numerals only after it has lowered those forms. *)
    (fn g =>
      if goal_entangles_num_and_word g then
        (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE NUMERAL_TO_INT_CONV) THEN
         Tactic.CONV_TAC NUMERAL_TO_INT_CONV) g
      else ALL_TAC g) THEN
    (* Checked set simplification normally uses the predicate encoding, but
       must retain complements: SET_SIMP_TAC lowers their membership to NOTIN,
       which does not have a native SMT Set translation. *)
    (if simp_let then CHECKED_SET_SIMP_TAC preserve_native_bags
       else NATIVE_SET_SIMP_TAC) THEN
    (* cvc5 never represents a complement natively, and its array encoding
       defines one by a quantified formula.  Membership needs neither. *)
    (if preserve_native_bags then
       Tactic.RULE_ASSUM_TAC (Rewrite.PURE_REWRITE_RULE
         [pred_setTheory.IN_COMPL]) THEN
       Rewrite.PURE_REWRITE_TAC [pred_setTheory.IN_COMPL]
     else ALL_TAC) THEN
    Tactic.RULE_ASSUM_TAC
      (Conv.CONV_RULE (Conv.DEPTH_CONV INT_DIVIDES_LITERAL_MOD_CONV)) THEN
    Tactic.CONV_TAC (Conv.DEPTH_CONV INT_DIVIDES_LITERAL_MOD_CONV) THEN
    Tactic.BETA_TAC THEN
    num_to_int THEN
    HOL_STRING_TO_SMT_TAC THEN
    (if preserve_native_bags then ALL_TAC else Z3_WORD_BAG_COMPARE_TAC) THEN
    ADD_THEOREMS_TAC THEN
    CLEANUP_ASSUMPTIONS_TAC THEN
    (* The theorem-discovery pass may expose a fresh num-valued occurrence.
       Run the semantic transfer last, then simplify its newly-added
       assumptions even when they no longer mention num themselves. *)
    num_to_int THEN
    CLEANUP_ASSUMPTIONS_TAC THEN
    HOL_STRING_TO_SMT_TAC THEN
    DATATYPE_TO_SMT_TAC THEN
    DATA_NUM_TAC (if preserve_native_bags then Standard27
                  else Z3LambdaArray) THEN
    DISTINCT_STRINGS_TAC THEN
    residual_ranges THEN
    STRING_DATA_BRIDGE_TAC) g
  end

  val z3_base_simp_tac =
    SIMP_TAC_WITH {preserve_native_bags = false, preserve_bound_arith = false}

  fun SIMP_TAC simp_let = Tactical.THEN
    (z3_base_simp_tac simp_let, SET_LITERAL_TAC true)

  fun CVC_SIMP_TAC simp_let = Tactical.THEN
    (SIMP_TAC_WITH {preserve_native_bags = true, preserve_bound_arith = true}
       simp_let, SET_LITERAL_TAC false)

  (* An oracle first asks about the goal with these conversions and the
     constants of the interpreted question uninterpreted.  That abstraction
     is often much easier to solve (wide native conversions are not), and its
     unsat answer holds for the goal.  Otherwise it asks the interpreted
     question, with the conversions translated natively.  A solver with
     native sets can also be asked with every set as a function.  This
     reaches set values and predicates outside its native encoding.
     A SAT answer from a translation that covers all sets natively does
     not need that encoding change.  The further questions share one
     further time limit, and one that fails leaves the first answer. *)
  fun with_interpreted_oracle_question native_sets set_algebra oracle
      simp_tac goal =
    let
      val first_answer = ref NONE
      fun first goal =
        let val result = oracle (simp_tac false) goal
        in first_answer := SOME result; result end
      fun question algebra =
        SolverSpec.prepared_retry
          {after = [SolverSpec.Sat, SolverSpec.Unknown, SolverSpec.Failed],
           prepare = fn goal =>
             if algebra = PredicateSets andalso
                (case !first_answer of
                   SOME (SolverSpec.SAT _) => native_sets ()
                 | _ => false)
             then NONE
             else interpreted_query
               (INTERPRET_SIMP_TAC algebra (simp_tac false))
               (simp_tac false) goal,
           ask = fn (query, validation) => fn goal =>
             oracle (fn _ => fn _ => ([query], validation)) goal
             handle e as Feedback.HOL_ERR _ =>
               case !first_answer of
                 SOME answer => answer
               | NONE => raise e}
      val algebras =
        if set_algebra = NativeSetAlgebra andalso has_set_constant goal then
          [set_algebra, PredicateSets]
        else [set_algebra]
    in
      SolverSpec.with_retries (List.map question algebras) first goal
    end

  (* A native sequence cons is emitted as a unit followed by its tail. *)
  val seq_cons_append_conv =
    let
      val element = Term.mk_var ("element", Type.alpha)
      val tail = Term.mk_var ("tail", listSyntax.mk_list_type Type.alpha)
      val singleton = listSyntax.mk_list ([element], Type.alpha)
      val append = listSyntax.mk_append (singleton, tail)
      val law = Conv.THENC
        (Conv.REWR_CONV (Thm.CONJUNCT2 listTheory.APPEND),
         Conv.RAND_CONV (Conv.REWR_CONV (Thm.CONJUNCT1 listTheory.APPEND)))
        append
    in Conv.REWR_CONV (Thm.SYM law) end

  datatype z3_roundtrip_expansion =
      Z3Inverse of Term.term
    | Z3Ceiling of Term.term
    | Z3SymbolicCons
    | Z3PartialRanked of Type.hol_type list

  fun paired_let_pattern pending tm =
    pending > 0 andalso pairSyntax.is_uncurry tm andalso pairSyntax.is_pabs tm

  (* Count patterns still bound by enclosing parallel LETs. An UNCURRY
     in that spine introduces two patterns in place of one. *)
  fun roundtrip_argument_patterns pending tm head arguments =
    case arguments of
      [] => []
    | first :: rest =>
        let val first_pending =
          if paired_let_pattern pending tm then pending + 1
          else if same_const head boolSyntax.let_tm andalso not (null rest)
          then (case rest of [_] => pending + 1 | _ => 1)
          else 0
        in (first_pending,first) :: List.map (fn arg => (0,arg)) rest end

  (* Recognition is proof-free.  In particular, a malformed proof below is
     never permitted to turn an admitted expansion back into UNCHANGED. *)
  fun recognize_z3_roundtrip_expansion sequences pending tm =
    if paired_let_pattern pending tm then NONE
    else if realSyntax.is_inv tm then
      SOME (Z3Inverse (realSyntax.dest_inv tm))
    else if intrealSyntax.is_INT_CEILING tm then
      SOME (Z3Ceiling (intrealSyntax.dest_INT_CEILING tm))
    else if sequences andalso listSyntax.is_cons tm andalso
            is_native_sequence_type (Term.type_of tm) then
      (* Z3 proofs write a sequence constructor spine as a concatenation.
         Datatype constructors need their original spine for selectors. *)
      let val (_, tail) = listSyntax.dest_cons tm in
        if listSyntax.is_nil tail then NONE else SOME Z3SymbolicCons
      end
    else
      let
        val (head, arguments) = boolSyntax.strip_comb tm
      in
        if not (Term.is_const head) then NONE
        else
          let
            (* Bare builtins may be operator arguments of an encoded
               combinator. A partial application of a ranked builtin needs
               a lambda at the remaining rank, not a select of a lambda. *)
            val has_direct_encoding =
              (List.null arguments andalso has_ranked_semantics head) orelse
              is_native_set_head head orelse is_native_bag_head head
            val rank = declared_const_arity head
            val missing = rank - List.length arguments
            val (domains, _) = boolSyntax.strip_fun (Term.type_of tm)
          in
            if has_direct_encoding orelse TypeBase.is_constructor head orelse
               missing <= 0 orelse List.length domains <> missing then NONE
            else SOME (Z3PartialRanked domains)
          end
      end

  (* The measure follows the emitter's maximal-application view.  Counting a
     rator prefix of a saturated application would incorrectly classify that
     prefix as an independently emitted partial symbol. *)
  fun z3_roundtrip_measure sequences pending tm =
    let
      val contribution =
        if Option.isSome
             (recognize_z3_roundtrip_expansion sequences pending tm)
        then 1 else 0
    in
      if Term.is_abs tm then
        let val (_, body) = Term.dest_abs tm
        in contribution +
           z3_roundtrip_measure sequences (Int.max (0,pending-1)) body end
      else
        let val (head, arguments) = boolSyntax.strip_comb tm
        in contribution + List.foldl
          (fn ((patterns,argument), total) =>
            z3_roundtrip_measure sequences patterns argument + total)
          0 (roundtrip_argument_patterns pending tm head arguments)
        end
    end

  fun eta_expansion_theorem function domains =
    Thm.SYM (eta_expansion_reduction
      "z3_assertion_roundtrip_conv" function domains)

  fun prove_z3_roundtrip_expansion (tm, expansion) =
    case expansion of
      Z3Inverse argument => let
        val variable = Term.genvar realSyntax.real_ty
        val totalized = boolSyntax.mk_cond
          (boolSyntax.mk_eq (variable, realSyntax.zero_tm),
           realSyntax.zero_tm,
           Term.list_mk_comb
             (smt_rdiv_tm, [realSyntax.one_tm, variable]))
        val generic = simpLib.SIMP_PROVE (bossLib.srw_ss ())
          [HolSmtTheory.smt_rinv_def, HolSmtTheory.smt_rdiv_eq_div]
          (boolSyntax.mk_forall (variable,
            boolSyntax.mk_eq (realSyntax.mk_inv variable, totalized)))
      in
        Thm.SPEC argument generic
      end
    | Z3Ceiling argument => let
        val variable = Term.genvar realSyntax.real_ty
        val lowered = intSyntax.mk_negated
          (intrealSyntax.mk_INT_FLOOR
            (realSyntax.mk_negated variable))
        val generic = simpLib.SIMP_PROVE (bossLib.srw_ss ())
          [intrealTheory.INT_FLOOR_NEG]
          (boolSyntax.mk_forall (variable,
            boolSyntax.mk_eq
              (intrealSyntax.mk_INT_CEILING variable, lowered)))
      in
        Thm.SPEC argument generic
      end
    | Z3SymbolicCons => seq_cons_append_conv tm
    | Z3PartialRanked domains =>
        eta_expansion_theorem tm domains

  (* Explicit terminating postorder/revisit traversal.  Every admitted
     expansion is checked at the same boundary, and its RHS is recursively
     normalized before the parent is retried. *)
  fun z3_assertion_conv sequences open_binder normalize_leaf prove tm =
  let
    (* Shared subterms can occur below different binders or LET patterns. *)
    fun new_memo () = SmtPointerTable.new
      {hint = fn (depth, pending, term) =>
         Word.xorb (Word.fromInt (depth + pending),
           SmtResource.pointer_code term),
       initial = 1, plateau = Array.maxLen}
    val memo = new_memo ()
    (* The list under ALL_DISTINCT denotes the arguments of [distinct].
       Its spine can also occur as an ordinary sequence elsewhere. *)
    val distinct_memo = Susp.delay new_memo
    fun same ((depth, pending, term), (other_depth, other, occurrence)) =
      depth = other_depth andalso pending = other andalso
      Portable.pointer_eq (term, occurrence)
    fun normalize depth pending input =
      SmtPointerTable.memo_with same memo (depth, pending, input)
        (fn () => visit depth pending input)
    and visit depth pending input =
      (* A string literal is translated as one constant. *)
      if Lib.can native_string_literal input then NONE
      else if listSyntax.is_all_distinct input andalso
              Lib.can listSyntax.dest_list
                (listSyntax.dest_all_distinct input) then
        Option.map (Thm.AP_TERM (Term.rator input))
          (normalize_elements depth (Term.rand input))
      else
        normalize_term depth pending input
    and normalize_elements depth list =
      SmtPointerTable.memo_with same (Susp.force distinct_memo) (depth, 0, list)
        (fn () =>
          if listSyntax.is_nil list then NONE
          else
            let
              val (element, tail) = listSyntax.dest_cons list
              val cons = Term.rator (Term.rator list)
            in
              case (normalize depth 0 element, normalize_elements depth tail) of
                (NONE, NONE) => NONE
              | (first, rest) =>
                  SOME (Thm.MK_COMB
                    (Thm.MK_COMB (Thm.REFL cons,
                       Option.getOpt (first, Thm.REFL element)),
                     Option.getOpt (rest, Thm.REFL tail)))
            end)
    and normalize_term depth pending input =
      let
        val children =
          if Term.is_abs input then
            let val (variable, body) = open_binder depth input
            in Option.map (Thm.ABS variable)
                 (normalize (depth+1) (Int.max (0,pending-1)) body) end
          else
            let
              val (head, arguments) = boolSyntax.strip_comb input
              val patterned =
                roundtrip_argument_patterns pending input head arguments
              fun combine ((patterns,argument), application) =
                Thm.MK_COMB (application,
                  case normalize depth patterns argument of
                    SOME theorem => theorem
                  | NONE => Thm.REFL argument)
              fun first_change _ [] = NONE
                | first_change prefix ((patterns,argument) :: rest) =
                    case normalize depth patterns argument of
                      NONE => first_change (argument :: prefix) rest
                    | SOME theorem =>
                        let val function =
                          Term.list_mk_comb (head, List.rev prefix)
                        in SOME (List.foldl combine
                          (Thm.MK_COMB (Thm.REFL function, theorem)) rest)
                        end
            in
              first_change [] patterned
            end
        val current = case children of
            NONE => input
          | SOME theorem => Lib.snd (boolSyntax.dest_eq (Thm.concl theorem))
        val root =
          case recognize_z3_roundtrip_expansion sequences pending current of
            NONE => normalize_leaf current
          | SOME admitted =>
              let
                val old_measure = z3_roundtrip_measure sequences pending current
                val step = prove (current, admitted)
                val (lhs, rhs) = boolSyntax.dest_eq (Thm.concl step)
                val _ = Term.aconv lhs current orelse
                  raise ERR "z3_assertion_roundtrip_conv"
                    "admitted expansion theorem has the wrong left-hand side"
                val new_measure = z3_roundtrip_measure sequences pending rhs
                val _ = not (Term.aconv lhs rhs) orelse
                  raise ERR "z3_assertion_roundtrip_conv"
                    "admitted expansion theorem is alpha-unchanged"
                val _ = new_measure < old_measure orelse
                  raise ERR "z3_assertion_roundtrip_conv"
                    ("admitted expansion did not decrease the measure: " ^
                     Int.toString old_measure ^ " -> " ^
                     Int.toString new_measure)
              in
                SOME (case normalize depth pending rhs of
                        NONE => step
                      | SOME theorem => Thm.TRANS step theorem)
              end
      in
        case children of
          NONE => root
        | SOME theorem =>
            SOME (case root of
              NONE => theorem
            | SOME expansion => Thm.TRANS theorem expansion)
      end
  in
    case normalize 0 0 tm of NONE => Thm.REFL tm | SOME theorem => theorem
  end

  local
    val last_indexof = holsmt_const "smt_seq_last_indexof"
    val fp_neg = smtfloat_const "smtfp_neg"
    val fp_neg_neg = Conv.REWR_CONV smtfloatTheory.smtfp_neg_neg

    fun fixed_fp_value tm =
      let val ty = Term.type_of tm in
        type_has_name "smtfloat" "smtfp" ty andalso Lib.can smtfp_format ty
      end

    fun fixed_fp_equation tm =
      boolSyntax.is_eq tm andalso fixed_fp_value (boolSyntax.lhs tm)

    (* Only follow the Boolean structure of a contextual conclusion. An
       admitted FP atom needs no search through its value arguments. *)
    fun contextual_fp_conclusion () =
      let
        val seen = Susp.delay SmtReplayCanon.new_pointer_table
        val connectives =
          [boolSyntax.negation, boolSyntax.conjunction, boolSyntax.disjunction,
           boolSyntax.implication, boolSyntax.conditional]
        fun visit tm =
          if not (Term.is_comb tm) then false
          else SmtPointerTable.memo (Susp.force seen) tm (fn () =>
            fixed_fp_equation tm orelse
            let val (head, arguments) = boolSyntax.strip_comb tm in
              if not (Term.is_const head) then false
              else if #Thy (Term.dest_thy_const head) = "smtfloat" then
                Term.type_of tm = Type.bool andalso
                List.exists fixed_fp_value arguments
              else List.exists (Term.same_const head) connectives andalso
                List.exists visit arguments
            end)
      in visit end

    fun invalid_fp_format term =
      let val ty = Term.type_of term in
        type_has_name "smtfloat" "smtfp" ty andalso
        not (Lib.can smtfp_format ty)
      end

    fun normalize_checked_leaf compute_selected order contextual_fp tm =
      case boolSyntax.strip_comb tm of
        (head, [operand]) =>
          (* Contract involutions before comparing their parent's operands. *)
          if Term.same_const head fp_neg andalso Term.is_comb operand andalso
             Term.same_const (Term.rator operand) fp_neg
          then SOME (fp_neg_neg tm)
          else NONE
      | (head, [_, right]) =>
          (* Evaluate last index at its admitted ground inputs, or close
             an FP value equation or predicate from its checked premise. *)
          if Term.same_const head last_indexof then
            (SOME (compute_selected tm) handle Conv.UNCHANGED => NONE)
          else if fixed_fp_equation tm orelse
                  Term.same_const head boolSyntax.implication andalso
                  contextual_fp right then
            (let val theorem = compute_selected tm in
              if SmtResource.exists_dag invalid_fp_format tm then NONE
              else SOME theorem
             end handle Conv.UNCHANGED => NONE)
          else NONE
      | application => Option.map (fn rewrite => rewrite tm)
          (order application)

    fun assertion_to_smt conversion (goal as (asms, concl)) =
      let
        val sequences =
          native_sequence_query (concl :: asms)
        val convert = conversion sequences
      in
        Tactical.THEN
          (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE convert),
           Tactic.CONV_TAC convert) goal
      end
  in
    val Z3_ASSERTION_TO_SMT_TAC = assertion_to_smt (fn sequences =>
      z3_assertion_conv sequences (Lib.K Term.dest_abs) (Lib.K NONE)
        prove_z3_roundtrip_expansion)

    fun Z3_SIMP_TAC simp_let =
      Tactical.THEN (z3_base_simp_tac simp_let,
        Tactical.THEN (Z3_ASSERTION_TO_SMT_TAC, SET_LITERAL_TAC true))

    fun Z3_CHECKED_SIMP_TAC compute_selected =
      Tactical.THEN (z3_base_simp_tac true, Tactical.THEN
        (assertion_to_smt (fn sequences => fn tm =>
           z3_assertion_conv sequences (SmtFpNormalize.binder_opener tm)
             (normalize_checked_leaf compute_selected
               (SmtFpNormalize.operand_order ()) (contextual_fp_conclusion ()))
             prove_z3_roundtrip_expansion tm),
         SET_LITERAL_TAC true))

  end

  (* Z3 replay's macro rules skip definitions of SMT builtins. *)
  val builtin_encoding = builtin_encoding

end  (* local *)

end
