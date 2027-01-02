structure SmtFpGraph :> SmtFpGraph =
struct
  open HolKernel
  structure G = SmtReplayGraph

  exception Declined of string

  type descriptor =
    {value : term, sign : term, exponent : term, fraction : term,
     representation : thm}

  (* The admission checks that each instance of a law passes. *)
  type type_checks =
    {intern : hol_type -> unit, admit_abstraction : string -> term -> unit}

  type schema_entry = {operation : term, theorem : thm}

  (* What a producer gets besides the term. *)
  type context =
    {recurse : term -> descriptor, admission : type_checks,
     word_admission : SmtWordGraph.type_admission,
     schema_cache : schema_entry list ref}

  fun new_type_checks () : type_checks =
    let
      val {intern, admit_abstraction, ...} =
        SmtSkeletonProve.new_type_admission_context ()
    in {intern = intern, admit_abstraction = admit_abstraction} end

  fun head_name term =
    let
      val (head, _) = boolSyntax.strip_comb term
    in
      if Term.is_const head then
        let val {Thy, Name, ...} = Term.dest_thy_const head
        in SOME (Thy, Name) end
      else NONE
    end

  val fp_type_id = #Tyop (Type.dest_thy_typeid ``:(1,2) smtfp``)

  fun is_fp_type ty =
    not (Type.is_vartype ty) andalso
    KernelSig.id_compare
      (#Tyop (Type.dest_thy_typeid ty), fp_type_id) = EQUAL

  fun registered_name names term =
    let
      val (head, _) = boolSyntax.strip_comb term
    in
      case Lib.total Term.dest_thy_constid head of
        NONE => NONE
      | SOME actual_id =>
          let
            val actual = #Name actual_id
            fun matches name = KernelSig.id_compare
              (actual, #Name (Term.dest_thy_constid
                (Term.prim_mk_const {Thy = "smtfloat", Name = name}))) =
              EQUAL
          in
            List.find matches names
          end
    end

  (* An injected native value is an opaque input, just like a variable
     or a Skolem term. Its fields come from the usual representation law. *)
  fun opaque_head term =
    case head_name term of
      SOME ("smtfloat", "smtfp_intro") => true
    | SOME ("smtfloat", _) => false
    | SOME ("bool", "COND") => false
    | _ => true

  fun open_real term = SmtReplayImport.has_free_variables_dag term

  fun is_fp_input term =
    is_fp_type (Term.type_of term) andalso
    (case head_name term of
       SOME ("smtfloat", "smtfp_from_real") => open_real term
     | _ => opaque_head term)

  fun bits_fields term =
    case boolSyntax.strip_comb term of
      (head, [sign, exponent, fraction]) =>
        (case head_name head of
           SOME ("smtfloat", "smtfp_bits") => (sign, exponent, fraction)
         | _ => raise Declined "representation is not smtfp_bits")
    | _ => raise Declined "representation is not ternary smtfp_bits"

  fun placeholder descriptor =
    let
      val represented = boolSyntax.rhs (Thm.concl (#representation descriptor))
      val (head, _) = boolSyntax.strip_comb represented
      val fields = [#sign descriptor, #exponent descriptor,
        #fraction descriptor]
      val variables = List.map (Term.genvar o Term.type_of) fields
      val bits = List.foldl
        (fn (field, function) => Term.mk_comb (function, field))
        head variables
    in
      (bits, ListPair.mapEq (fn (variable, field) => variable |-> field)
        (variables, fields))
    end

  fun admit_schema (admission : type_checks) theorem =
    let
      val conclusion = Thm.concl theorem
      fun inspect node = if Term.is_abs node then
          #admit_abstraction admission "fp-graph-stage1-schema" node
        else ignore (#intern admission (Term.type_of node))
      val _ = SmtResource.dag_nodes_up_to_with_inspector inspect
        SmtResource.max_bv_replay_term_nodes conclusion
    in
      SmtResource.check_nodes "fp-graph-stage1-schema"
        SmtResource.term_nodes_up_to SmtResource.max_bitblast_term_nodes
        conclusion
    end

  fun instantiate_law admission theorem placeholder_term actual_term
      substitution =
    let
      val pattern = boolSyntax.lhs (Thm.concl theorem)
      val instantiated = Drule.INST_TY_TERM
        (Term.match_term pattern placeholder_term) theorem
      val _ = admit_schema admission instantiated
      val inserted = Thm.INST substitution instantiated
    in Thm.TRANS (Thm.REFL actual_term) inserted end

  fun expose_leaf term =
    let
      val schema = smtfloatTheory.smtfp_bits_rep
      val pattern = boolSyntax.rhs (Thm.concl schema)
      val theorem = Thm.SYM
        (Drule.INST_TY_TERM (Term.match_term pattern term) schema)
    in Thm.TRANS (Thm.REFL term) theorem end

  fun prepare_constant_schema law nan =
    let
      val (premise, equation) = boolSyntax.dest_imp (Thm.concl law)
      val (_, bits) = boolSyntax.dest_eq equation
      val (sign, exponent, fraction) =
        case boolSyntax.strip_comb bits of
          (_, [sign, exponent, fraction]) => (sign, exponent, fraction)
        | _ => raise Declined "malformed smtfp_nan bits"
      fun conjuncts tm = if boolSyntax.is_conj tm then
          let val (left, right) = boolSyntax.dest_conj tm
          in conjuncts left @ conjuncts right end
        else [tm]
      fun equality_for variable =
        List.find
          (fn tm => boolSyntax.is_eq tm andalso
            Portable.pointer_eq (boolSyntax.lhs tm, variable))
          (conjuncts premise)
      fun word_number number target = wordsSyntax.mk_n2w
        (numSyntax.mk_numeral (Arbnum.fromInt number),
         wordsSyntax.dim_of target)
      fun instantiate_like source target = Term.inst
        (Type.match_type (Term.type_of source) (Term.type_of target)) source
      val maximum = case equality_for exponent of
          SOME equality => boolSyntax.rhs equality
        | NONE => word_number 0 exponent
      fun assigned variable =
        case equality_for variable of
          SOME equality => boolSyntax.rhs equality
        | NONE => if Portable.pointer_eq (variable, fraction) andalso nan then
            instantiate_like maximum fraction
          else word_number 0 variable
      val instantiated = Thm.INST
        [sign |-> assigned sign, exponent |-> assigned exponent,
         fraction |-> assigned fraction] law
      val (premise, _) = boolSyntax.dest_imp (Thm.concl instantiated)
      val premise_theorem = simpLib.SIMP_PROVE (bossLib.srw_ss ())
        [wordsTheory.word_T_not_zero] premise
    in Thm.MP instantiated premise_theorem end

  fun full_named thy name arity term =
    let val (head, arguments) = boolSyntax.strip_comb term
    in
      Term.is_const head andalso List.length arguments = arity andalso
      let val id = Term.dest_thy_const head
      in #Thy id = thy andalso #Name id = name end
    end

  fun rebuild head theorems = List.foldl
    (fn (argument, function) => Thm.MK_COMB (function, argument))
    (Thm.REFL head) theorems

  fun rounding_case term = Lib.can
    (Term.match_term (boolSyntax.lhs (Thm.concl
      smtfloatReplayRoundingTheory.smtfp_rounding_case_unpack))) term

  fun rounding_test term =
    if not (boolSyntax.is_eq term) then false
    else
      let val (left, right) = boolSyntax.dest_eq term
      in
        full_named "smtfloat" "smtfp_unpack_rounding" 1 left orelse
        full_named "smtfloat" "smtfp_unpack_rounding" 1 right
      end

  val rounding_test_laws = Drule.CONJUNCTS
    smtfloatReplayRoundingTheory.smtfp_unpack_rounding_tests

  val priority_laws = Drule.CONJUNCTS
    smtfloatReplayWordTheory.smtfp_word_priority_compute

  val shift_add_laws = Drule.CONJUNCTS
    smtfloatWordMulTheory.smtfp_word_shift_add_compute

  (* Arithmetic schemas expose fields lazily below. The former eager helper
     closure had no callers and duplicated these projection rules. *)

  fun priority_count_conversion count =
    if numSyntax.is_numeral count then Thm.REFL count
    else
      let
        val limit = SmtResource.scaled SmtResource.max_bv_replay_term_nodes
        val source_limit = case Int.maxInt of SOME n => n
          | NONE => SmtResource.max_metric
        val graph = G.new ()
        val scope = G.root_scope graph
        val source = G.import graph scope source_limit count
        val _ = not (SmtReplayImport.has_free_variables_dag count) orelse
          raise Declined "nonliteral priority count"
        val admission = SmtWordGraph.new_type_admission ()
        val evaluated = ref (Redblackmap.mkDict Int.compare)

        (* Reduce dependencies once, before exposing a primitive to EVAL.
           A depth-80 shared arithmetic count can therefore become a small
           numeral without evaluating its exponential unfolded source. The
           standing BV primitive bound limits evaluation islands, not source
           DAG admission. A large unreduced island stays retained here. *)
        fun evaluate node =
          case Redblackmap.peek (!evaluated, G.node_id node) of
            SOME theorem => theorem
          | NONE =>
              let
                val term = G.representative graph node
                val children = case G.view graph node of
                    G.Application (left, right) =>
                      Thm.MK_COMB (evaluate left, evaluate right)
                  | _ => Thm.REFL term
                val right = boolSyntax.rhs (Thm.concl children)
                val reduced =
                  case SmtReplayImport.bounded_raw_size limit right of
                    NONE => (SmtResource.step_breached (); Thm.REFL right)
                  | SOME _ =>
                      (SmtWordGraph.admit_primitive_type admission
                         (Term.type_of right);
                       Conv.QCONV bossLib.EVAL right)
                val theorem = Thm.TRANS children reduced
                val _ = evaluated := Redblackmap.insert
                  (!evaluated, G.node_id node, theorem)
              in theorem end
        val theorem = Thm.TRANS (#bridge source) (evaluate (#node source))
      in theorem end

  (* Close producer-local binders before a field is inserted.  In particular
     a LET in a definition must never beta-reduce a realized field graph. *)
  fun close_template theorem = Conv.CONV_RULE
    (Conv.RAND_CONV (simpLib.SIMP_CONV bossLib.pure_ss
      [boolTheory.LET_THM, pairTheory.pair_CASE_def, pairTheory.UNCURRY,
       pairTheory.FST, pairTheory.SND])) theorem
    handle Conv.UNCHANGED => theorem

  fun admitted_width admission ty =
    SmtWordGraph.word_width admission ty
    handle Conv.UNCHANGED => raise Declined "unknown floating-point dimension"

  fun word_type width =
    wordsSyntax.mk_word_type (fcpLib.index_type width)

  (* The format of an operand or of a result: a floating-point number by its
     widths of exponent and fraction, or a bit-vector by its width. *)
  datatype format =
      Float of Arbnum.num * Arbnum.num
    | Bits of Arbnum.num

  (* The formats of the operands of an operation, in their order and without
     its rounding mode, and that of its result. *)
  type formats = {operands : format list, result : format}

  fun float_format admission ty =
    let
      val (fraction, exponent) =
        case Type.dest_thy_type ty of
          {Args = [fraction, exponent], ...} => (fraction, exponent)
        | _ => raise Declined "malformed floating-point type"
      fun width dimension =
        admitted_width admission (wordsSyntax.mk_word_type dimension)
    in (width exponent, width fraction) end

  fun arithmetic_format_of admission ty =
    if is_fp_type ty then
      let
        val (e, f) = float_format admission ty
        val packed = Arbnum.+ (Arbnum.one, Arbnum.+ (e, f))
      in
        if Arbnum.< (e, Arbnum.fromInt 2) then
          raise Declined "floating-point exponent width is below two"
        else if Arbnum.>= (packed, Arbnum.fromInt 32) then
          raise Declined "floating-point arithmetic width is at least 32"
        else Float (e, f)
      end
    else Bits (admitted_width admission ty)

  (* The widths of exponent and fraction of a floating-point result. *)
  fun float_result ({result = Float format, ...} : formats) = format
    | float_result _ = raise Declined "the result is not floating-point"

  (* The least number of bits that count to [n]. *)
  fun bits_for n =
    if n = Arbnum.one then Arbnum.zero
    else Arbnum.plus1 (Arbnum.log2 (Arbnum.less1 n))

  (* Widths of the auxiliary words of a circuit, by the names of the type
     variables of its law. *)
  type widths = (string * Arbnum.num) list

  fun instantiate_widths admission (widths : widths) theorem =
    Thm.INST_TYPE (List.map
      (fn (name, width) =>
        let val ty = word_type width
        in
          SmtWordGraph.admit_primitive_type admission ty;
          Type.mk_vartype name |-> wordsSyntax.dest_word_type ty
        end) widths) theorem

  fun addsub_widths formats =
    let
      val (e, f) = float_result formats
      val d = Arbnum.+ (f, Arbnum.fromInt 5)
      val maximum = Arbnum.-
        (Arbnum.pow (Arbnum.two, e), Arbnum.fromInt 2)
    in [("'c", bits_for (Arbnum.+ (maximum, d))), ("'d", d)] end

  fun max_width (a, b) = if Arbnum.< (a, b) then b else a

  fun exponent_max e = Arbnum.less1 (Arbnum.pow (Arbnum.two, Arbnum.less1 e))

  (* [bound] is the least required power at the sign bit. The other
     constraints come from the rounder's shift count and its operation. *)
  fun rounder_widths {fraction = f, bound, minimum} =
    let
      val s = Arbnum.+ (f, Arbnum.fromInt 5)
      val signed = Arbnum.plus1 (bits_for bound)
      val count = bits_for (Arbnum.+ (f, Arbnum.fromInt 4))
      val c = max_width (minimum, max_width (signed, count))
    in [("'s", s), ("'d", Arbnum.* (Arbnum.two, s)), ("'c", c)] end

  (* Operations on normalised significands use the same exponent range.
     Their intermediate words depend on the operation. *)
  fun normalised_rounder_widths intermediate_widths formats =
    let
      val (e, f) = float_result formats
      val m = Arbnum.plus1 f
    in
      ("'m", m) :: intermediate_widths m @
      rounder_widths {fraction = f, minimum = Arbnum.+ (e, Arbnum.two),
        bound = Arbnum.* (Arbnum.two, Arbnum.+ (exponent_max e, f))}
    end

  (* The product, common alignment word, and normalised rounder input.
     The exponent sign bit covers the product's low range and cancellation. *)
  fun fma_widths formats =
    let
      val (e, f) = float_result formats
      val m = Arbnum.plus1 f
      val b = exponent_max e
      val product_bound = Arbnum.plus1
        (Arbnum.* (Arbnum.two, Arbnum.+ (b, f)))
      val cancellation_bound = Arbnum.+
        (b, Arbnum.+ (Arbnum.* (Arbnum.fromInt 3, f),
          Arbnum.fromInt 4))
      val bound = max_width (product_bound, cancellation_bound)
    in
      [("'m", m), ("'p", Arbnum.* (Arbnum.two, m)),
       ("'a", Arbnum.+ (Arbnum.* (Arbnum.two, f),
         Arbnum.fromInt 7))] @
      rounder_widths {fraction = f, minimum = Arbnum.+ (e, Arbnum.two),
        bound = bound}
    end

  fun conversion_widths (formats : formats) =
    let
      val (e, f) = float_result formats
      val (extra, operand_bound) =
        case #operands formats of
          [Float (source_e, source_f)] =>
            ([("'m", Arbnum.plus1 source_f)],
             Arbnum.plus1 (Arbnum.+ (exponent_max source_e, source_f)))
        | [Bits width] => ([], width)
        | _ => raise Declined "conversion needs one operand"
      val result_bound = Arbnum.plus1 (Arbnum.* (Arbnum.two, exponent_max e))
    in
      ("'j", Arbnum.+ (f, Arbnum.fromInt 4)) :: extra @
      rounder_widths {fraction = f, minimum = Arbnum.one,
        bound = max_width (operand_bound, result_bound)}
    end

  val mul_widths = normalised_rounder_widths
    (fn m => [("'p", Arbnum.* (Arbnum.two, m))])

  val div_widths = normalised_rounder_widths
    (fn m => [("'p", Arbnum.+ (Arbnum.* (Arbnum.fromInt 3, m), Arbnum.two))])

  (* Remainder aligns significands over the full exponent gap.  Its unsigned
     dividend is wider than the rounder's intermediate word. *)
  fun rem_widths formats =
    let
      val (e, f) = float_result formats
      val n = exponent_max e
      val s = Arbnum.+ (f, Arbnum.fromInt 5)
      val dividend = Arbnum.+
        (Arbnum.* (Arbnum.two, Arbnum.+ (n, f)), Arbnum.fromInt 5)
      val bound = Arbnum.*
        (Arbnum.two, Arbnum.+ (Arbnum.+ (n, f), Arbnum.fromInt 3))
      val rounder = rounder_widths
        {fraction = f, minimum = Arbnum.+ (e, Arbnum.two),
         bound = bound}
    in
      [("'m", Arbnum.plus1 f), ("'d", dividend),
       ("'h", Arbnum.* (Arbnum.two, s))] @
      List.filter (fn (name, _) => name <> "'d") rounder
    end

  val sqrt_widths = normalised_rounder_widths
    (fn m =>
      let val p = Arbnum.+ (m, Arbnum.fromInt 5)
      in [("'p", p), ("'u", Arbnum.plus1 p)] end)

  (* Include the hidden bit in the significand word. The count word
     holds every input exponent and fraction position. *)
  fun integral_widths formats =
    let
      val (e, f) = float_result formats
      val m = Arbnum.plus1 f
    in [("'m", m), ("'c", max_width (e, bits_for m))] end

  fun named_free name theorem =
    case List.find (fn variable =>
        Lib.fst (Term.dest_var variable) = name)
        (Term.free_vars (Thm.concl theorem)) of
      SOME variable => variable
    | NONE => raise Fail ("missing theorem variable " ^ name)

  (* A law of addition and subtraction, at one of the two. *)
  fun addsub_law subtract theorem =
    let
      val instance = Thm.INST
        [{redex = named_free "subtract" theorem,
          residue = if subtract then boolSyntax.T else boolSyntax.F}]
        theorem
    in simpLib.SIMP_RULE bossLib.pure_ss [boolTheory.COND_CLAUSES] instance end

  val rounding_mode_type = Lib.snd (Type.dom_rng (Term.type_of
    (Term.prim_mk_const
      {Thy = "smtfloat", Name = "smtfp_unpack_rounding"})))

  fun arithmetic_formats admission operation =
    let
      val format = arithmetic_format_of admission o Term.type_of
      val operands = List.filter
        (fn argument => Term.type_of argument <> rounding_mode_type)
        (Lib.snd (boolSyntax.strip_comb operation))
    in {operands = List.map format operands, result = format operation} end

  (* An operation whose circuit ends in a rounding step.  Under conditions on
     the widths of the auxiliary words, [law] equates the circuit at the
     fields of the operands with the operation; [widths] gives these widths
     for the formats of the operation, and [circuit] is the definition that
     packs the fields that the circuit computes. *)
  type rounded = {law : thm, circuit : thm, widths : formats -> widths}
  type rounded_shortcut = {rules : thm list, expose : thm}
  type rounded_exception =
    {applies : term -> bool, shortcut : rounded_shortcut}

  (* [operation] is the operation applied to its operands, floating-point ones
     given by their fields. *)
  fun build_rounded_schema admission expand
      (shortcut_rules : rounded_shortcut option)
      ({law, circuit, widths} : rounded) formats operation =
    let
      val law = instantiate_widths admission (widths formats) law
      val (_, equation) = boolSyntax.dest_imp (Thm.concl law)
      val specialized = Drule.INST_TY_TERM
        (Term.match_term (boolSyntax.rhs equation) operation) law
      val (premise, _) = boolSyntax.dest_imp (Thm.concl specialized)
      val premise_theorem = Drule.EQT_ELIM (bossLib.EVAL premise)
      val exact = Thm.SYM (Thm.MP specialized premise_theorem)
      val result = boolSyntax.rhs (Thm.concl exact)
      val shortcut = case shortcut_rules of
          SOME {rules, ...} => Conv.TRY_CONV
            (Conv.FIRST_CONV (List.map Conv.REWR_CONV rules)) result
        | NONE => Thm.REFL result
      (* Expose the three result fields without expanding their shared
         producer.  The field-projection conversion below lowers only fields
         demanded by the surrounding Boolean certificate. *)
      val exposed =
        if Term.aconv result (boolSyntax.rhs (Thm.concl shortcut)) then
          simpLib.SIMP_CONV bossLib.pure_ss
            [circuit, boolTheory.LET_THM, pairTheory.pair_CASE_def,
             pairTheory.UNCURRY] result
        else case shortcut_rules of
          SOME {expose, ...} => Thm.TRANS shortcut
            (Conv.REWR_CONV expose
              (boolSyntax.rhs (Thm.concl shortcut)))
        | NONE => raise Fail "rounded shortcut changed without a rule"
    in
      case expand of
        NONE => Thm.TRANS exact exposed
      | SOME prepare =>
          close_template (Thm.TRANS exact (Thm.TRANS exposed
            (prepare (boolSyntax.rhs (Thm.concl exposed)))))
    end

  (* The constant's type identifies its formats. Extract and admit them only
     when there is no cached schema. *)
  fun rounded_schema admission cache expand rounded formats operation =
    let val head = Lib.fst (boolSyntax.strip_comb operation)
    in
      case List.find (fn entry : schema_entry =>
          Term.compare (#operation entry, head) = EQUAL) (!cache) of
        SOME entry => #theorem entry
      | NONE =>
          let
            val theorem = build_rounded_schema admission expand NONE rounded
              (formats ()) operation
            val _ = cache := {operation = head, theorem = theorem} :: !cache
          in theorem end
    end

  (* Definitions of word helpers that are not particular to one operation.
     [close_schema] unfolds them in a law.  The projection conversion unfolds
     them, and those of the producers, where a circuit applies them. *)
  val common_definitions =
    [smtfloatTheory.smtfp_nan_pattern_def,
     smtfloatTheory.smtfp_mag_lt_def,
     smtfloatTheory.smtfp_word_equal_def,
     smtfloatTheory.smtfp_word_fp_eq_def,
     smtfloatTheory.smtfp_word_lt_def,
     smtfloatTheory.smtfp_word_le_def,
     smtfloatTheory.smtfp_word_gt_def,
     smtfloatTheory.smtfp_word_ge_def,
     smtfloatReplayEncodeWordTheory.smtfp_word_encode_fields_def,
     smtfloatReplayEncodeWordTheory.smtfp_word_encode_exponent_def,
     smtfloatReplayEncodeWordTheory.smtfp_word_encode_qrd_def,
     smtfloatReplayEncodeWordTheory.smtfp_word_quotient_round_def,
     smtfloatReplayEncodeWordTheory.smtfp_word_quotient_round_up_def,
     smtfloatReplayEncodeWordTheory.smtfp_word_pack_fields_def,
     smtfloatReplayEncodeWordTheory.smtfp_word_overflow_fields_def,
     smtfloatReplayWordTheory.smtfp_cvc_rounding_bits_def,
     smtfloatReplayWordTheory.smtfp_word_lsr_bv_def,
     smtfloatReplayWordTheory.smtfp_word_lsl_bv_def,
     smtfloatReplayWordTheory.smtfp_word_jam_bv_def,
     smtfloatReplayWordTheory.smtfp_cvc_unpacked_exponent_def,
     smtfloatReplayWordTheory.smtfp_cvc_unpacked_significand_def]

  fun close_schema theorem = Conv.CONV_RULE
    (Conv.RAND_CONV
      (simpLib.SIMP_CONV simpLib.empty_ss common_definitions)) theorem
    handle Conv.UNCHANGED => theorem

  val pack_mode_laws =
    List.map (fn mode => bossLib.EVAL (Term.mk_comb
      (Term.prim_mk_const
         {Thy = "smtfloat", Name = "smtfp_pack_rounding"},
       Term.prim_mk_const {Thy = "smtfloat", Name = mode})))
      ["RNE", "RNA", "RTP", "RTN", "RTZ"]

  (* [mode] as the unpacked form of its own packing, and the unpacked form of a
     variable word, over which a schema is built.  The packing is computed for
     a literal mode only, which the word graph would otherwise take for an
     unknown.  That of any other mode stays one term, also of a conditional
     one: a Z3 proof states the bits of a mode as that term (see
     [Z3_ProofParser]), which the word graph takes for an unknown, and nothing
     would relate it to packings pushed into the branches. *)
  fun unpacked_mode mode =
    let
      val inverse = Thm.SYM smtfloatTheory.smtfp_unpack_pack_rounding
      val equality = Drule.INST_TY_TERM
        (Term.match_term (boolSyntax.lhs (Thm.concl inverse)) mode) inverse
      val equality = Conv.CONV_RULE (Conv.RAND_CONV (Conv.RAND_CONV
        (Conv.TRY_CONV (Conv.FIRST_CONV
           (List.map Conv.REWR_CONV pack_mode_laws))))) equality
      val raw_mode = Term.genvar (word_type (Arbnum.fromInt 3))
    in
      (equality, Term.mk_comb (Term.prim_mk_const
        {Thy = "smtfloat", Name = "smtfp_unpack_rounding"}, raw_mode))
    end

  fun rounded_representation_with_exception
      (exceptional : rounded_exception option) expand rounded
      ({recurse, word_admission, schema_cache, ...} : context) term =
    let
      val (head, arguments) = boolSyntax.strip_comb term
      fun convert argument =
        if is_fp_type (Term.type_of argument) then
          let
            val descriptor = recurse argument
            val (bits, _) = placeholder descriptor
          in (#representation descriptor, bits) end
        else if Term.type_of argument = rounding_mode_type then
          unpacked_mode argument
        else (Thm.REFL argument, Term.genvar (Term.type_of argument))
      val converted = List.map convert arguments
      val congruence = rebuild head (List.map Lib.fst converted)
      val actual = boolSyntax.rhs (Thm.concl congruence)
      val operation = Term.list_mk_comb (head, List.map Lib.snd converted)
      val shortcut = case exceptional of
          SOME {applies, shortcut} =>
            if applies term then SOME shortcut else NONE
        | NONE => NONE
      val instantiated =
        case shortcut of
          SOME special =>
            build_rounded_schema word_admission expand (SOME special)
              rounded (arithmetic_formats word_admission actual) actual
        | NONE =>
          let
            val schema = rounded_schema word_admission schema_cache expand
              rounded (fn () => arithmetic_formats word_admission operation)
              operation
          in Drule.INST_TY_TERM
            (Term.match_term (boolSyntax.lhs (Thm.concl schema)) actual)
            schema end
    in Thm.TRANS congruence instantiated end

  fun expanded_rounded_representation expand rounded =
    rounded_representation_with_exception NONE expand rounded

  val rounded_representation = expanded_rounded_representation NONE

  (* Unroll the closed count into a chain of step applications. Field lowering
     expands each step's word operations when these fields are demanded. *)
  local
    val count = Conv.RATOR_CONV o Conv.RAND_CONV
    fun unroll term = Conv.ORELSEC
      (Conv.REWR_CONV arithmeticTheory.FUNPOW_0,
       Conv.EVERY_CONV [count numLib.num_CONV,
         Conv.REWR_CONV arithmeticTheory.FUNPOW_SUC,
         Conv.RAND_CONV unroll]) term
    fun loop term =
      if full_named "smtfloatWordSqrt" "smtfp_word_sqrt_loop" 3 term then
        Conv.EVERY_CONV [count bossLib.EVAL,
          Conv.REWR_CONV smtfloatWordSqrtTheory.smtfp_word_sqrt_loop_def,
          unroll] term
      else raise Conv.UNCHANGED
  in
    val expand_sqrt = Conv.THENC
      (simpLib.SIMP_CONV bossLib.pure_ss
        [smtfloatWordSqrtTheory.smtfp_word_sqrt_fields_def,
         smtfloatWordSqrtTheory.smtfp_word_sqrt_significand_def],
       Conv.DEPTH_CONV loop)
  end

  (* The theorem that rewrites [head] applied to [arguments] by [law], after
     each floating-point argument is replaced by its representation.
     [instantiate] applies the law to the field placeholders. *)
  fun law_at_fields recurse instantiate head arguments =
    let
      fun convert argument = if is_fp_type (Term.type_of argument) then
          let
            val descriptor = recurse argument
            val (bits, substitution) = placeholder descriptor
          in (#representation descriptor, bits, substitution) end
        else (Thm.REFL argument, argument, [])
      val converted = List.map convert arguments
      val equality = List.foldl
        (fn ((argument_equality, _, _), theorem) =>
          Thm.MK_COMB (theorem, argument_equality))
        (Thm.REFL head) converted
      val actual = boolSyntax.rhs (Thm.concl equality)
      val schematic = List.foldl
        (fn ((_, argument, _), function) =>
          Term.mk_comb (function, argument)) head converted
      val substitution = List.concat
        (List.map (fn (_, _, substitution) => substitution) converted)
    in
      Thm.TRANS equality (instantiate schematic actual substitution)
    end

  (* Producers.  [represent] gets the context and the term, and returns a
     theorem that equates the term with smtfp_bits of three words. *)

  (* [theorem] states the fields of the operation at operands given by
     their fields. *)
  fun field_law theorem =
    let val law = close_schema theorem
    in fn ({recurse, admission, ...} : context) => fn term =>
        let val (head, arguments) = boolSyntax.strip_comb term
        in law_at_fields recurse (instantiate_law admission law) head
          arguments end
    end

  fun constant law nan =
    let val schema = prepare_constant_schema law nan
    in fn ({admission, ...} : context) => fn term =>
        let
          val pattern = boolSyntax.lhs (Thm.concl schema)
          val specialized = Drule.INST_TY_TERM
            (Term.match_term pattern term) schema
          val _ = admit_schema admission specialized
        in Thm.TRANS (Thm.REFL term) specialized end
    end

  val addsub_definitions =
    [smtfloatReplayAddSubWordTheory.smtfp_word_addsub_def,
     smtfloatReplayAddSubWordTheory.smtfp_word_addsub_fields_def,
     smtfloatReplayAddSubWordTheory.smtfp_word_addsub_trace_def,
     smtfloatReplayAddSubWordTheory.smtfp_word_addsub_exp_def,
     smtfloatReplayAddSubWordTheory.smtfp_word_addsub_sig_def,
     smtfloatReplayAddSubWordTheory.smtfp_word_retained_scale_def,
     smtfloatReplayAddSubWordTheory.smtfp_word_bounded_align_def,
     smtfloatReplayAddSubWordTheory.smtfp_word_pair_trace_def,
     smtfloatReplayAddSubWordTheory.smtfp_word_addsub_zero_sign_def]

  fun addsub subtract = rounded_representation
    {law = addsub_law subtract
       smtfloatReplayAddSubWordTheory.smtfp_word_addsub_exact,
     circuit = smtfloatReplayAddSubWordTheory.smtfp_word_addsub_def,
     widths = addsub_widths}

  (* The helpers of the operations that are rounded by
     [smtfp_word_round]. *)
  val rounder_definitions =
    [smtfloatWordMulTheory.smtfp_word_unpack_def,
     smtfloatWordMulTheory.smtfp_word_unpack_significand_def,
     smtfloatWordMulTheory.smtfp_word_normalise_def,
     smtfloatWordMulTheory.smtfp_word_fit_def,
     smtfloatWordRoundTheory.smtfp_word_leading_zeros_def,
     smtfloatWordRoundTheory.smtfp_word_round_increment_def,
     smtfloatWordRoundTheory.smtfp_word_round_fields_def,
     smtfloatWordRoundTheory.smtfp_word_round_normalise_def,
     smtfloatWordRoundTheory.smtfp_word_round_shift_def,
     smtfloatWordRoundTheory.smtfp_word_round_sticky_def,
     smtfloatWordRoundTheory.smtfp_word_round_add_def,
     smtfloatWordRoundTheory.smtfp_word_round_sum_def,
     smtfloatWordRoundTheory.smtfp_word_round_carry_def,
     smtfloatWordRoundTheory.smtfp_word_round_result_def]

  (* Keep replay evaluation isolated from clients that extend the global
     compset. The conversions installed here all return kernel proofs. *)
  val ground_compset = smtfloatLib.add_smtfloat_to_compset
    (computeLib.copy (computeLib.the_compset ()))
  val ground_compute = computeLib.CBV_CONV ground_compset

  val constant_order = Lib.pair_compare (String.compare, String.compare)
  val partial_rules =
    let
      fun add ((key, transforms), rules) =
        let val equations = List.concat (List.mapPartial
              (fn clauses.RRules equations => SOME equations | _ => NONE)
              transforms)
        in if null equations then rules
           else Redblackmap.insert (rules, key, equations)
        end
    in
      List.foldl add (Redblackmap.mkDict constant_order)
        (computeLib.listItems ground_compset)
    end

  fun new_value_reduction compute =
    let
      val values = SmtReplayCanon.new_pointer_table ()
      val smtfp_constructor =
        Term.prim_mk_const {Thy = "smtfloat", Name = "SmtFp"}
      fun constructor head =
        Term.is_const head andalso
        (TypeBase.is_constructor head orelse
         Term.same_const head smtfp_constructor)
      fun number_literal tm =
        numSyntax.is_numeral tm orelse wordsSyntax.is_word_literal tm orelse
        binary_ieeeSyntax.is_ground_real tm
      fun literal tm =
        Term.is_const tm orelse number_literal tm orelse
        smtfloatLib.is_ground_float tm
      fun value tm = SmtPointerTable.memo values tm (fn () =>
        literal tm orelse
        (case boolSyntax.strip_comb tm of
           (head, args as _ :: _) =>
             constructor head andalso List.all value args
         | _ => false))
      val let_rule = Conv.REWR_CONV boolTheory.LET_THM
      fun evaluate evaluator tm =
        SOME (Conv.CHANGED_CONV evaluator tm)
        handle Conv.UNCHANGED => NONE
             | Feedback.HOL_ERR error =>
                 if SmtResource.is_limit error then
                   raise Feedback.HOL_ERR error
                 else NONE
      val dispatching = ref []
      fun active tm = List.exists (Library.same_term tm) (!dispatching)
      fun resume visit tm theorem =
        let val result = SmtReplayCanon.right_side theorem
        in
          if Library.same_term tm result orelse active result then NONE
          else
            let
              val pending = !dispatching
              val _ = dispatching := tm :: pending
              val next = Exn.capture
                (SmtReplayCanon.continue_reduction visit) theorem
              val _ = dispatching := pending
            in SOME (Exn.release next) end
        end
      fun restore visit tm substitutions theorem =
        let
          val parameters = List.mapPartial (fn {redex, residue} =>
            if SmtReplayCanon.small_expression residue then NONE
            else SOME redex) substitutions
          (* Keep a large captured operand outside a returned abstraction,
             including when a constructor carries the function to its next
             application. The delayed application is beta-equivalent. *)
          fun defer _ abstraction =
            let val captured = List.filter
                  (fn parameter => Term.free_in parameter abstraction)
                  parameters
            in
              if null captured then NONE
              else
                let
                  val function = List.foldr Term.mk_abs abstraction captured
                  val application = Term.list_mk_comb (function, captured)
                in SOME (Thm.SYM (Drule.LIST_BETA_CONV application)) end
            end
          val protected =
            if null parameters then theorem
            else
              let val protect = SmtReplayCanon.new_shared_rewriter_with_binders
                    defer SmtReplayTermBridge.exact_left
                    {whole = Lib.K (Lib.K NONE), node = Lib.K (Lib.K NONE)}
              in SmtReplayCanon.continue_reduction protect theorem end
        in resume visit tm (Thm.INST substitutions protected) end

      fun available term =
        let val (head, _) = strip_comb term in
          (* Data constructors expose usable fields. FP abstractions
             become available through the ground-value check. *)
          value term orelse Term.is_var term orelse Term.is_abs term orelse
          (Term.is_const head andalso TypeBase.is_constructor head) orelse
          Lib.can Type.dom_rng (Term.type_of term)
        end
      val partial = ref (Redblackmap.mkDict constant_order)
      fun outer_evaluator head =
        let
          val {Name, Thy, ...} = Term.dest_thy_const head
          val key = (Name, Thy)
        in
          case Redblackmap.peek (!partial, key) of
            SOME evaluator => evaluator
          | NONE =>
              let
                (* Partial dispatch uses this head's equations. The
                   shared visitor handles other operations it exposes. *)
                val evaluator = Option.map
                  (computeLib.WEAK_CBV_CONV o computeLib.new_compset)
                  (Redblackmap.peek (partial_rules, key))
                val _ = partial :=
                  Redblackmap.insert (!partial, key, evaluator)
              in evaluator end
        end
      fun applies_parameter substitutions term =
        case strip_comb term of
          (operator, _ :: _) =>
            Term.is_var operator andalso
            List.exists (fn {redex, residue} =>
              Library.same_term operator redex) substitutions
        | _ => false

      fun dispatch evaluator visit tm head arguments =
        let
          val opaque = SmtReplayCanon.new_pointer_table ()
          val substitutions = ref []
          (* The outer operation can inspect a constructor tag or discard
             a field without evaluating the field's residual expression. *)
          fun compact argument =
            if value argument then argument
            else SmtPointerTable.memo opaque argument (fn () =>
              let val variable = Term.genvar (Term.type_of argument)
              in
                substitutions :=
                  {redex = variable, residue = argument} :: !substitutions;
                variable
              end)
          fun prepare argument =
            if value argument then argument
            else
              let val (operator, children) = boolSyntax.strip_comb argument in
                if not (null children) andalso constructor operator then
                  Term.list_mk_comb (operator, List.map compact children)
                else compact argument
              end
          val input = Term.list_mk_comb (head, List.map prepare arguments)
          fun finish theorem =
            let val result = SmtReplayCanon.right_side theorem
            in
              (* A constructor with unresolved fields or a returned function
                 can still be consumed. Leave stalled expansions opaque. *)
              if available result orelse
                 SmtResource.exists_dag
                   (applies_parameter (!substitutions)) result then
                restore visit tm (!substitutions) theorem
              else NONE
            end
        in Option.join (Option.map finish (evaluate evaluator input)) end

      fun floating_head term =
        case head_name term of
          SOME ("smtfloat", _) => true
        | SOME ("binary_ieee", _) => true
        | _ => false

      val guarded_binders = SmtReplayCanon.new_pointer_table ()
      fun guarded_binder binder =
        SmtPointerTable.memo guarded_binders binder (fn () =>
          let
            val _ = SmtResource.check_nodes "term_children"
              (fn limit => fn term => Option.getOpt
                (SmtReplayImport.bounded_raw_size limit term, limit + 1))
              SmtResource.max_bv_replay_term_nodes binder
            val seen = SmtReplayCanon.new_pointer_table ()
            (* Inspect the count-only view for floating-point calls.
               Any placeholder replaces the whole abstraction. *)
            fun guard term =
              if Term.is_comb term then
                let val (head, operands) = strip_comb term
                in floating_head head orelse
                   not (SmtPointerTable.mark seen term) orelse
                   guard head orelse List.exists guard operands
                end
              else if Term.is_abs term then
                guard (SmtReplayImport.count_body term)
              else Term.is_const term andalso
                   floating_head term andalso
                   Lib.can Type.dom_rng (Term.type_of term)
          in guard (SmtReplayImport.count_body binder) end)

      fun reduce_arguments reduce head arguments =
        let val equations = List.map reduce arguments in
          if List.exists Option.isSome equations then
            SOME (rebuild head (ListPair.mapEq
              (fn (argument, eq) => Option.getOpt (eq, Thm.REFL argument))
              (arguments, equations)))
          else NONE
        end

      val arguments_evaluated = SmtReplayCanon.new_pointer_table ()
      (* Expose the full constructor spine to stock CBV. Unfolding a shared
         residual or calling a floating-point primitive on one is left to
         the shared visitor. *)
      val stock_trials = SmtReplayCanon.new_pointer_table ()
      fun stock_argument visit term =
        if active term then (NONE, false)
        else SmtPointerTable.memo stock_trials term (fn () =>
          let
            val operands = SmtReplayCanon.new_pointer_table ()
            val shared = SmtReplayCanon.new_pointer_table ()
            val spines = SmtReplayCanon.new_pointer_table ()
            fun count_operand tm =
              if not (Term.is_comb tm) then ()
              else if SmtPointerTable.mark operands tm then
                ignore (count_prefix tm)
              else ignore (SmtPointerTable.mark shared tm)

            (* Count the prefix's operands in each application using
               it. Two visits suffice to detect repeated operand uses. *)
            and count_prefix tm =
              if not (Term.is_comb tm) then
                (tm, Susp.delay (fn () => Term.type_of tm))
              else
                case SmtPointerTable.probe spines tm of
                  SmtPointerTable.Bound
                      {shape, repeated,
                       children = (operator, argument), ...} =>
                    (if !repeated then ()
                     else
                       (repeated := true;
                        ignore (count_prefix operator);
                        count_operand argument);
                     shape)
                | SmtPointerTable.Unbound place =>
                    let
                      (* Opening a delayed substitution can allocate
                         fresh children. Reuse this pair in both passes. *)
                      val children as (operator, argument) = Term.dest_comb tm
                      val (head, operator_type) = count_prefix operator
                      val _ = count_operand argument
                      val shape = (head, Susp.delay (fn () =>
                        #2 (Type.dom_rng (Susp.force operator_type))))
                      val _ = SmtPointerTable.settle spines place tm
                        {children = children, shape = shape,
                         repeated = ref false, suffix = ref NONE}
                    in shape end
            val _ = count_operand term
            fun spine tm = valOf (SmtPointerTable.lookup spines tm)
            val opaque = SmtReplayCanon.new_pointer_table ()
            val substitutions = ref []
            fun mask tm = SmtPointerTable.memo opaque tm (fn () =>
              let
                val ty = if Term.is_comb tm then
                    Susp.force (#2 (#shape (spine tm)))
                  else Term.type_of tm
                val variable = Term.genvar ty
              in
                substitutions :=
                  {redex = variable, residue = tm} :: !substitutions;
                variable
              end)
            fun literal_operand head ty tm =
              Term.is_const head andalso
              (number_literal tm orelse
               let val result_type = Susp.force ty in
                 (TypeBase.is_record_type result_type orelse
                  Lib.can binary_ieeeSyntax.dest_float_ty result_type)
                 andalso smtfloatLib.is_ground_float tm
               end)
            fun sketch tm =
              if Term.is_abs tm then
                if guarded_binder tm then mask tm else tm
              else if Term.is_const tm then
                if floating_head tm andalso
                   Lib.can Type.dom_rng (Term.type_of tm) then mask tm else tm
              else if not (Term.is_comb tm) then tm
              else
                let val (head, ty) = #shape (spine tm) in
                  if literal_operand head ty tm then tm
                  else if Option.isSome (SmtPointerTable.lookup shared tm)
                       orelse floating_head head andalso not (value tm) then
                    mask tm
                  else
                    case sketch_prefix tm of
                      (prefix, []) => prefix
                    | (prefix, suffix) =>
                        Term.list_mk_comb (prefix, List.rev suffix)
                end
            (* Retain unchanged prefixes and cache changed suffixes. The
               kernel checks the suffix's applications together instead
               of rechecking the operator type after every new argument. *)
            and sketch_prefix tm =
              if not (Term.is_comb tm) then (sketch tm, [])
              else
                let
                  val {children = (operator, argument), suffix = saved, ...} =
                    spine tm
                in
                  case !saved of
                    SOME result => result
                  | NONE =>
                      let
                        val (prefix, suffix) = sketch_prefix operator
                        val next = sketch argument
                        val result =
                          if null suffix andalso
                             Portable.pointer_eq (operator, prefix) andalso
                             Portable.pointer_eq (argument, next) then (tm, [])
                          else (prefix, next :: suffix)
                        val _ = saved := SOME result
                      in result end
                end
            val input = sketch term
            val bindings = !substitutions
            fun retains_parameter result =
              if null bindings then false
              else
                let val free = SmtReplayImport.free_variables_dag result in
                  List.exists (fn {redex, ...} => HOLset.member (free, redex))
                    bindings
                end
            fun continue residual =
              case ground_argument visit residual of
                SOME theorem => SOME theorem
              | NONE =>
                  case visit residual of
                    NONE => NONE
                  | SOME theorem =>
                      let val result = SmtReplayCanon.right_side theorem in
                        if value result then SOME theorem
                        else if Library.same_term residual result then NONE
                        else Option.map (Thm.TRANS theorem)
                          (ground_argument visit result)
                      end
            fun finish theorem =
              let val result = SmtReplayCanon.right_side theorem in
                if value result then SOME (Thm.INST bindings theorem)
                else if retains_parameter result then
                  (* A selection can leave a masked value in a smaller
                     demand. Re-sketch that result before falling back to
                     the shared visitor. *)
                  Option.join (Option.map
                    (Option.filter (value o SmtReplayCanon.right_side))
                    (restore continue term bindings theorem))
                else NONE
              end
          in (Option.join (Option.map finish (evaluate compute input)),
              not (null (!substitutions)))
          end)

      and ground_argument visit term =
        if active term then NONE
        else SmtPointerTable.memo arguments_evaluated term (fn () =>
          if value term orelse open_real term then NONE
          else
            case stock_argument visit term of
              (SOME theorem, _) => SOME theorem
            | (NONE, false) => NONE
            | (NONE, true) =>
                let val (head, arguments) = strip_comb term in
                  (* A masked value may be needed. Try its proper operands
                     independently, sharing the cache across occurrences. *)
                  case reduce_arguments (ground_argument visit)
                         head arguments of
                    NONE => NONE
                  | SOME exposed =>
                      let
                        val result = SmtReplayCanon.right_side exposed
                        val (_, operands) = strip_comb result
                        val evaluated =
                          if floating_head result andalso
                             List.all value operands
                          then evaluate compute result
                          else #1 (stock_argument visit result)
                      in
                        Option.map (Thm.TRANS exposed)
                          (Option.join (Option.map
                            (Option.filter (value o SmtReplayCanon.right_side))
                            evaluated))
                      end
                end)

      fun real_application reduce head arguments =
        Option.map (fn prepared =>
          let
            val result = SmtReplayCanon.right_side prepared
            val (_, operands) = strip_comb result
          in
            if List.all value operands then
              Option.getOpt (Option.map (Thm.TRANS prepared)
                (evaluate compute result), prepared)
            else prepared
          end) (reduce_arguments reduce head arguments)

      fun real_boundary visit tm =
        if full_named "smtfloat" "smtfp_from_real" 2 tm andalso
           not (active tm) andalso not (open_real tm) then
          let val (head, arguments) = strip_comb tm in
            if List.all value arguments then NONE
            else
              case real_application (fn argument =>
                  if value argument then NONE
                  else #1 (stock_argument visit argument)) head arguments of
                SOME theorem =>
                  if value (SmtReplayCanon.right_side theorem)
                  then SOME (SOME theorem) else NONE
              | NONE => NONE
          end
        else NONE

      fun under_arguments 0 conv = conv
        | under_arguments count conv =
            Conv.RATOR_CONV (under_arguments (count - 1) conv)
      fun binder_step term =
        let
          val (head, arguments) = strip_comb term
          val arity = List.length arguments
        in
          if Term.is_abs head andalso arity >= 1 then
            SOME (under_arguments (arity - 1) Thm.BETA_CONV term)
          else if arity >= 2 andalso head_name head = SOME ("bool", "LET")
          then SOME (under_arguments (arity - 2) let_rule term)
          else NONE
        end
      fun contract visit tm head arguments =
        let
          (* Each eager beta step copies its body. Keep the actual operands
             out of that body until the applied prefix has been consumed. *)
          fun parameter operand =
            {redex = Term.genvar (Term.type_of operand), residue = operand}
          val substitutions = List.map parameter arguments
          val input = Term.list_mk_comb (head, List.map #redex substitutions)
          fun prefix theorem =
            case binder_step (SmtReplayCanon.right_side theorem) of
              NONE => theorem
            | SOME step => prefix (Thm.TRANS theorem step)
          val contracted = SmtReplayCanon.continue_reduction visit
            (prefix (Thm.REFL input))
        in restore visit tm substitutions contracted end
      fun node visit tm =
        let val (head, arguments) = strip_comb tm in
          if active tm then NONE
          else if Term.is_abs head orelse
                  (head_name head = SOME ("bool", "LET") andalso
                   List.length arguments >= 2) then
            contract visit tm head arguments
          else if value tm then NONE
          else if Term.is_const head andalso List.all value arguments then
            evaluate compute tm
          else if full_named "smtfloat" "smtfp_from_real" 2 tm then
            if open_real tm then NONE
            else real_application (ground_argument visit) head arguments
          else if Term.is_const head andalso not (constructor head) then
            (case outer_evaluator head of
               NONE => NONE
             | SOME evaluator => dispatch evaluator visit tm head arguments)
          else NONE
        end
      val visit = SmtReplayCanon.new_shared_ground_rewriter_with_outer
        SmtReplayTermBridge.exact_left real_boundary node
      fun reduce term = Option.getOpt (visit term, Thm.REFL term)
    in (reduce, value) end

  fun new_ground_value_reduction () = new_value_reduction ground_compute

  fun ground_eval_using compute term =
    if SmtResource.exists_dag (full_named "smtfloat" "smtfp_from_real" 2)
         term then Lib.fst (new_value_reduction compute) term
    else compute term

  val ground_eval_conv = ground_eval_using ground_compute

  fun ground_eval_with other =
    ground_eval_using (Conv.THENC (other, ground_compute))

  fun represent_real _ term =
    if open_real term then expose_leaf term
    else
      let
        val (reduce, is_value) = new_ground_value_reduction ()
        val evaluated = reduce term
        val result = boolSyntax.rhs (Thm.concl evaluated)
      in
        if not (is_value result) then expose_leaf term
        else
          let
            val representation = expose_leaf result
            val (head, fields) = boolSyntax.strip_comb
              (boolSyntax.rhs (Thm.concl representation))
            val equations = List.map reduce fields
          in
            if List.all (wordsSyntax.is_word_literal o boolSyntax.rhs o
                         Thm.concl) equations then
              Thm.TRANS (Thm.TRANS evaluated representation)
                (rebuild head equations)
            else expose_leaf term
          end
      end

  val conversion_definitions =
    smtfloatWordConvertTheory.smtfp_word_convert_round_fields_def ::
    smtfloatWordConvertTheory.smtfp_word_convert_significand_def ::
    rounder_definitions

  val bv_conversion_definitions =
    smtfloatWordConvertTheory.smtfp_word_from_bv_fields_def ::
    conversion_definitions

  val fma_exception : rounded_exception =
    let
      fun named name tm = head_name tm = SOME ("smtfloat", name)
      fun applies term =
        case boolSyntax.strip_comb term of
          (_, [_, x, y, z]) => named "smtfp_nan" z orelse
            named "smtfp_pinf" x andalso named "smtfp_pzero" y
        | _ => false
    in
      {applies = applies,
       shortcut =
         {rules =
            [smtfloatWordFmaTheory.smtfp_word_fma_nan_addend_max,
             smtfloatWordFmaTheory.smtfp_word_fma_inf_zero],
          expose = prepare_constant_schema
            smtfloatTheory.smtfp_nan_bits true}}
    end

  (* [definitions] are those of the word helpers that the operation's circuit
     applies and that [common_definitions] does not have. *)
  val producers =
    [{name = "smtfp_bits", definitions = [],
      represent = fn _ => Thm.REFL},
     {name = "smtfp_abs", definitions = [],
      represent = field_law smtfloatTheory.smtfp_abs_bits},
     {name = "smtfp_neg", definitions = [],
      represent = field_law smtfloatTheory.smtfp_neg_bits},
     {name = "smtfp_min", definitions = [],
      represent = field_law smtfloatTheory.smtfp_min_bits},
     {name = "smtfp_max", definitions = [],
      represent = field_law smtfloatTheory.smtfp_max_bits},
     {name = "smtfp_add", definitions = addsub_definitions,
      represent = addsub false},
     {name = "smtfp_sub", definitions = addsub_definitions,
      represent = addsub true},
     {name = "smtfp_mul",
      definitions =
        smtfloatWordMulTheory.smtfp_word_mul_fields_def ::
        smtfloatWordMulTheory.smtfp_word_multiply_shift_add ::
        rounder_definitions,
      represent = rounded_representation
        {law = smtfloatWordMulTheory.smtfp_word_mul_exact,
         circuit = smtfloatWordMulTheory.smtfp_word_mul_def,
         widths = mul_widths}},
     {name = "smtfp_fma",
      definitions =
        [smtfloatWordFmaTheory.smtfp_word_fma_fields_def,
         smtfloatWordFmaTheory.smtfp_word_align_sticky_def,
         smtfloatWordFmaTheory.smtfp_word_odd_addsub_def,
         smtfloatWordMulTheory.smtfp_word_multiply_shift_add] @
        rounder_definitions,
      represent = rounded_representation_with_exception
        (SOME fma_exception) NONE
        {law = smtfloatWordFmaTheory.smtfp_word_fma_exact,
         circuit = smtfloatWordFmaTheory.smtfp_word_fma_def,
         widths = fma_widths}},
     {name = "smtfp_div",
      definitions =
        smtfloatWordDivTheory.smtfp_word_div_fields_def ::
        smtfloatWordDivTheory.smtfp_word_div_finite_def ::
        smtfloatWordDivTheory.smtfp_word_div_quotient_def ::
        smtfloatWordDivTheory.smtfp_word_div_significand_def ::
        smtfloatWordDivTheory.smtfp_word_div_round_def ::
        smtfloatWordDivTheory.smtfp_word_div_shift_def ::
        rounder_definitions,
      represent = rounded_representation
        {law = smtfloatWordDivTheory.smtfp_word_div_exact,
         circuit = smtfloatWordDivTheory.smtfp_word_div_def,
         widths = div_widths}},
     {name = "smtfp_rem",
      definitions =
        smtfloatWordRemTheory.smtfp_word_rem_fields_def ::
        smtfloatWordRemTheory.smtfp_word_rem_fields_wide_def ::
        smtfloatWordRemTheory.smtfp_word_rem_operands_def ::
        smtfloatWordRemTheory.smtfp_word_rem_quotrem_def ::
        rounder_definitions,
      represent = rounded_representation
        {law = smtfloatWordRemTheory.smtfp_word_rem_exact,
         circuit = smtfloatWordRemTheory.smtfp_word_rem_def,
         widths = rem_widths}},
     {name = "smtfp_sqrt",
      definitions = smtfloatWordSqrtTheory.smtfp_word_sqrt_step_def ::
        rounder_definitions,
      represent = expanded_rounded_representation (SOME expand_sqrt)
        {law = smtfloatWordSqrtTheory.smtfp_word_sqrt_exact,
         circuit = smtfloatWordSqrtTheory.smtfp_word_sqrt_def,
         widths = sqrt_widths}},
     {name = "smtfp_round_to_integral",
      definitions =
        [smtfloatWordIntegralTheory.smtfp_word_round_to_integral_fields_def,
         smtfloatWordIntegralTheory.smtfp_word_integral_small_def,
         smtfloatWordIntegralTheory.smtfp_word_integral_middle_def,
         smtfloatWordRoundTheory.smtfp_word_round_increment_def],
      represent = rounded_representation
        {law = smtfloatWordIntegralTheory.smtfp_word_round_to_integral_exact,
         circuit = smtfloatWordIntegralTheory.smtfp_word_round_to_integral_def,
         widths = integral_widths}},
     {name = "smtfp_to_fp",
      definitions = smtfloatWordConvertTheory.smtfp_word_to_fp_fields_def ::
        smtfloatWordConvertTheory.smtfp_word_convert_unpack_def ::
        conversion_definitions,
      represent = rounded_representation
        {law = smtfloatWordConvertTheory.smtfp_word_to_fp_exact,
         circuit = smtfloatWordConvertTheory.smtfp_word_to_fp_def,
         widths = conversion_widths}},
     {name = "smtfp_from_ubv", definitions = bv_conversion_definitions,
      represent = rounded_representation
        {law = smtfloatWordConvertTheory.smtfp_word_from_ubv_exact,
         circuit = smtfloatWordConvertTheory.smtfp_word_from_ubv_def,
         widths = conversion_widths}},
     {name = "smtfp_from_sbv", definitions = bv_conversion_definitions,
      represent = rounded_representation
        {law = smtfloatWordConvertTheory.smtfp_word_from_sbv_exact,
         circuit = smtfloatWordConvertTheory.smtfp_word_from_sbv_def,
         widths = conversion_widths}},
     {name = "smtfp_from_real", definitions = [], represent = represent_real},
     {name = "smtfp_pzero", definitions = [],
      represent = constant smtfloatTheory.smtfp_pzero_bits false},
     {name = "smtfp_nzero", definitions = [],
      represent = constant smtfloatTheory.smtfp_nzero_bits false},
     {name = "smtfp_pinf", definitions = [],
      represent = constant smtfloatTheory.smtfp_pinf_bits false},
     {name = "smtfp_ninf", definitions = [],
      represent = constant smtfloatTheory.smtfp_ninf_bits false},
     {name = "smtfp_nan", definitions = [],
      represent = constant smtfloatTheory.smtfp_nan_bits true}]

  fun find_producer term =
    case head_name term of
      SOME ("smtfloat", name) =>
        List.find (fn producer => #name producer = name) producers
    | _ => NONE

  val helpers =
    let
      fun add (definition, entries) =
        let
          val (head, holes) = boolSyntax.strip_comb (boolSyntax.lhs
            (#2 (boolSyntax.strip_forall (Thm.concl definition))))
          val arity = List.length holes
          fun same {head = saved, arity = count, definition = _} =
            Term.same_const saved head andalso count = arity
        in
          if List.exists same entries then entries
          else {head = head, arity = arity, definition = definition} :: entries
        end
    in
      List.rev (List.foldl add []
        (common_definitions @ List.concat (List.map #definitions producers)))
    end

  (* The definition of the helper that [term] applies fully. *)
  fun helper_definition term =
    let val (head, arguments) = boolSyntax.strip_comb term
    in
      if not (Term.is_const head) then NONE else
      Option.map #definition (List.find
        (fn {head = saved, arity, ...} =>
          Term.same_const saved head andalso List.length arguments = arity)
        helpers)
    end

  fun new_projection_conversion () =
    let
      val admission = SmtSkeletonProve.new_type_admission_context ()
      fun compare_key ((left,lty),(right,rty)) =
        case KernelSig.id_compare (left,right) of
          EQUAL => Int.compare (lty,rty) | order => order
      val schemas = ref (Redblackmap.mkDict compare_key)
      fun helper term definition =
        let
          val (head, arguments) = boolSyntax.strip_comb term
          val _ = #intern admission (Term.type_of head)
          val _ = List.app (fn argument =>
            #intern admission (Term.type_of argument)) arguments
          val _ = #intern admission (Term.type_of term)
          (* The head fixes all types.  Literal/alias relationships need not
             be guessed: instantiate the same checked law for every operand. *)
          val key = (#Name (Term.dest_thy_constid head),
                     #type_id admission (Term.type_of head))
          val (variables,law) = case Redblackmap.peek (!schemas,key) of
              SOME saved => saved
            | NONE =>
                let
                  val variables = ListPair.mapEq (fn (i, argument) =>
                    Term.mk_var ("fp_field_operand_" ^ Int.toString i,
                      Term.type_of argument))
                    (List.tabulate (length arguments, I), arguments)
                  (* INST_TYPE classifies every changed constant in the
                     definition, not just its head. A format's polymorphic
                     first parameter can hide a closed shared dimension
                     which an RHS dimword/itself annotation exposes. Admit
                     those native classification prefixes prospectively.
                     Substitute only in the small generic annotations:
                     Type.type_subst does not traverse inserted Types. Do
                     not instantiate the theorem to discover this work, or
                     impose a full-Type bound on unused polymorphic suffixes. *)
                  val (_, equation) = boolSyntax.strip_forall
                    (Thm.concl definition)
                  val (generic_head, _) = boolSyntax.strip_comb
                    (boolSyntax.lhs equation)
                  val types = Type.match_type (Term.type_of generic_head)
                    (Term.type_of head)
                  fun admit node = #intern admission
                    (Type.type_subst types (Term.type_of node))
                  val _ = SmtResource.dag_nodes_up_to_with_inspector admit
                    SmtResource.max_bv_replay_term_nodes
                    (Thm.concl definition)
                  val law = (fn () =>
                      let
                        val (domains, _) = boolSyntax.strip_fun
                          (Term.type_of generic_head)
                        val generic_variables = ListPair.mapEq
                          (fn (variable, ty) =>
                            Term.mk_var (#1 (Term.dest_var variable), ty))
                          (variables, domains)
                        val generic_template = Term.list_mk_comb
                          (generic_head, generic_variables)
                        (* Matching, LET/beta and term substitution also
                           compare annotations. Finish them on generic
                           Types, not on an inserted polymorphic suffix. *)
                        val closed = close_template
                          (Conv.REWR_CONV definition generic_template)
                        val _ = SmtResource.dag_nodes_up_to_with_inspector
                          admit SmtResource.max_bv_replay_term_nodes
                          (Thm.concl closed)
                        val typed = Thm.INST_TYPE types closed
                        (* INST_TYPE rebuilds variable occurrences. Restore
                           shared hole atoms with checked nodewise equality
                           before INST: the experimental kernel's native
                           substitution map otherwise compares independent
                           equal variable Types all the way down. *)
                        fun share term =
                          if Term.is_var term then
                            (case List.find (fn variable =>
                                #1 (Term.dest_var variable) =
                                #1 (Term.dest_var term)) variables of
                               SOME variable => variable
                             | NONE => term)
                          else if Term.is_comb term then
                            let val (f, x) = Term.dest_comb term
                            in Term.mk_comb (share f, share x) end
                          else term
                      in SmtSkeletonProve.exact_conclusion
                        (share (Thm.concl typed)) typed end) ()
                  val _ = SmtResource.check_nodes "fp-field-schema"
                    SmtResource.term_nodes_up_to
                    SmtResource.max_bv_replay_term_nodes (Thm.concl law)
                  val _ = if Redblackmap.numItems (!schemas) <
                      SmtResource.max_skeleton_replay_dag_nodes then
                      schemas := Redblackmap.insert
                        (!schemas,key,(variables,law))
                    else ()
                in (variables,law) end
          (* Simultaneous insertion also handles source names equal to
             template holes. No binder or type pass follows. *)
          val inserted = Thm.INST (ListPair.mapEq
            (fn (variable, argument) => variable |-> argument)
            (variables, arguments)) law
        in SmtSkeletonProve.nodewise_exact_left term inserted end
      fun field_projection_conversion term =
    let
      fun direct theorem = Conv.REWR_CONV theorem term
      fun lift_source head theorem =
        Thm.MK_COMB (Thm.REFL head, theorem)
      fun projection () =
        let val (head, source) = case boolSyntax.strip_comb term of
              (head, [source]) => (head, source)
            | _ => raise Conv.UNCHANGED
        in
          lift_source head (field_projection_conversion source)
          handle Conv.UNCHANGED =>
            if boolSyntax.is_cond source then
              direct boolTheory.COND_RAND
            else
              (Conv.FIRST_CONV
                 [Conv.REWR_CONV pairTheory.FST,
                  Conv.REWR_CONV pairTheory.SND] term
               handle Feedback.HOL_ERR holerr =>
                 if Feedback.top_structure_of holerr = "Conv" andalso
                    Feedback.top_function_of holerr = "NO_CONV" then
                   raise Conv.UNCHANGED
                 else raise Feedback.HOL_ERR holerr)
        end
      val (head, arguments) = boolSyntax.strip_comb term
      fun priority () =
        let
          val (count, word) = case arguments of
            [count, word] => (count, word)
          | _ => raise Conv.UNCHANGED
          val count_theorem = priority_count_conversion count
          val assembled = Thm.MK_COMB
            (Thm.MK_COMB (Thm.REFL head, count_theorem), Thm.REFL word)
          val rebuilt = boolSyntax.lhs (Thm.concl assembled)
          (* MK_COMB allocates the two outer application constructors. The
             count conversion preserves its exact source, so ALPHA aligns
             just this spine over shared leaves. *)
          val aligned = Thm.TRANS (Thm.ALPHA term rebuilt) assembled
          val residue = boolSyntax.rhs (Thm.concl assembled)
          val reduced = Conv.FIRST_CONV
            (List.map Conv.REWR_CONV priority_laws) residue
        in Thm.TRANS aligned reduced end
      (* One step of the recursion of a product, whose count is a number of
         bits. *)
      fun shift_add () =
        Conv.THENC
          (Conv.RATOR_CONV (Conv.RATOR_CONV
             (Conv.RAND_CONV (Conv.QCONV bossLib.EVAL))),
           Conv.FIRST_CONV (List.map Conv.REWR_CONV shift_add_laws)) term
      (* A closed number or comparison of numbers, such as a width computed
         from dimensions.  Left as it is, the word graph would take it, or
         the bits of the number, for unknowns. *)
      fun numeric () =
        let
          fun is_number t = Term.type_of t = numSyntax.num
          val (_, operands) = boolSyntax.strip_comb term
        in
          (is_number term andalso not (numSyntax.is_numeral term) orelse
           Term.type_of term = Type.bool andalso
           not (List.null operands) andalso List.all is_number operands)
          andalso List.null (Term.free_vars term)
        end
      fun evaluate () =
        let val theorem = Conv.QCONV bossLib.EVAL term
        in
          if Term.aconv term (boolSyntax.rhs (Thm.concl theorem)) then
            raise Conv.UNCHANGED
          else theorem
        end
    in
      if numeric () then evaluate ()
      else if (full_named "pair" "FST" 1 term orelse
          full_named "pair" "SND" 1 term) then projection ()
      else if full_named "smtfloatReplayWord"
          "smtfp_word_priority" 2 term then
        priority ()
      else if full_named "smtfloatWordMul"
          "smtfp_word_shift_add" 3 term then
        shift_add ()
      else
        case helper_definition term of
          SOME definition => helper term definition
        | NONE =>
            if full_named "bool" "LET" 2 term then direct boolTheory.LET_THM
            else if full_named "pair" "pair_CASE" 2 term then
              direct pairTheory.pair_CASE_def
            else if full_named "pair" "UNCURRY" 2 term then
              direct pairTheory.UNCURRY
            else if Term.is_abs head andalso not (List.null arguments) then
              if Term.is_abs (Term.rator term) then BETA_CONV term
              else Conv.RATOR_CONV field_projection_conversion term
            else if rounding_case term then
              direct
                smtfloatReplayRoundingTheory.smtfp_rounding_case_unpack
            else if rounding_test term then
              let
                val rewrite = Conv.FIRST_CONV
                  (List.map Conv.REWR_CONV rounding_test_laws)
              in
                rewrite term handle Feedback.HOL_ERR error =>
                  if Feedback.top_structure_of error = "Conv" andalso
                     Feedback.top_function_of error = "NO_CONV" then
                    let val symmetry =
                      Conv.REWR_CONV boolTheory.EQ_SYM_EQ term
                    in Thm.TRANS symmetry
                      (rewrite (boolSyntax.rhs (Thm.concl symmetry))
                       handle Feedback.HOL_ERR error =>
                         if Feedback.top_structure_of error = "Conv" andalso
                            Feedback.top_function_of error = "NO_CONV" then
                           raise Conv.UNCHANGED
                         else raise Feedback.HOL_ERR error) end
                  else raise Feedback.HOL_ERR error
              end
            else raise Conv.UNCHANGED
    end

    in field_projection_conversion end

  fun convert_word_projection term = new_projection_conversion () term

  fun preflight admission term =
    let
      fun inspect node =
        if Term.is_abs node then
          #admit_abstraction admission "fp-graph-stage1" node
        else ignore (#intern admission (Term.type_of node))
      val _ = SmtResource.dag_nodes_up_to_with_inspector inspect
        (SmtResource.scaled SmtResource.max_bv_replay_term_nodes) term
      (* A scan truncated at the DAG cap means more tree nodes than the
         goal budget, so this check fails it. *)
    in SmtResource.check_nodes "fp-graph-stage1"
         SmtResource.term_nodes_up_to SmtResource.max_bitblast_term_nodes term
    end

  fun represent_internal admission word_admission schema_cache memo term =
    case List.find (fn (saved, _) => Portable.pointer_eq (term, saved))
        (!memo) of
      SOME (_, descriptor) => descriptor
    | NONE => if not (is_fp_type (Term.type_of term)) then
      raise Declined "term is not floating-point"
    else
      let
        val _ = ignore (#intern admission (Term.type_of term))
        (* Representation exposes each dimension as a word field. Admit
           those classification prefixes before constructing selectors, not
           the unused unfolded suffix of a polymorphic annotation. Already
           represented bits need no schema or additional classification. *)
        val _ = if full_named "smtfloat" "smtfp_bits" 3 term then ()
          else List.app (fn dimension => #intern admission
            (wordsSyntax.mk_word_type dimension))
            (#Args (Type.dest_thy_typeid (Term.type_of term)))
        val context : context =
          {recurse = represent_internal admission word_admission
             schema_cache memo,
           admission = admission, word_admission = word_admission,
           schema_cache = schema_cache}
        val equality = case find_producer term of
            SOME entry => #represent entry context term
          | NONE => if opaque_head term then expose_leaf term
                    else raise Declined "unsupported floating-point producer"
        val equality = Thm.TRANS (Thm.REFL term) equality
        val represented = boolSyntax.rhs (Thm.concl equality)
        val (sign, exponent, fraction) = bits_fields represented
        val descriptor =
          {value = term, sign = sign, exponent = exponent,
           fraction = fraction, representation = equality}
        val _ = memo := (term, descriptor) :: !memo
      in descriptor
      end

  fun represent term =
    SmtResource.with_bitblast_step_time "fp-graph-stage1"
      (fn term =>
        let
          val admission = new_type_checks ()
          val _ = preflight admission term
          val word_admission = SmtWordGraph.new_type_admission ()
          val schema_cache = ref ([] : schema_entry list)
          val memo = ref []
        in represent_internal admission word_admission schema_cache memo term end)
      term

  val atom_laws = List.map (fn (name, theorem) =>
    (name, close_schema theorem))
    [("smtfp_is_normal", smtfloatTheory.smtfp_is_normal_bits),
     ("smtfp_is_subnormal", smtfloatTheory.smtfp_is_subnormal_bits),
     ("smtfp_is_zero", smtfloatTheory.smtfp_is_zero_bits),
     ("smtfp_is_infinite", smtfloatTheory.smtfp_is_infinite_bits),
     ("smtfp_is_nan", smtfloatTheory.smtfp_is_nan_bits),
     ("smtfp_is_negative", smtfloatTheory.smtfp_is_negative_bits),
     ("smtfp_is_positive", smtfloatTheory.smtfp_is_positive_bits),
     ("smtfp_eq", smtfloatTheory.smtfp_eq_bits),
     ("smtfp_lt", smtfloatTheory.smtfp_lt_bits),
     ("smtfp_le", smtfloatTheory.smtfp_le_bits),
     ("smtfp_gt", smtfloatTheory.smtfp_gt_bits),
     ("smtfp_ge", smtfloatTheory.smtfp_ge_bits)]

  val equality_bits_law =
    close_schema smtfloatTheory.smtfp_equality_bits

  val finite_bits_law =
    let
      val operand = case boolSyntax.strip_comb
          (boolSyntax.lhs
            (Thm.concl smtfloatTheory.smtfp_is_finite_expansion)) of
          (_, [operand]) => operand
        | _ => raise Fail "malformed smtfp_is_finite_expansion"
      val represented = boolSyntax.lhs
        (Thm.concl smtfloatTheory.smtfp_bits_rep)
      val (bits_head, represented_fields) =
        boolSyntax.strip_comb represented
      val fields = List.map (Term.genvar o Term.type_of) represented_fields
      val bits = List.foldl
        (fn (field, function) => Term.mk_comb (function, field))
        bits_head fields
      val represented = Drule.INST_TY_TERM
        (Term.match_term operand bits)
        smtfloatTheory.smtfp_is_finite_expansion
    in
      close_schema
        (simpLib.SIMP_RULE simpLib.empty_ss
          [smtfloatTheory.smtfp_is_nan_bits,
           smtfloatTheory.smtfp_is_infinite_bits] represented)
    end

  fun law_for name =
    case List.find (fn (saved, _) => name = saved) atom_laws of
      SOME (_, theorem) => theorem
    | NONE => raise Declined ("unsupported FP atom " ^ name)

  val atom_names = "smtfp_is_finite" :: List.map Lib.fst atom_laws

  fun atom_arity name =
    if List.exists (fn saved => name = saved)
        ["smtfp_is_normal", "smtfp_is_subnormal", "smtfp_is_zero",
         "smtfp_is_infinite", "smtfp_is_nan", "smtfp_is_finite",
         "smtfp_is_negative", "smtfp_is_positive"] then 1
    else 2

  fun classify_atom term =
    let
      val _ = if Term.type_of term = Type.bool then ()
        else raise Declined "FP atom does not have Boolean result type"
    in
      if boolSyntax.is_eq term then
        let val (left, right) = boolSyntax.dest_eq term
        in
          if is_fp_type (Term.type_of left) andalso
             is_fp_type (Term.type_of right) then
            (Term.rator (Term.rator term), [left, right], equality_bits_law)
          else raise Declined "HOL equality is not over FP values"
        end
      else
        let
          val (head, arguments) = boolSyntax.strip_comb term
          val _ = if Term.is_const head then ()
            else raise Declined "FP atom head is not a registered constant"
          val name = case registered_name atom_names head of
              SOME name => name
            | NONE => raise Declined "not a registered FP predicate"
          val _ = if List.length arguments = atom_arity name then ()
            else raise Declined "FP atom has the wrong arity"
        in
          if name = "smtfp_is_finite" then
            (head, arguments, finite_bits_law)
          else (head, arguments, law_for name)
        end
    end

  fun lower_atom_domain term =
    let
      (* Inspect the instantiated head before asking for the type of a
         potentially huge Boolean/word application.  The full classifier
         still checks every admitted candidate. *)
      val candidate =
        if boolSyntax.is_eq term then
          let
            val equality = Term.rator (Term.rator term)
            val (operand_type, _) =
              Type.dom_rng (Term.type_of equality)
          in is_fp_type operand_type end
        else
          case head_name term of
            SOME ("smtfloat", name) =>
              List.exists (fn atom => atom = name) atom_names
          | _ => false
    in
      candidate andalso
      (ignore (classify_atom term); true)
    end
    handle Declined _ => false
         | Feedback.HOL_ERR _ => false

  fun convert_addsub_observation admission word_admission schema_cache memo
      term =
    let
      val (predicate, predicate_arguments) = boolSyntax.strip_comb term
      val operation = case predicate_arguments of
        [operation] => operation
      | _ => raise Declined "malformed add/sub observation"
      val observation =
        case registered_name ["smtfp_is_zero", "smtfp_is_nan"] predicate of
          SOME name => name
        | NONE => raise Declined "not a supported add/sub observation"
      val (operator, arguments) = boolSyntax.strip_comb operation
      val (mode, left, right) = case arguments of
        [mode, left, right] => (mode, left, right)
      | _ => raise Declined "malformed floating-point add/sub"
      val subtract =
        case head_name operation of
          SOME ("smtfloat", "smtfp_add") => false
        | SOME ("smtfloat", "smtfp_sub") => true
        | _ => raise Declined "zero observation is not over add/sub"
      val left_descriptor = represent_internal admission word_admission
        schema_cache memo left
      val right_descriptor = represent_internal admission word_admission
        schema_cache memo right
      val (mode_theorem, unpack) = unpacked_mode mode
      val operation_equality = rebuild operator
        [mode_theorem, #representation left_descriptor,
         #representation right_descriptor]
      val atom_equality = Thm.MK_COMB
        (Thm.REFL predicate, operation_equality)
      val actual = boolSyntax.rhs (Thm.concl atom_equality)
      val (left_bits, _) = placeholder left_descriptor
      val (right_bits, _) = placeholder right_descriptor
      val law =
        if observation = "smtfp_is_zero" then
          smtfloatReplayAddSubWordTheory.smtfp_addsub_is_zero_word_trace
        else
          smtfloatReplayAddSubWordTheory.smtfp_addsub_is_nan_word_fields
      val law2 = addsub_law subtract (instantiate_widths word_admission
        (addsub_widths
          {operands = List.map
             (arithmetic_format_of word_admission o Term.type_of)
             [left_bits, right_bits],
           result = arithmetic_format_of word_admission
             (Term.type_of left_bits)}) law)
      val (_, equation) = boolSyntax.dest_imp (Thm.concl law2)
      (* Discharge and close the bounded observation over field holes, not
         the already represented operands in [actual]. *)
      val schematic = Term.mk_comb (predicate,
        Term.list_mk_comb (operator, [unpack, left_bits, right_bits]))
      val specialized = Drule.INST_TY_TERM
        (Term.match_term (boolSyntax.lhs equation) schematic) law2
      val (premise, _) = boolSyntax.dest_imp (Thm.concl specialized)
      val premise_theorem = Drule.EQT_ELIM (bossLib.EVAL premise)
      val observation = close_schema (close_template
        (Thm.MP specialized premise_theorem))
      val _ = admit_schema admission observation
      val instantiated = Drule.INST_TY_TERM
        (Term.match_term (boolSyntax.lhs (Thm.concl observation)) actual)
        observation
    in Thm.TRANS (Thm.REFL term)
      (Thm.TRANS atom_equality instantiated) end

  fun convert_atom_internal term =
    let
      val admission = new_type_checks ()
      val _ = preflight admission term
      val word_admission = SmtWordGraph.new_type_admission ()
      val schema_cache = ref ([] : schema_entry list)
      val memo = ref []
      val (candidate_head, candidate_arguments) =
        boolSyntax.strip_comb term
      val direct_domain =
        case candidate_arguments of
          [operation] =>
            Option.isSome
              (registered_name ["smtfp_is_zero", "smtfp_is_nan"]
                candidate_head) andalso
            (case head_name operation of
               SOME ("smtfloat", "smtfp_add") => true
             | SOME ("smtfloat", "smtfp_sub") => true
             | _ => false)
        | _ => false
    in
      if direct_domain then
        convert_addsub_observation admission word_admission schema_cache memo
          term
      else
    let
      val (head, arguments, law) = classify_atom term
      val argument = SmtResource.with_bitblast_step_time
        "fp-graph-stage1-argument"
        (represent_internal admission word_admission schema_cache memo)
      fun instantiate schematic actual substitution =
        SmtResource.with_bitblast_step_time "fp-graph-stage1-law"
          (fn () => instantiate_law admission law schematic actual
            substitution) ()
      val result = law_at_fields argument instantiate head arguments
    in Thm.TRANS (Thm.REFL term) result end
    end

  val convert_atom = convert_atom_internal

  (* The selected word worker discovers/caches operator schemas on holes.
     Keep its term-facing FP binder/projection-first contract. In particular
     CPC's projection consumers call this on bounded producer templates and
     insert their large fields only after the complete word proof closes. *)
  fun lower_words term = SmtWordGraph.normalize_with_node_conversion
    (new_projection_conversion ()) term

  fun lower_using normalize_words convert_atom term =
    SmtResource.with_bitblast_step_time "fp-graph-stage1"
      (fn term =>
        let
          val converted = convert_atom term
          val right = boolSyntax.rhs (Thm.concl converted)
          val lowered = Conv.QCONV normalize_words right
        in Thm.TRANS converted lowered end) term

  val lower_atom = lower_using lower_words convert_atom

  (* Each context belongs to a single proof step with fixed operands.
     Only the common projection itself is reused: callers retain their
     different word rules, lexical stops and endpoint checks. *)
  type lowering =
    {atoms : thm SmtPointerTable.table, projection : Conv.conv}

  fun new_lowering () : lowering =
    let
      fun table () = SmtPointerTable.new
        {hint=SmtReplayImport.pointer_code 4, initial=1, plateau=4093}
      val projections = table ()
      val convert = Susp.delay new_projection_conversion
      fun projection term = SmtPointerTable.memo projections term
        (fn () => Susp.force convert term)
    in {atoms=table (),projection=projection} end

  fun convert_atom_in (context : lowering) term =
    SmtPointerTable.memo (#atoms context) term (fn () => convert_atom term)

  fun convert_word_projection_in (context : lowering) = #projection context

  fun lower_atom_in context = lower_using
    (SmtWordGraph.normalize_with_node_conversion
       (convert_word_projection_in context))
    (convert_atom_in context)

  val classification_rewrites =
    let
      val all_ones_nonzero = Rewrite.REWRITE_RULE [wordsTheory.WORD_NEG_1]
        wordsTheory.word_T_not_zero
    in
      [smtfloatTheory.smtfp_nan_pattern_def, all_ones_nonzero,
       Drule.NOT_EQ_SYM all_ones_nonzero, pairTheory.FST, pairTheory.SND]
    end

  val classifier_names = List.filter (fn name => atom_arity name = 1)
    atom_names

  (* Select a result branch on the operation's typed parameters and literal
     fields. Only the shallow operation goes through simplification. *)
  fun simplify_producer_classification known atom =
    let
      val (classifier, arguments, _) = classify_atom atom
      val operation = case arguments of
          [operand] => operand
        | _ => raise Conv.UNCHANGED
      val _ = Option.isSome (find_producer operation)
        orelse raise Conv.UNCHANGED
      val (operator, operands) = boolSyntax.strip_comb operation
      fun observations input =
        let
          val ty = Term.type_of input
          fun observe name =
            let
              val predicate = Term.mk_thy_const
                {Thy = "smtfloat", Name = name, Ty = Type.--> (ty, Type.bool)}
            in Option.map (fn fact => (predicate, fact))
                 (known (Term.mk_comb (predicate, input))) end
        in
          if is_fp_type ty then List.mapPartial observe classifier_names
          else []
        end
      val observations = List.map observations operands
      val _ = not (List.all List.null observations) orelse raise Conv.UNCHANGED
      fun parameter operand =
        let
          val ty = Term.type_of operand
          fun literal word = Term.is_const word orelse
            wordsSyntax.is_word_literal word
          val concrete = is_fp_type ty andalso
            (Term.is_const operand orelse
             full_named "smtfloat" "smtfp_bits" 3 operand andalso
             List.all literal (#2 (boolSyntax.strip_comb operand)))
        in
          if concrete then (operand, NONE)
          else let val variable = Term.genvar ty
               in (variable, SOME (variable |-> operand)) end
        end
      fun classify () =
        let
          val (parameters, bindings) =
            ListPair.unzip (List.map parameter operands)
          val schematic = Term.mk_comb (classifier,
            Term.list_mk_comb (operator, parameters))
          fun assume (parameter, observations) =
            List.map (fn (predicate, fact) =>
              (boolSyntax.mk_eq (Term.mk_comb (predicate, parameter),
                 boolSyntax.rhs (Thm.concl fact)), fact)) observations
          val facts = List.concat (ListPair.mapEq assume
            (parameters, observations))
          val context = new_lowering ()
          val convert = convert_atom_in context
          fun field_facts (assumption, _) =
            let
              val equality = Thm.TRANS (Thm.SYM
                (convert (boolSyntax.lhs assumption))) (Thm.ASSUME assumption)
            in
              if boolSyntax.Teq (boolSyntax.rhs assumption) then
                Drule.CONJUNCTS (Drule.EQT_ELIM equality)
              else [equality]
            end
          val project = Conv.QCONV (convert_word_projection_in context)
          fun expose term =
            if pairSyntax.is_fst term orelse pairSyntax.is_snd term then
              project term
            else if Term.type_of term = Type.bool then
              let val (head, arguments) = boolSyntax.strip_comb term in
                rebuild head (List.map expose arguments)
              end
            else Thm.REFL term
          val converted = convert schematic
          val conversion = Thm.TRANS converted
            (expose (boolSyntax.rhs (Thm.concl converted)))
          val rewrite = simpLib.SIMP_CONV boolSimps.bool_ss
            (classification_rewrites @
             List.concat (List.map field_facts facts))
          val evaluated = Conv.RIGHT_CONV_RULE rewrite conversion
          val residue = boolSyntax.rhs (Thm.concl evaluated)
          val _ = boolSyntax.Teq residue orelse boolSyntax.Feq residue
            orelse raise Conv.UNCHANGED
          val used = List.filter (fn (assumption, _) =>
            HOLset.member (Thm.hypset evaluated, assumption)) facts
          val compact = List.foldr (fn ((assumption, _), thm) =>
            Thm.DISCH assumption thm) evaluated used
          val substitution = List.mapPartial Lib.I bindings
          val _ = SmtReplayTermBridge.prepare_schema_substitution
            (SmtResource.term_nodes_up_to SmtResource.max_bv_replay_term_nodes
              (Thm.concl compact)) compact substitution
          (* Instantiate the compact implication all at once, then supply
             the original checked facts to exactly the premises it used. *)
          fun discharge ((_, fact), thm) =
            let val (premise, _) = boolSyntax.dest_imp (Thm.concl thm) in
              Thm.MP thm (SmtSkeletonProve.exact_conclusion premise fact)
            end
          val instantiated = List.foldl discharge
            (Thm.INST substitution compact) used
        in SmtReplayTermBridge.exact_left atom instantiated end
    in
      SmtResource.with_bitblast_step_time "fp-producer-classification"
        classify ()
    end
    handle Declined _ => raise Conv.UNCHANGED
end
