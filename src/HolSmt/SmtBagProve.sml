(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked multiplicity replay for bags and their array encodings. *)

structure SmtBagProve :> SmtBagProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtBagProve"

  datatype encoding = Direct | LoweredExtremum

  fun binder_too_large maximum =
    SmtResource.raise_limit "binder-opening"
      ("binder exceeds " ^ Int.toString maximum ^ " raw term nodes")

  fun named thy names tm =
    Term.is_const tm andalso
    let val {Thy, Name, ...} = Term.dest_thy_const tm
    in Thy = thy andalso List.exists (Lib.equal Name) names end

  (* Classification keeps the ordinary non-family bypass. Before either
     the predicate or the shared DAG walker opens a binder, admit its full
     annotation under the existing primitive-Type allowance; that admits
     every binder inside it too. This is local syntax policy, not a
     process-wide admission hook. *)
  fun mentions predicate root =
    let
      exception Found
      val maximum = SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      val check_type = SmtReplayArithmetic.new_type_check (fn () => ())
      fun children depth tm = if not (Term.is_abs tm) then
          SmtResource.term_children tm
        else if depth > 0 then
          [#2 (SmtReplayImport.dest_abs_preserving_names tm)]
        else
          (case SmtReplayImport.bounded_raw_size_with_type_check
              check_type maximum tm of
             NONE => binder_too_large maximum
           | SOME _ =>
               [#2 (SmtReplayImport.dest_abs_preserving_names tm)])
      fun inspect tm =
        (if Term.is_abs tm then check_type (Term.type_of tm) else ();
         if predicate tm then raise Found else ())
      fun search () =
        (let val summary = SmtResource.bounded_structure_with_children_at
               children inspect maximum root
             val _ = if #complete summary then () else
               SmtResource.raise_limit "theory-classification"
                 ("classification DAG exceeds " ^
                  Int.toString maximum ^ " nodes")
         in false end) handle Found => true
    in search () end

  fun is_bag_constant tm =
    named "bag"
      ["FINITE_BAG", "BAG_IN", "BAG_INN", "BAG_INSERT",
       "BAG_UNION", "BAG_DIFF", "BAG_MERGE",
       "BAG_INTER", "SUB_BAG", "EMPTY_BAG", "BAG_CARD", "BAG_FILTER",
       "BAG_CHOICE", "BAG_IMAGE", "BAG_EVERY", "ITBAG", "SET_OF_BAG",
       "BAG_OF_SET"] tm

  (* The emitted order tests use Boolean connectives and compare a signed
     difference with zero. These laws normalize the guards in replay. *)
  val count_guard_rewrites =
    let
      fun commute operator = Conv.CONV_RULE
        (Conv.RAND_CONV (Conv.REWR_CONV operator)) o Drule.SPEC_ALL
    in
      [boolTheory.NOT_CLAUSES, boolTheory.AND_CLAUSES, boolTheory.OR_CLAUSES,
       boolTheory.COND_CLAUSES,
       arithmeticTheory.GREATER_DEF, arithmeticTheory.GREATER_EQ,
       arithmeticTheory.LESS_EQ_REFL, prim_recTheory.NOT_LESS_0,
       arithmeticTheory.NOT_LESS, arithmeticTheory.NOT_LESS_EQUAL,
       HolSmtTheory.smt_int_count_order, HolSmtTheory.smt_nat_count_order,
       integerTheory.INT_GT, integerTheory.INT_GE,
       integerTheory.INT_NOT_LE, integerTheory.INT_NOT_LT,
       Conv.GSYM integerTheory.INT_NEG_MINUS1,
       Conv.GSYM (commute integerTheory.INT_MUL_SYM
         integerTheory.INT_NEG_MINUS1),
       Conv.GSYM integerTheory.int_sub,
       Conv.GSYM (commute integerTheory.INT_ADD_SYM integerTheory.int_sub),
       integerTheory.INT_SUB_LE, integerTheory.INT_SUB_LT,
       integerTheory.INT_POS, HolSmtTheory.smt_int_abs_le,
       Conv.GSYM integerTheory.INT_ABS]
    end

  val minus_one = intSyntax.mk_negated intSyntax.one_tm

  (* This is a dispatch hint. Inspect the emitted comparison and the reads
     at its branches, leaving the checked rewrites to pointwise replay. *)
  fun new_encoding_classifier () =
    let
      datatype guard = Constant of bool
                     | Order of (Term.term * Term.term) * encoding
      val order = SmtSkeletonProve.new_semantic_order ()
      val guards = Susp.delay SmtReplayCanon.new_pointer_table
      val indices = Susp.delay SmtReplayCanon.new_pointer_table
      fun same a b = order (a, b) = EQUAL
      fun same_pair (a, b) (l, r) =
        (same a l andalso same b r) orelse (same a r andalso same b l)
      fun zero t = same t intSyntax.zero_tm
      fun negative t =
        if intSyntax.is_negated t then SOME (intSyntax.dest_negated t)
        else if intSyntax.is_mult t then
          let val (a, b) = intSyntax.dest_mult t in
            if same a minus_one then SOME b
            else if same b minus_one then SOME a else NONE
          end
        else NONE
      fun difference t =
        if intSyntax.is_minus t then SOME (intSyntax.dest_minus t)
        else if intSyntax.is_plus t then
          let val (a, b) = intSyntax.dest_plus t in
            case negative b of SOME c => SOME (a, c)
            | NONE => Option.map (fn c => (b, c)) (negative a)
          end
        else NONE
      fun comparison t =
        if intSyntax.is_less t then SOME (intSyntax.dest_less t, Direct)
        else if intSyntax.is_leq t then SOME (intSyntax.dest_leq t, Direct)
        else if intSyntax.is_greater t then
          SOME (intSyntax.dest_greater t, LoweredExtremum)
        else if intSyntax.is_geq t then
          SOME (intSyntax.dest_geq t, LoweredExtremum)
        else if numSyntax.is_less t then SOME (numSyntax.dest_less t, Direct)
        else if numSyntax.is_leq t then SOME (numSyntax.dest_leq t, Direct)
        else if numSyntax.is_greater t then
          SOME (numSyntax.dest_greater t, LoweredExtremum)
        else if numSyntax.is_geq t then
          SOME (numSyntax.dest_geq t, LoweredExtremum)
        else NONE
      fun compare_counts ((l, r), kind) =
        let val diff = if zero l then difference r
                       else if zero r then difference l else NONE
        in case diff of SOME pair => Order (pair, LoweredExtremum)
                       | NONE => Order ((l, r), kind) end
      fun lowered (Order (pair, _)) = Order (pair, LoweredExtremum)
        | lowered constant = constant
      fun guard t = SmtPointerTable.memo (Susp.force guards) t (fn () =>
        if boolSyntax.Teq t then SOME (Constant true)
        else if boolSyntax.Feq t then SOME (Constant false)
        else if boolSyntax.is_neg t then
          Option.map (fn Constant b => Constant (not b) | order => order)
            (guard (boolSyntax.dest_neg t))
        else if boolSyntax.is_conj t then glue true (boolSyntax.dest_conj t)
        else if boolSyntax.is_disj t then glue false (boolSyntax.dest_disj t)
        else Option.map compare_counts (comparison t))
      and glue neutral (l, r) =
        case guard l of
          SOME (Constant b) =>
            if b = neutral then Option.map lowered (guard r)
            else SOME (Constant b)
        | left =>
            (case guard r of
               SOME (Constant b) =>
                 if b = neutral then Option.map lowered left
                 else SOME (Constant b)
             | SOME (Order (pair, _)) =>
                 (case left of SOME (Order (prior, _)) =>
                    if same_pair pair prior then
                      SOME (Order (pair, LoweredExtremum)) else NONE
                  | _ => NONE)
             | NONE => NONE)
      fun absolute t =
        if intSyntax.is_absval t then SOME (intSyntax.dest_absval t)
        else if boolSyntax.is_cond t then
          let
            val (test, a, b) = boolSyntax.dest_cond t
            fun encodes x y =
              case negative y of
                SOME value => same value x andalso
                  (case guard test of
                     SOME (Order (pair, _)) =>
                       same_pair pair (x, intSyntax.zero_tm)
                   | _ => false)
              | NONE => false
          in if encodes a b then SOME a
             else if encodes b a then SOME b else NONE end
        else NONE
      fun same_count a b =
        same a b orelse
        (case (absolute a, absolute b) of
           (SOME x, SOME y) => same x y | _ => false)
      fun count_index t = SmtPointerTable.memo (Susp.force indices) t (fn () =>
        if not (Term.is_comb t) then NONE
        else if intSyntax.is_Num t then count_index (intSyntax.dest_Num t)
        else if intSyntax.is_injected t then
          count_index (intSyntax.dest_injected t)
        else case absolute t of
          SOME value => count_index value
        | NONE =>
            if boolSyntax.is_cond t then
              let val (_, a, b) = boolSyntax.dest_cond t in common (a, b) end
            else if intSyntax.is_plus t then common (intSyntax.dest_plus t)
            else if numSyntax.is_plus t then common (numSyntax.dest_plus t)
            else if intSyntax.is_min t then common (intSyntax.dest_min t)
            else if intSyntax.is_max t then common (intSyntax.dest_max t)
            else if numSyntax.is_min t then common (numSyntax.dest_min t)
            else if numSyntax.is_max t then common (numSyntax.dest_max t)
            else case SmtArithProve.reading t of
              SmtArithProve.Unread => SOME (Term.rand t)
            | _ => NONE)
      and common (l, r) =
        case count_index l of
          SOME x => (case count_index r of
                       SOME y => if same x y then SOME x else NONE
                     | NONE => NONE)
        | NONE => NONE
      fun extremum t =
        let
          val (test, yes, no) = boolSyntax.dest_cond t
          fun branches l r = same_count l yes andalso same_count r no
        in
          if not (Term.is_comb yes andalso Term.is_comb no) then NONE
          else
            let val ty = Term.type_of yes in
              if ty <> intSyntax.int_ty andalso ty <> numSyntax.num then NONE
              else case common (yes, no) of
                SOME x => (case guard test of
                             SOME (Order ((l, r), kind)) =>
                               if branches l r orelse branches r l
                               then SOME (x, kind) else NONE
                           | _ => NONE)
              | NONE => NONE
            end
        end
      fun binder tm =
        let
          val check_type = SmtReplayArithmetic.new_type_check (fn () => ())
          val maximum = SmtResource.scaled SmtResource.max_bv_replay_term_nodes
          val _ = case SmtReplayImport.bounded_raw_size_with_type_check
              check_type maximum tm of
              SOME _ => ()
            | NONE => binder_too_large maximum
          val (x, body) = SmtReplayImport.dest_abs_preserving_names tm
          val count =
            if intSyntax.is_plus body then
              Option.map (fn at => (at, Direct))
                (common (intSyntax.dest_plus body))
            else if boolSyntax.is_cond body then extremum body else NONE
        in case count of
             SOME (at, kind) => (check_type (Term.type_of at);
               if same at x then SOME kind else NONE)
           | NONE => NONE
        end
      fun count tm =
        (if is_bag_constant tm then SOME Direct
         else if Term.is_abs tm then binder tm
         else if boolSyntax.is_cond tm then Option.map #2 (extremum tm)
         else NONE)
        handle Feedback.HOL_ERR _ => NONE
    in count end

  fun has_bag_encoding t =
    mentions (Option.isSome o new_encoding_classifier ()) t

  fun has_native_bag_encoding t = mentions is_bag_constant t

  fun bag_const name = Term.prim_mk_const {Thy = "bag", Name = name}

  (* Each admitted bag head has its own count/pointwise characterization.
     In particular CARD, FILTER, IMAGE and ITBAG are not admitted merely
     because the recognizer can name them. *)
  val bag_fact_table = [
    ("BAG_IN", bag_const "BAG_IN",
      [bagTheory.BAG_IN, bagTheory.BAG_INN]),
    ("BAG_INN", bag_const "BAG_INN", [bagTheory.BAG_INN]),
    ("BAG_INSERT", bag_const "BAG_INSERT", [bagTheory.BAG_INSERT]),
    ("BAG_UNION", bag_const "BAG_UNION", [bagTheory.BAG_UNION]),
    ("BAG_DIFF", bag_const "BAG_DIFF", [bagTheory.BAG_DIFF]),
    ("BAG_MERGE", bag_const "BAG_MERGE", [bagTheory.BAG_MERGE]),
    ("BAG_INTER", bag_const "BAG_INTER", [bagTheory.BAG_INTER]),
    ("SUB_BAG", bag_const "SUB_BAG", [bagTheory.SUB_BAG]),
    ("EMPTY_BAG", bag_const "EMPTY_BAG", [bagTheory.EMPTY_BAG]),
    ("BAG_CARD", bag_const "BAG_CARD",
      [bagTheory.BAG_CARD_THM, bagTheory.BAG_CARD_EMPTY,
       bagTheory.BAG_CARD_UNION, bagTheory.BAG_CARD_DIFF,
       bagTheory.BAG_CARD_BAG_INN]),
    ("BAG_FILTER", bag_const "BAG_FILTER",
      [bagTheory.BAG_FILTER_DEF, bagTheory.BAG_INN_BAG_FILTER,
       bagTheory.BAG_IN_BAG_FILTER]),
    ("BAG_IMAGE", bag_const "BAG_IMAGE",
      [bagTheory.BAG_IMAGE_DEF, bagTheory.BAG_IN_FINITE_BAG_IMAGE]),
    ("ITBAG", bag_const "ITBAG",
      [bagTheory.ITBAG_THM, bagTheory.ITBAG_EMPTY, bagTheory.ITBAG_INSERT]),
    ("BAG_CHOICE", bag_const "BAG_CHOICE", [bagTheory.BAG_CHOICE_DEF]),
    ("BAG_EVERY", bag_const "BAG_EVERY", [bagTheory.BAG_EVERY_THM]),
    ("SET_OF_BAG", bag_const "SET_OF_BAG", [bagTheory.SET_OF_BAG]),
    ("BAG_OF_SET", bag_const "BAG_OF_SET", [bagTheory.BAG_OF_SET])
  ]

  fun bag_rewrites_for t =
    Library.goal_directed_rewrites bag_fact_table t @
    [integerTheory.INT_GE,
     integerTheory.INT_OF_NUM,
     integerTheory.NUM_OF_INT,
     integerTheory.INT_LE,
     integerTheory.INT_OF_NUM_LE,
     integerTheory.INT_OF_NUM_LT,
     integerTheory.INT_OF_NUM_ADD,
     combinTheory.UPDATE_def,
     combinTheory.APPLY_UPDATE_THM,
     (* srw's set-membership conversion, expressed as its checked equation. *)
     boolTheory.IN_DEF,
     boolTheory.FUN_EQ_THM]

  val one_le_count = Susp.delay (fn () =>
    let
      val n = Term.mk_var ("n", numSyntax.num)
      val one = numSyntax.mk_numeral Arbnum.one
    in Tactical.TAC_PROOF
      (([], boolSyntax.mk_eq (numSyntax.mk_leq (one, n),
          numSyntax.mk_less (numSyntax.zero_tm, n))),
       Rewrite.REWRITE_TAC [arithmeticTheory.LESS_EQ, arithmeticTheory.ONE])
    end)

  val count_array_operators =
    [bagTheory.BAG_IN, bagTheory.BAG_INN, bagTheory.BAG_UNION,
     bagTheory.BAG_DIFF, bagTheory.BAG_MERGE, bagTheory.BAG_INTER,
     bagTheory.EMPTY_BAG]

  fun count_array_rewrites () =
    count_array_operators @
    [arithmeticTheory.GREATER_EQ, Susp.force one_le_count,
     Conv.GSYM integerTheory.INT_OF_NUM_LT,
     Conv.GSYM integerTheory.INT_OF_NUM_ADD,
     int_arithTheory.INT_NUM_COND, integerTheory.INT_ADD_LID,
     integerTheory.INT_ADD_RID]

  val count_echo_rewrites = Susp.delay (fn () =>
    let
      val zero_eq_num = Drule.GEN_ALL (Conv.CONV_RULE
        (Conv.BINOP_CONV Conv.SYM_CONV) (Drule.SPEC_ALL integerTheory.NUM_EQ0))
    in
      count_array_operators @ [bagTheory.BAG_INSERT, bagTheory.SUB_BAG_LEQ,
       combinTheory.APPLY_UPDATE_THM, boolTheory.FUN_EQ_THM, boolTheory.LET_THM,
       boolTheory.COND_RAND, boolTheory.COND_RATOR, boolTheory.EQ_SYM_EQ,
       pred_setTheory.SPECIFICATION, pred_setTheory.SUBSET_applied,
       arithmeticTheory.GREATER_EQ, arithmeticTheory.NOT_LESS_EQUAL,
       Susp.force one_le_count,
       Thm.SYM (Drule.SPEC_ALL arithmeticTheory.NOT_ZERO_LT_ZERO),
       integerTheory.INT_OF_NUM_EQ, integerTheory.INT_OF_NUM_LE,
       integerTheory.INT_OF_NUM_LT, integerTheory.INT_OF_NUM_ADD,
       integerTheory.INT_SUB_LT,
       integerTheory.NUM_OF_INT, integerTheory.NUM_EQ0, zero_eq_num] @
      SmtLib_NumericStock.bag_count_rewrites @
      List.map (Rewrite.PURE_REWRITE_RULE [pred_setTheory.SPECIFICATION])
        [pred_setTheory.NOT_IN_EMPTY, pred_setTheory.IN_UNIV,
         pred_setTheory.IN_UNION, pred_setTheory.IN_INTER,
         pred_setTheory.IN_DIFF, pred_setTheory.IN_COMPL,
         pred_setTheory.IN_INSERT, pred_setTheory.IN_DELETE]
    end)

  fun count_echo_conv tm =
    let
      val check_type = SmtReplayArithmetic.new_type_check (fn () => ())
      val limit = SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      val _ =
        case SmtReplayImport.bounded_raw_size_with_type_check
               check_type limit tm of
          SOME _ => ()
        | NONE => SmtResource.raise_limit "count_echo_conv"
            ("bag echo exceeds " ^ Int.toString limit ^ " raw term nodes")
    in
      Conv.QCONV (Conv.EVERY_CONV
        [simpLib.SIMP_CONV intLib.int_ss (Susp.force count_echo_rewrites),
         Conv.DEPTH_CONV Drule.ETA_CONV]) tm
    end

  (* Read each constructor at the supplied index, keeping its operand bags
     as shared terms. The projection uses the same constructors to find
     which reads and insertion keys belong to a bag equation. *)
  fun count_law definition =
    let
      val theorem = Drule.SPEC_ALL definition
      val bag = boolSyntax.lhs (Thm.concl theorem)
      val index = Term.genvar (bagSyntax.base_type bag)
    in Thm.Beta (Thm.AP_THM theorem index) end

  val counts =
    let
      fun operation theorem key operands =
        let
          val applied = boolSyntax.lhs (Thm.concl (Drule.SPEC_ALL theorem))
          val (head, args) = boolSyntax.strip_comb (Term.rator applied)
        in (head, {arity = List.length args, key = key, operands = operands,
                   theorem = theorem}) end
      fun binary definition = operation (count_law definition) NONE [0, 1]
    in
      [binary bagTheory.BAG_UNION, binary bagTheory.BAG_DIFF,
       operation HolSmtTheory.smt_bag_merge_count NONE [0, 1],
       operation HolSmtTheory.smt_bag_inter_count NONE [0, 1],
       operation HolSmtTheory.smt_bag_insert_count (SOME 0) [1],
       operation (count_law bagTheory.EMPTY_BAG_alt) NONE [],
       operation (count_law bagTheory.BAG_FILTER_DEF) NONE [0, 1],
       operation (count_law bagTheory.BAG_OF_SET) NONE [0]]
    end

  fun count_operator head = Option.map #2
    (List.find (fn (operator, _) => Term.same_const head operator) counts)

  fun count_parts bag =
    let val (head, args) = boolSyntax.strip_comb bag in
      case count_operator head of
        SOME {arity, key, operands, ...} =>
          if List.length args = arity then
            SOME (Option.map (fn i => List.nth (args, i)) key,
                  List.map (fn i => List.nth (args, i)) operands)
          else NONE
      | NONE => NONE
    end

  val pointwise = Rewrite.GEN_REWRITE_CONV Lib.I Rewrite.empty_rewrites
    (List.map (#theorem o #2) counts @
     [HolSmtTheory.smt_bag_additive_update_read,
      HolSmtTheory.smt_bag_count_sum_not_less,
      arithmeticTheory.ADD_SUB, arithmeticTheory.ADD_SUB2,
      arithmeticTheory.EQ_ADD_LCANCEL, arithmeticTheory.EQ_ADD_RCANCEL,
      integerTheory.INT_EQ_LADD, integerTheory.INT_EQ_RADD,
      arithmeticTheory.MIN_IDEM, arithmeticTheory.MAX_IDEM,
      HolSmtTheory.smt_min_repeat, HolSmtTheory.smt_max_repeat,
      HolSmtTheory.smt_int_min_repeat, HolSmtTheory.smt_int_max_repeat,
      integerTheory.INT_MIN_NUM, integerTheory.INT_MAX_NUM,
      HolSmtTheory.smt_int_extrema_le, HolSmtTheory.smt_nat_extrema_le,
      Conv.GSYM arithmeticTheory.MIN_DEF, Conv.GSYM arithmeticTheory.MAX_DEF,
      Conv.GSYM integerTheory.INT_MIN, Conv.GSYM integerTheory.INT_MAX,
      arithmeticTheory.MIN_LE, arithmeticTheory.MAX_LE,
      HolSmtTheory.smt_bag_member_count, bagTheory.BAG_INN,
      HolSmtTheory.smt_bag_sub_inter,
      HolSmtTheory.smt_bag_inter_count_left, boolTheory.LET_THM,
      integerTheory.INT_OF_NUM_EQ, integerTheory.INT_OF_NUM_LE,
      integerTheory.INT_OF_NUM_LT, integerTheory.INT_OF_NUM_ADD,
      Conv.GSYM integerTheory.Num_EQ_ABS, integerTheory.NUM_OF_INT,
      Drule.ISPEC intSyntax.Num_tm boolTheory.COND_RAND,
      arithmeticTheory.ADD_CLAUSES,
      integerTheory.INT_ADD_LID, integerTheory.INT_ADD_RID,
      int_arithTheory.INT_NUM_SUB, Conv.GSYM int_arithTheory.INT_NUM_COND] @
     count_guard_rewrites)

  val commutative_counts = List.map (fn (operator, theorem) =>
    (operator, Library.specialised_law theorem))
    [(numSyntax.min_tm, arithmeticTheory.MIN_COMM),
     (numSyntax.max_tm, arithmeticTheory.MAX_COMM),
     (intSyntax.min_tm, HolSmtTheory.smt_int_min_comm),
     (intSyntax.max_tm, HolSmtTheory.smt_int_max_comm)]

  fun count_rules () =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      fun orient t =
        if Term.is_comb (Term.rator t) then
          let
            val (partial, r) = Term.dest_comb t
            val (operator, l) = Term.dest_comb partial
          in
            case List.find (fn (head, _) => Term.same_const head operator)
                   commutative_counts of
              SOME (_, law) =>
                if order (l,r) = GREATER then Library.law_specl law [l,r]
                else raise Conv.UNCHANGED
            | NONE => raise Conv.UNCHANGED
          end
        else raise Conv.UNCHANGED
      fun rewrite t = pointwise t
        handle Conv.UNCHANGED => orient t | Feedback.HOL_ERR _ => orient t
    in
      {rewrite = SOME rewrite,
       parts = count_parts,
       constructor = Option.isSome o count_operator}
    end

  fun reduce target =
    SmtArrayProve.reduce_pointwise (count_rules ()) (fn _ => []) target

  val finite_bag = bag_const "FINITE_BAG"
  val finite_rules = SmtSharedSimp.rules (simpLib.++
    (boolSimps.bool_ss, simpLib.rewrites
      [bagTheory.FINITE_BAG_THM, bagTheory.FINITE_BAG_UNION,
       bagTheory.FINITE_BAG_DIFF, bagTheory.FINITE_BAG_MERGE,
       bagTheory.BAG_INTER_FINITE, bagTheory.FINITE_BAG_FILTER,
       bagTheory.FINITE_BAG_OF_SET, pred_setTheory.FINITE_EMPTY]))

  (* Introduction proceeds from the actual constructor to its finite
     operands. A shared subtree gets one proof in the given context. *)
  val finite_introductions =
    let
      fun intro eq = #2 (Thm.EQ_IMP_RULE (Drule.SPEC_ALL eq))
      val diff = Drule.DISCH_ALL (Drule.SPEC_ALL
        (Drule.UNDISCH (Drule.SPEC_ALL bagTheory.FINITE_BAG_DIFF)))
      fun rule th =
        let
          val final = #2 (boolSyntax.strip_imp_only (Thm.concl th))
          val head = #1 (boolSyntax.strip_comb (Term.rand final))
        in (head, Drule.PART_MATCH (#2 o boolSyntax.strip_imp_only) th) end
    in
      List.map (rule o Drule.SPEC_ALL)
        [bagTheory.FINITE_EMPTY_BAG,
         intro (Thm.CONJUNCT2 bagTheory.FINITE_BAG_THM),
         intro bagTheory.FINITE_BAG_UNION, intro bagTheory.FINITE_BAG_MERGE,
         diff, bagTheory.BAG_INTER_FINITE, bagTheory.FINITE_BAG_FILTER,
         intro bagTheory.FINITE_BAG_OF_SET, bagTheory.BAG_IMAGE_FINITE]
    end

  fun prove_finite target =
    let
      val (vars, body) =
        if boolSyntax.is_forall target then boolSyntax.strip_forall target
        else ([], target)
      val (_, conclusion) = boolSyntax.strip_imp_only body
      val (premises, close) = SmtNonlinearProve.implication_premises body
      val order = SmtSkeletonProve.new_semantic_order ()
      val seen = SmtReplayCanon.new_pointer_table ()
      fun record th facts =
        let val t = Thm.concl th in
          if not (SmtPointerTable.mark seen t) then facts
          else if boolSyntax.is_conj t then
            let val (a, b) = Drule.CONJ_PAIR th
            in record a (record b facts) end
          else Redblackmap.insert (facts, t, th)
        end
      val facts = List.foldl (fn (th, fs) => record th fs)
        (Redblackmap.mkDict order) premises
      val memo = SmtReplayCanon.new_pointer_table ()
      fun is_finite_bag t =
        Term.is_comb t andalso Term.same_const (Term.rator t) finite_bag
      fun prove t =
        case Redblackmap.peek (facts, t) of
          SOME th => SOME th
        | NONE => (SOME (intro t) handle Feedback.HOL_ERR _ => NONE)
      and derive t =
        if is_finite_bag t then
          SmtPointerTable.memo memo (Term.rand t) (fn () => prove t)
        else prove t
      and required t =
        case derive t of SOME th => th
        | NONE => raise ERR "finite" "no finite-bag introduction"
      and intro t =
        if boolSyntax.is_conj t then
          let val (l, r) = boolSyntax.dest_conj t
          in Thm.CONJ (required l) (required r) end
        else if boolSyntax.is_disj t then
          let val (l, r) = boolSyntax.dest_disj t
          in case derive l of SOME th => Thm.DISJ1 th r
             | NONE => Thm.DISJ2 l (required r) end
        else if pred_setSyntax.is_finite t then
          Drule.PART_MATCH Lib.I pred_setTheory.FINITE_EMPTY t
        else if is_finite_bag t then
          let
            val (head, _) = boolSyntax.strip_comb (Term.rand t)
            val (_, instance) = Lib.first (fn (opn, _) =>
              Term.same_const opn head) finite_introductions
            val th = instance t
            val (asms, _) = boolSyntax.strip_imp_only (Thm.concl th)
          in List.foldl (fn (p, theorem) =>
               SmtReplayTermBridge.match_mp theorem (required p)) th asms
          end
        else raise ERR "finite" "no finiteness goal"
    in Thm.GENL vars (close (required conclusion)) end

  (* Read each shared definition once and normalize the arithmetic after
     its operands. The equations remain hypotheses of the checked conversion,
     so the final instantiation still starts from a compact theorem. *)
  fun normalize_definitions definitions =
    let
      fun bind (d, table) =
        Redblackmap.insert (table, boolSyntax.lhs d, Thm.ASSUME d)
      val bindings = List.foldl bind (Redblackmap.mkDict Term.compare)
        definitions
      fun whole visit t =
        if Term.is_var t then
          SOME (Option.map (fn definition =>
            case visit (boolSyntax.rhs (Thm.concl definition)) of
              NONE => definition
            | SOME next => Thm.TRANS definition next)
            (Redblackmap.peek (bindings, t)))
        else if Term.is_abs t then SOME NONE
        else NONE
      fun node _ t =
        (if numSyntax.is_plus t orelse numSyntax.is_mult t then
           SOME (Normalizer.NUM_NORMALIZE_CONV t)
         else if SmtReplayCanon.polynomial t then
           SOME (SmtReplayCanon.polynomial_conv (Term.type_of t) t)
         else NONE)
        handle Conv.UNCHANGED => NONE
    in SmtReplayCanon.shared_rewriter_using SmtReplayTermBridge.exact_left
         {whole = whole, node = node} end

  val expand_extremum = Rewrite.GEN_REWRITE_CONV Lib.I Rewrite.empty_rewrites
    [arithmeticTheory.MIN_DEF, arithmeticTheory.MAX_DEF,
     integerTheory.INT_MIN, integerTheory.INT_MAX]

  fun prove_scalar arith t =
    SmtResource.or_else (fn () => SmtSkeletonProve.propositional_prove t)
      (fn () =>
        let
          fun rewrite term =
            SOME (expand_extremum term)
            handle Conv.UNCHANGED => NONE | Feedback.HOL_ERR _ => NONE
          val expand = SmtReplayCanon.new_shared_rewriter
            SmtReplayTermBridge.exact_left {whole = Lib.K NONE, node = rewrite}
        in
          case expand t of
            NONE => arith t
          | SOME eq =>
              SmtReplayTermBridge.match_eq_mp (Thm.SYM eq)
                (arith (boolSyntax.rhs (Thm.concl eq)))
        end)

  fun prove_obligation arith defs goal =
    let
      val scalar = prove_scalar arith
      fun close theorem =
        List.foldr (fn (d, th) => Thm.DISCH d th) theorem defs
      fun dependent () =
        case normalize_definitions defs goal of
          NONE => scalar (boolSyntax.list_mk_imp (defs, goal))
        | SOME eq =>
            close (SmtReplayTermBridge.match_eq_mp (Thm.SYM eq)
              (scalar (boolSyntax.rhs (Thm.concl eq))))
    in
      if List.null defs then scalar goal
      else SmtResource.or_else (fn () => close (scalar goal)) dependent
    end

  fun prove_projection arith target =
    let
      val (defs, goal, back) =
        SmtArrayProve.pointwise_obligations (count_rules ())
          (fn _ => []) target
        handle Conv.UNCHANGED =>
          raise ERR "reduce" "no pointwise observations"
    in back (prove_obligation arith defs goal) end

  fun prove_counts arith target =
    if not (SmtResource.exists_dag (Term.same_const finite_bag) target) then
      prove_projection arith target
    else
      SmtResource.or_else (fn () => prove_finite target) (fn () =>
        case SmtSharedSimp.normal_form finite_rules [] target of
          NONE => prove_projection arith target
        | SOME theorem =>
            let
              val reduced = boolSyntax.rhs (Thm.concl theorem)
              val proof = if Term.same_const reduced boolSyntax.T
                then boolTheory.TRUTH else prove_projection arith reduced
            in Thm.EQ_MP (Thm.SYM theorem) proof end)

  (* Cardinality and the remaining bag operators keep their theorem
     rewrites; pointwise projection treats their values as opaque. *)
  fun other_bag_operator tm = named "bag"
    ["BAG_CARD", "BAG_CHOICE", "BAG_IMAGE", "BAG_EVERY", "ITBAG",
     "SET_OF_BAG"] tm

  fun prove_other arith target =
    if SmtResource.exists_dag other_bag_operator target then
      let
        val rules = SmtSharedSimp.rules (simpLib.++
          (bossLib.srw_ss (), simpLib.rewrites (bag_rewrites_for target)))
      in
        case SmtSharedSimp.normal_form rules [] target of
          NONE => raise ERR "prove" "no bag theorem rewrite"
        | SOME theorem =>
            let
              val result = boolSyntax.rhs (Thm.concl theorem)
              val proof =
                if Term.same_const result boolSyntax.T then boolTheory.TRUTH
                else SmtResource.or_else (fn () => prove_counts arith result)
                                         (fn () => arith result)
            in Thm.EQ_MP (Thm.SYM theorem) proof end
      end
    else raise ERR "prove" "no other bag operator"

  fun prove arith t = SmtResource.or_else
    (fn () => prove_counts arith t) (fn () => prove_other arith t)

  fun bag_rung arith t = SmtResource.budget_rung (fn () => prove arith t)

  (* Project reads in the conclusion and in hypothesis theorems. Recover
     only the source assumptions used by the projected contextual proof. *)
  fun contextual_counts context t =
    let
      val (normalize, _) =
        SmtArrayProve.read_normalizer (#rewrite (count_rules ()))
      fun project p =
        case normalize p of SOME eq => eq | NONE => Thm.REFL p
      val facts = List.map (fn p =>
        Thm.EQ_MP (project p) (Thm.ASSUME p)) context
      val eq = project t
      val goal = boolSyntax.rhs (Thm.concl eq)
      fun finite p =
        pred_setSyntax.is_finite p orelse
        (Term.is_comb p andalso Term.same_const (Term.rator p) finite_bag)
      val asms = List.map Thm.concl facts
      val order = SmtSkeletonProve.new_semantic_order ()
      fun lookup h =
        Lib.first (fn fact => order (Thm.concl fact, h) = EQUAL) facts
      fun simplify assumptions =
        SmtArrayProve.restore_context_facts facts
          (Tactical.TAC_PROOF ((assumptions, goal),
             bossLib.ASM_SIMP_TAC (bossLib.srw_ss ()) []))
      (* A count can follow from its finiteness guard alone. Prove this
         before looking up an assertion of the same count. *)
      val guards = List.filter finite asms
      fun guarded () =
        if not (List.null guards) andalso SmtResource.exists_dag finite goal
        then simplify guards else raise ERR "prove" "no finite count guard"
      val theorem = SmtResource.or_else guarded (fn () =>
        SmtResource.or_else
          (fn () => SmtReplayTermBridge.align_conclusion goal (lookup goal))
          (fn () => simplify asms))
    in SmtReplayTermBridge.match_eq_mp (Thm.SYM eq) theorem end

  fun bag_contextual_rung_using use_combination arith context t =
    SmtResource.budget_rung (fn () =>
      SmtResource.or_else (fn () => contextual_counts context t) (fn () =>
        let
          fun simplify goal = Tactical.TAC_PROOF (goal,
            bossLib.ASM_SIMP_TAC boolSimps.bool_ss [])
          fun unchanged () =
            let
              val goal = boolSyntax.list_mk_imp (context, t)
              val theorem = SmtResource.or_else
                (fn () => prove_finite goal) (fn () => prove_other arith goal)
            in Drule.LIST_MP (List.map Thm.ASSUME context) theorem end
        in
          SmtArrayProve.contextual_pointwise (count_rules ())
            (simplify, prove_obligation arith, use_combination) context t
          handle Conv.UNCHANGED => use_combination unchanged
        end))

  val bag_contextual_rung =
    bag_contextual_rung_using (fn combine => combine ())
end
