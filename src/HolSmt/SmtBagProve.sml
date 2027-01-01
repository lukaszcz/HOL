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

  fun count_parts_of (head, args) =
    case count_operator head of
      SOME {arity, key, operands, ...} =>
        if List.length args = arity then
          SOME (Option.map (fn i => List.nth (args, i)) key,
                List.map (fn i => List.nth (args, i)) operands)
        else NONE
    | NONE => NONE

  val count_parts = count_parts_of o boolSyntax.strip_comb

  fun is_count_type ty = ty = numSyntax.num orelse ty = intSyntax.int_ty

  fun is_count_carrier tm =
    case Lib.total Type.dom_rng (Term.type_of tm) of
      SOME (_, range) => is_count_type range
    | NONE => false

  (* Constructor operand positions come from the checked pointwise laws.
     Native observations and predicates carry bags as inputs too. *)
  fun carrier_operands tm =
    let val application as (head, args) = boolSyntax.strip_comb tm in
      case count_parts_of application of
        SOME (_, operands) => List.filter is_count_carrier operands
      | NONE =>
          if not (Term.is_const head) then []
          else case (Term.dest_thy_const head, args) of
            ({Thy = "bag", Name = "BAG_INN", ...}, [_, _, bag]) => [bag]
          | ({Thy = "bag", Name, ...}, [a, b]) =>
              if Lib.mem Name ["BAG_IN", "BAG_IMAGE", "BAG_EVERY"] then [b]
              else if Name = "SUB_BAG" then [a, b] else []
          | ({Thy = "bag", Name, ...}, [bag]) =>
              if Lib.mem Name ["FINITE_BAG", "BAG_CARD", "BAG_CHOICE",
                               "SET_OF_BAG"] then [bag] else []
          | _ => []
    end

  fun membership_read tm =
    let val (head, args) = boolSyntax.strip_comb tm in
      case args of
        [index, carrier] =>
          if named "bag" ["BAG_IN"] head
          then SOME (Term.mk_comb (carrier, index)) else NONE
      | [index, _, carrier] =>
          if named "bag" ["BAG_INN"] head
          then SOME (Term.mk_comb (carrier, index)) else NONE
      | _ => NONE
    end

  fun is_native_count_constant tm =
    is_bag_constant tm orelse named "bag" ["FINITE_BAG"] tm

  (* The scan limit steers the isolated-read shortcuts. An incomplete
     scan leaves the full premise-based ladder available. *)
  val unmatched_read_scan_limit = SmtResource.max_skeleton_replay_dag_nodes

  fun unmatched_membership_read premises target =
    let
      exception OtherUse
      val order = SmtSkeletonProve.new_semantic_order ()
      fun register (proof, indices) =
        case membership_read (Thm.concl proof) of
          SOME read =>
            let val (carrier, index) = Term.dest_comb read in
              if Term.is_var carrier then
                Redblackmap.insertWith HOLset.union
                  (indices, carrier, HOLset.singleton order index)
              else raise OtherUse
            end
        | NONE => raise OtherUse
      val indices = List.foldl register (Redblackmap.mkDict order) premises
      val seen = ref NONE
      fun read tm = if Term.is_comb tm then
        Redblackmap.peek (indices, Term.rator tm) else NONE
      fun inspect tm =
        if Term.is_abs tm orelse is_native_count_constant tm orelse
           (Term.is_var tm andalso Redblackmap.inDomain (indices, tm))
        then raise OtherUse
        else
          case read tm of
            SOME provided =>
              if HOLset.member (provided, Term.rand tm) then raise OtherUse
              else
                (case !seen of
                   SOME first => if order (first, tm) = EQUAL then ()
                                 else raise OtherUse
                 | NONE => seen := SOME tm)
          | NONE => ()
      fun children depth tm =
        case read tm of
          SOME _ => [Term.rand tm]
        | NONE => SmtResource.term_children_under (depth > 0) tm
      val limit = unmatched_read_scan_limit
      val size = SmtResource.walk_dag children inspect
        (fn nodes => nodes <= limit) target

      (* A free index used solely by this read cannot be revealed by
         normalizing a bare membership premise from which it is absent. *)
      fun isolated_index selected () =
        let
          val index = Term.rand selected
          val remaining = ref limit
          fun inspect tm =
            if Term.is_abs tm orelse
               (Term.is_var tm andalso order (tm, index) = EQUAL)
            then raise OtherUse else ()
          fun outside_read depth tm =
            case read tm of
              SOME _ => []
            | NONE => SmtResource.term_children_under (depth > 0) tm
          fun check children tm =
            let val nodes = SmtResource.walk_dag children inspect
                  (fn n => n <= !remaining) tm
            in remaining := !remaining - nodes; !remaining >= 0 end
        in
          Term.is_var index andalso check outside_read target andalso
          List.all (fn proof => check (fn _ => SmtResource.term_children)
            (Thm.concl proof)) premises
        end handle OtherUse => false
    in if size <= limit then Option.map isolated_index (!seen) else NONE end
    handle OtherUse => NONE

  fun native_count_node tm =
    is_native_count_constant (#1 (boolSyntax.strip_comb tm))

  val shared_count_rules = Susp.delay (fn () => SmtSharedSimp.rules
    (simpLib.++ (intLib.int_ss,
      simpLib.rewrites (Susp.force count_echo_rewrites))))

  fun new_count_admission () =
    let
      val bindings = SmtReplayCanon.new_pointer_table ()
      val observations = SmtReplayCanon.new_pointer_table ()
      val check = SmtReplayArithmetic.new_type_check (fn () => ())
      fun fits t = Option.isSome
        (SmtReplayImport.bounded_raw_size_with_type_check check
           (SmtResource.scaled SmtResource.max_bv_replay_term_nodes) t)
      fun open_binder t = SmtPointerTable.memo bindings t (fn () =>
        if fits t then SOME (SmtReplayImport.dest_abs_preserving_names t)
        else NONE)
      (* Role discovery may leave a binder opaque. Actual conversion
         still uses open_binder and owns its required Type refusal. *)
      fun peek_binder t = SmtPointerTable.memo observations t (fn () =>
        Option.join (SmtResource.optional_step_metadata open_binder t))
    in (check, fits, open_binder, peek_binder) end

  fun count_aliases order premises =
    let
      fun add (source, theorem, graph) =
        Redblackmap.insertWith (op @) (graph, source, [theorem])
      fun insert (theorem, graph) =
        case Lib.total boolSyntax.dest_eq (Thm.concl theorem) of
          SOME (left, right) =>
            if is_count_carrier left then
              add (right, Thm.SYM theorem, add (left, theorem, graph))
            else graph
        | NONE => graph
      val graph = List.foldl insert (Redblackmap.mkDict order) premises
      fun compare (left, right) =
        case order (Thm.concl left, Thm.concl right) of
          EQUAL => Lib.list_compare order (Thm.hyp left, Thm.hyp right)
        | result => result
      val sorted = Redblackmap.map (fn (_, edges) =>
        Listsort.sort compare edges) graph
    in fn term => Option.getOpt (Redblackmap.peek (sorted, term), []) end

  (* Carrier roles are scope-local syntax. An alias can designate a count
     carrier here without putting an equality into a normalization proof. *)
  fun count_conversion order aliases open_binder peek_binder roots =
    let
      val free_vars = SmtReplayCanon.new_pointer_table ()
      fun body_vars t = SmtPointerTable.memo free_vars t (fn () =>
        SmtReplayImport.free_variables_dag_using
          SmtResource.admit_binder_opening t)
      fun avoids variables tm =
        null variables orelse
        let val free = body_vars tm in
          List.all (fn variable => not (HOLset.member (free, variable))) variables
        end

      fun count_arrays (index, body) =
        let
          fun read tm =
            if Term.is_comb tm andalso Term.aconv index (Term.rand tm)
            then
              let val array = Term.rator tm in
                Option.filter
                  (fn tm => is_count_carrier tm andalso avoids [index] tm) array
              end
            else NONE
          val (head, args) = boolSyntax.strip_comb body
        in
          case args of
            [argument] =>
              if named "integer" ["Num", "int_of_num"] head
              then Option.map (fn a => [a]) (read argument) else NONE
          | [a, b] =>
              if Term.same_const head intSyntax.plus_tm then
                case (read a, read b) of
                  (SOME a, SOME b) => SOME [a, b]
                | _ => NONE
              else NONE
          | _ => NONE
        end

      fun scope inherited permits roots =
        let
          val marked = ref (HOLset.empty order)
          fun mark [] = ()
            | mark (term :: rest) =
                if HOLset.member (!marked, term) then mark rest
                else
                  let
                    val _ = marked := HOLset.add (!marked, term)
                    val peers = List.map (boolSyntax.rhs o Thm.concl)
                      (List.filter permits (aliases term))
                    val parts =
                      if Term.is_abs term then
                        Option.getOpt (Option.join
                          (Option.map count_arrays (peek_binder term)), [])
                      else case Lib.total boolSyntax.dest_cond term of
                        SOME (_, yes, no) => [yes, no]
                      | NONE =>
                          let val (head, args) = boolSyntax.strip_comb term
                          in if named "combin" ["UPDATE"] head andalso
                             List.length args = 3 then [List.last args]
                             else [] end
                  in mark (peers @ parts @ rest) end
          fun scanner bound =
            let
              val seen = SmtReplayCanon.new_pointer_table ()
              fun inspect tm = SmtPointerTable.memo seen tm (fn () =>
                if Term.is_comb tm then
                  (List.app inspect [Term.rator tm, Term.rand tm];
                   if native_count_node tm then
                     mark (List.filter (avoids bound) (carrier_operands tm))
                   else ())
                else if Term.is_abs tm then
                  (case peek_binder tm of
                     SOME (variable, body) => scanner (variable :: bound) body
                   | NONE => ())
                else ())
            in inspect end
          val _ = List.app (scanner []) roots
          val carriers = SmtReplayCanon.new_pointer_table ()
          fun carrier tm = SmtPointerTable.memo carriers tm (fn () =>
            is_count_carrier tm andalso
            (HOLset.member (!marked, tm) orelse inherited tm orelse
             native_count_node tm orelse constructed tm))
          and constructed tm =
            if Term.is_abs tm then
              (case Option.join (Option.map count_arrays (peek_binder tm)) of
                 SOME arrays => List.all carrier arrays
               | NONE => false)
            else
              case Lib.total boolSyntax.dest_cond tm of
                SOME (_, yes, no) => carrier yes andalso carrier no
              | NONE =>
                  let val (head, args) = boolSyntax.strip_comb tm in
                    named "combin" ["UPDATE"] head andalso
                    List.length args = 3 andalso carrier (List.last args)
                  end

          val inner_scopes = SmtReplayCanon.new_pointer_table ()
          fun inner tm = SmtPointerTable.memo inner_scopes tm (fn () =>
            Option.map (fn (variable, body) =>
              let
                fun unshadowed t = avoids [variable] t
                fun permit theorem =
                  permits theorem andalso
                  not (HOLset.member (Thm.hyp_frees theorem, variable))
                  andalso unshadowed (Thm.concl theorem)
                val local_scope = scope
                  (fn t => unshadowed t andalso carrier t) permit [body]
              in (variable, body, local_scope) end) (open_binder tm))

          val observed = SmtReplayCanon.new_pointer_table ()
          fun relevant tm = SmtPointerTable.memo observed tm (fn () =>
            if native_count_node tm orelse carrier tm then true
            else if Term.is_comb tm then
              relevant (Term.rator tm) orelse relevant (Term.rand tm)
            else if Term.is_abs tm then
              Option.isSome (peek_binder tm) andalso
              (case inner tm of
                 SOME (_, body, (has_count, _, _)) => has_count body
               | NONE => false)
            else false)
          val active_nodes = SmtReplayCanon.new_pointer_table ()
          fun active tm = SmtPointerTable.memo active_nodes tm (fn () =>
            native_count_node tm orelse carrier tm orelse
            (Term.is_comb tm andalso
              let val (head, args) = boolSyntax.strip_comb tm in
                (is_count_type (Term.type_of tm) andalso carrier (Term.rator tm))
                orelse
                (Term.is_const head andalso
                 let val {Thy, ...} = Term.dest_thy_const head in
                   (Lib.mem Thy ["integer", "arithmetic", "num", "prim_rec"]
                    orelse boolSyntax.is_cond tm orelse boolSyntax.is_eq tm)
                   andalso List.exists active args
                 end)
              end))
          val rules = Susp.force shared_count_rules
          fun basic tm =
            if boolSyntax.is_eq tm then
              let val (left, right) = boolSyntax.dest_eq tm in
                if order (left, right) = EQUAL then SOME (Drule.EQT_INTRO
                  (SmtReplayTermBridge.nodewise_equality left right))
                else NONE
              end
            else if boolSyntax.is_forall tm orelse boolSyntax.is_exists tm then
              (case open_binder (Term.rand tm) of
                 SOME (_, body) =>
                   if Term.same_const body boolSyntax.T orelse
                      Term.same_const body boolSyntax.F then
                     SOME (Conv.REWR_CONV
                       (if boolSyntax.is_forall tm then boolTheory.FORALL_SIMP
                        else boolTheory.EXISTS_SIMP) tm)
                   else NONE
               | NONE => NONE)
            else NONE
          fun normalize legacy tm =
            case basic tm of
              SOME proof => SOME proof
            | NONE =>
                if legacy then
                  let
                    val theorem = count_echo_conv tm
                    val (left, right) = boolSyntax.dest_eq (Thm.concl theorem)
                  in if order (left, right) = EQUAL then NONE else SOME theorem end
                else SmtSharedSimp.normal_form_where
                  (fn t => Portable.pointer_eq (t, tm) orelse active t orelse
                    Term.is_const t orelse Term.is_var t) rules [] tm
          fun continue legacy source theorem =
            let
              val rhs = boolSyntax.rhs (Thm.concl theorem)
              val further =
                if active source andalso not (active rhs)
                then normalize legacy rhs else basic rhs
            in
              case further of
                SOME equality => Thm.TRANS theorem equality
              | NONE => theorem
            end
          fun beta visit tm =
            let
              val equality = Thm.BETA_CONV tm
              val rhs = boolSyntax.rhs (Thm.concl equality)
            in case visit rhs of
                 SOME result => Thm.TRANS equality result
               | NONE => equality
            end
          fun under legacy _ tm =
            case inner tm of
              SOME (variable, body, (_, normalize, fallback)) =>
                Option.map
                  (SmtReplayTermBridge.exact_left tm o Thm.ABS variable)
                  ((if legacy then fallback else normalize) body)
            | NONE => NONE
          fun conversion legacy =
            SmtReplayCanon.new_shared_rewriter_with_binders
              (under legacy) (continue legacy)
              {whole = fn visit => fn tm =>
                if Term.is_abs tm then NONE
                else if not (relevant tm) then SOME NONE
                else if Term.is_comb tm andalso Term.is_abs (Term.rator tm)
                then SOME (SOME (beta visit tm))
                else NONE,
               node = fn _ => fn tm =>
                 if active tm then normalize legacy tm else NONE}
        in (relevant, conversion false, conversion true) end
      val (relevant, rewrite, fallback) =
        scope (Lib.K false) (Lib.K true) roots
      fun convert rewrite tm =
        case rewrite tm of SOME equality => equality | NONE => Thm.REFL tm
    in (relevant, convert rewrite, convert fallback) end

  (* Compare two checked normal forms. Only mismatched endpoints can use an
     alias proof. Breadth-first traversal chooses the fewest equality edges. *)
  fun count_alias_match order aliases open_binder premises =
    let
      val ERR = ERR "count_alias_match"
      val names = Susp.delay (fn () => List.foldl (fn (proof, free) =>
        HOLset.union (free, HOLset.union (Thm.hyp_frees proof,
          SmtReplayImport.free_variables_dag_using
            SmtResource.admit_binder_opening (Thm.concl proof))))
        Term.empty_tmset premises)
      fun fresh ty =
        let val variable = Term.genvar ty in
          if HOLset.member (Susp.force names, variable) then fresh ty
          else variable
        end
      fun decline () = raise ERR "count observations differ"
      fun path left right =
        if null (aliases left) orelse null (aliases right) then decline ()
        else
          let
            val seen = ref (HOLset.singleton order left)
            fun next proof edge =
              let val endpoint = boolSyntax.rhs (Thm.concl edge) in
                if HOLset.member (!seen, endpoint) then NONE
                else (seen := HOLset.add (!seen, endpoint);
                      SOME (Thm.TRANS proof edge))
              end
            fun search [] [] = decline ()
              | search [] pending = search (List.rev pending) []
              | search (proof :: rest) pending =
                  let val endpoint = boolSyntax.rhs (Thm.concl proof) in
                    if order (endpoint, right) = EQUAL then
                      Thm.TRANS proof
                        (SmtReplayTermBridge.nodewise_equality endpoint right)
                    else search rest
                      (List.revAppend (List.mapPartial (next proof)
                        (aliases endpoint), pending))
                  end
          in search [Thm.REFL left] [] end
      val memo = SmtPointerTable.new
        {hint = fn (a,b) => Word.+ (SmtResource.pointer_code a,
                                   SmtResource.pointer_code b),
         initial = 31, plateau = 4093}
      fun same ((a,b),(c,d)) =
        Portable.pointer_eq (a,c) andalso Portable.pointer_eq (b,d)
      fun visit (left, right) =
        if order (left, right) = EQUAL then
          SmtReplayTermBridge.nodewise_equality left right
        else
          SmtPointerTable.memo_with same memo (left, right) (fn () =>
            path left right handle Feedback.HOL_ERR _ =>
            if Term.is_comb left andalso Term.is_comb right then
              Thm.MK_COMB (visit (Term.rator left, Term.rator right),
                           visit (Term.rand left, Term.rand right))
            else if Term.is_abs left andalso Term.is_abs right then
              let
                val variable =
                  case (open_binder left, open_binder right) of
                    (SOME (a,_), SOME (b,_)) =>
                      if Term.type_of a = Term.type_of b
                      then fresh (Term.type_of a) else decline ()
                  | _ => decline ()
                val l = Drule.ALPHA_CONV variable left
                val r = Drule.ALPHA_CONV variable right
                val lbody = Term.body (boolSyntax.rhs (Thm.concl l))
                val rbody = Term.body (boolSyntax.rhs (Thm.concl r))
              in Thm.TRANS l (Thm.TRANS
                   (Thm.ABS variable (visit (lbody,rbody))) (Thm.SYM r)) end
            else decline ())
    in visit end

  fun is_quantifier tm = boolSyntax.is_forall tm orelse boolSyntax.is_exists tm

  fun count_quantifiers open_binder tm =
    let
      fun prefix term found =
        if is_quantifier term then
          case open_binder (Term.rand term) of
            SOME (v, body) =>
              prefix body ((boolSyntax.is_forall term, v)::found)
          | NONE => (List.rev found, term)
        else (List.rev found, term)
    in prefix tm [] end

  (* Scope keys select candidates only. Their full checked normal forms
     still have to agree. Find quantified expressions through enclosing
     applications without opening unrelated abstractions. *)
  fun count_scopes open_binder root =
    let
      fun kind_order (a, b) = if a = b then EQUAL
                            else if a then GREATER else LESS
      val compare = Lib.list_compare (Lib.pair_compare (kind_order, Type.compare))
      val empty = Redblackmap.mkDict compare
      val scopes = ref empty
      fun inspect tm =
        if is_quantifier tm then
          let val (binders, body) = count_quantifiers open_binder tm in
            if null binders orelse is_quantifier body then ()
            else scopes := Redblackmap.insertWith (op @) (!scopes,
              List.map (fn (kind, v) => (kind, Term.type_of v)) binders,
              [body])
          end
        else ()
      fun children _ tm =
        if is_quantifier tm orelse Term.is_abs tm then []
        else SmtResource.term_children tm
      val _ = SmtResource.walk_dag children inspect (Lib.K true) root
    in !scopes end

  datatype count_observation = Membership of Term.term
                            | Comparison of Term.term | OtherObservation

  fun restore_observation fits [] term = (term, [])
    | restore_observation fits values result =
    let
      (* The experimental kernel checks capture by scanning the inserted
         value. Keep the unadmitted values schematic beneath binders. *)
      val held = ref Term.empty_tmset
      fun check_binder t =
        if Term.is_abs t then
          let
            val _ = if fits t then () else raise Conv.UNCHANGED
            val free = SmtReplayImport.free_variables_dag_using
              (fn _ => ()) t
          in
            List.app (fn {redex, residue} =>
              if not (HOLset.member (!held, redex)) andalso
                 HOLset.member (free, redex) andalso not (fits residue)
              then held := HOLset.add (!held, redex) else ()) values
          end
        else ()
      fun children _ t = if Term.is_abs t then []
                        else SmtResource.term_children t
      val _ = if Thm.kernelid = "expknl" then
          ignore (SmtResource.walk_dag children check_binder (Lib.K true)
            result)
        else ()
      val subst = List.filter (fn {redex, ...} =>
        not (HOLset.member (!held, redex))) values
      val remaining = List.filter (fn {redex, ...} =>
        HOLset.member (!held, redex)) values
    in (Term.subst subst result, remaining) end

  (* Open only the LET's lexical prefix. Large non-atomic arguments
     stay schematic until the observation needs them. *)
  fun schematic_let_observation check held tm =
    let
      val (function, argument) = boolSyntax.dest_let tm
      val values = ref []
      fun literal_branch tm =
        if boolSyntax.is_cond tm then
          let val (test, yes, no) = boolSyntax.dest_cond tm in
            if Term.same_const test boolSyntax.T then SOME yes
            else if Term.same_const test boolSyntax.F then SOME no
            else NONE
          end
        else NONE
      fun raw_allowance () =
        SmtResource.scaled SmtResource.max_bv_replay_term_nodes
      (* The stock raw observer opens closures lazily. Its count-only
         equality can itself classify a large Type, so keep that rare
         optional probe under the existing count clock. *)
      fun admit_stock_raw term =
        let
          fun fits () = Option.isSome
            (SmtReplayImport.bounded_raw_size (raw_allowance ()) term)
        in
          case SmtResource.optional_step_metadata
            (SmtResource.try_within_cpu_time
               SmtResource.max_hypothesis_entailment_time fits) () of
            SOME (SOME true) => ()
          | _ => raise Conv.UNCHANGED
        end
      fun scan_experimental inspect term =
        let
          val maximum = raw_allowance ()
          val visited = ref 0
          fun node () =
            if !visited >= maximum then raise Conv.UNCHANGED
            else visited := !visited + 1
        in
          Term.raw_fold
            {atom = fn _ => fn t => (node (); inspect t),
             bv = fn _ => fn _ => node (),
             comb = fn _ => fn () => fn () => node (),
             abs = fn _ => fn _ => fn () => node ()} 0 term
        end
      fun scan_raw inspect term =
        if Thm.kernelid = "expknl" then scan_experimental inspect term
        else
          (admit_stock_raw term;
           HOLset.app inspect
             (SmtReplayImport.free_variables_dag_using (fn _ => ()) term))
      fun lazy_range range = Option.isSome (SmtResource.optional_step_metadata
        SmtReplayTermBridge.admit_type range)
      fun lazy_beta redex = boolSyntax.rhs (Thm.concl (Thm.Beta (Thm.REFL redex)))
      fun observe_body tm =
        if Thm.kernelid = "expknl" then SOME (Term.dest_abs tm)
        else
          let val (domain, range) = Type.dom_rng (Term.type_of tm) in
            if lazy_range range then
              let val marker = Term.genvar domain in
                SOME (marker, lazy_beta
                  (SmtReplayLeafProof.application tm marker))
              end
            else NONE
          end
      fun strip_literals tm =
        case literal_branch tm of SOME branch => strip_literals branch
        | NONE => tm
      (* The argument of an unused plain LET cannot affect the observation. *)
      fun unused_let tm =
        if not (boolSyntax.is_let tm) then NONE
        else
          let val (operator, _) = boolSyntax.dest_let tm in
            if not (Term.is_abs operator) then NONE
            else
              case observe_body operator of
                NONE => NONE
              | SOME (v, body) =>
                  let
                    exception Used
                    val body = strip_literals body
                    fun inspect t =
                      if Term.is_var t andalso Term.aconv t v then raise Used
                      else ()
                    fun children _ t =
                      if Term.is_abs t then (scan_raw inspect t; [])
                      else SmtResource.term_children t
                  in
                    (ignore (SmtResource.walk_dag children inspect
                       (Lib.K true) body); SOME body)
                    handle Used => NONE | Conv.UNCHANGED => NONE
                  end
          end
      fun experimental_prefix tm =
        case literal_branch tm of
          SOME branch => experimental_prefix branch
        | NONE =>
            if Term.is_abs tm then
              let
                val (v, body) = Term.dest_abs tm
                val projected = experimental_prefix body
              in
                if Portable.pointer_eq (body, projected) then tm
                else Term.mk_abs (v, projected)
              end
            else
              case unused_let tm of
                SOME body => experimental_prefix body
              | NONE => tm
      fun occupied name function =
        let
          exception Found
          fun inspect t =
            if Term.is_var t andalso #1 (Term.dest_var t) = name
            then raise Found else ()
          fun children _ t =
            if Term.is_abs t then (scan_raw inspect t; [])
            else SmtResource.term_children t
          (* Dead literal branches at the lexical head are not observed.
             Once at a read, inspect the complete retained operands. *)
          fun prefix tm =
            case literal_branch tm of
              SOME branch => prefix branch
            | NONE =>
                if Term.is_abs tm then
                  (case observe_body tm of
                     SOME (_, body) => prefix body
                   | NONE => scan_raw inspect tm)
                else
                  case unused_let tm of
                    SOME body => prefix body
                  | NONE => ignore
                      (SmtResource.walk_dag children inspect (Lib.K true) tm)
        in (prefix function; false) handle Found => true end
      fun value_for function domain value =
        let
          fun fresh () =
            let val hole = Term.genvar domain in
              if occupied (#1 (Term.dest_var hole)) function
              then fresh () else hole
            end
        in
          if (Term.is_var value orelse Term.is_const value) andalso
             Portable.pointer_eq (domain, Term.type_of value) then value
          else
            let val hole = fresh () in
              values := {redex = hole, residue = value} :: !values;
              hole
            end
        end
      (* Demand just the spine of a pair. Follow a held alias in the
         environment that owned its value, leaving both components intact. *)
      fun project_component environment value =
        let
          fun pick component =
            case pair_value environment (Term.rand value) of
              SOME pair => project_component environment (component pair)
            | NONE => value
        in
          if pairSyntax.is_fst value then pick #1
          else if pairSyntax.is_snd value then pick #2
          else value
        end
      and pair_value environment value =
        let val value = project_component environment value in
        if pairSyntax.is_pair value then SOME (pairSyntax.dest_pair value)
        else if Term.is_var value then
          let
            fun lookup [] = NONE
              | lookup (batch :: outer) =
                  (case List.find (fn {redex, residue = _} => Term.aconv redex value)
                          batch of
                     SOME {redex = _, residue} => pair_value outer residue
                   | NONE => lookup outer)
          in lookup environment end
        else NONE end
      fun apply function value =
        if Term.is_abs function then
          let
            val function = if Thm.kernelid = "expknl"
                           then experimental_prefix function else function
            val (domain, range) = Type.dom_rng (Term.type_of function)
            val redex = SmtReplayLeafProof.application
              function (value_for function domain
                (project_component (!values :: held) value))
          in
            if Thm.kernelid = "expknl" then
              (scan_experimental (fn _ => ()) function; Term.beta_conv redex)
            else if lazy_range range then lazy_beta redex
            (* Observation syntax needs no equality at the result Type. *)
            else (admit_stock_raw function; Term.beta_conv redex)
          end
        else if Term.is_comb function andalso
                Term.same_const (Term.rator function) pairSyntax.uncurry_tm
        then
          let
            val (left, right) =
              case pair_value (!values :: held) value of
                SOME components => components
              | NONE =>
                  (check (Term.type_of value);
                   (pairSyntax.mk_fst value, pairSyntax.mk_snd value))
          in apply (apply (Term.rand function) left) right end
        else raise Conv.UNCHANGED
      val result = apply function argument
    in (result, !values) end

  fun count_observation check fits open_binder tm =
    let
      val (binders, body) = count_quantifiers open_binder tm
      val atom = if boolSyntax.is_neg body then boolSyntax.dest_neg body
                 else body
      (* Only the observation key is restored after schematic projection.
         Native transport still checks the original source and target. *)
      fun project held tm =
        SmtResource.optional_step_metadata
          (schematic_let_observation check held) tm
        handle Conv.UNCHANGED => NONE
      (* The newest substitutions can refer to values from an outer LET.
         Keep the batches in the order needed to restore an observation. *)
      fun project_lets held tm =
        if boolSyntax.is_let tm then
          case project held tm of
            SOME (result, []) => project_lets held result
          | SOME (result, values) => project_lets (values :: held) result
          | NONE => (tm, held)
        else if boolSyntax.is_cond tm then
          let val (test, yes, no) = boolSyntax.dest_cond tm in
            if Term.same_const test boolSyntax.T then project_lets held yes
            else if Term.same_const test boolSyntax.F then project_lets held no
            else (tm, held)
          end
        else (tm, held)
      val (atom, held) = project_lets [] atom
      val (head, args) = boolSyntax.strip_comb atom
      fun comparison term =
        let
          val term =
            if Term.is_comb term andalso Term.is_abs (Term.rator term)
               andalso Option.isSome (open_binder (Term.rator term))
            then boolSyntax.rhs (Thm.concl (Thm.BETA_CONV term))
            else term
          val selected = Option.getOpt (Lib.total intSyntax.dest_injected term,
                                        term)
        in
          if Term.is_comb selected andalso Term.type_of selected = numSyntax.num
          then Comparison selected else OtherObservation
        end
      fun literal t = numSyntax.is_numeral t orelse intSyntax.is_int_literal t
      val ordering = List.exists (Term.same_const head)
        [numSyntax.less_tm, numSyntax.leq_tm, numSyntax.greater_tm,
         numSyntax.geq_tm, intSyntax.less_tm, intSyntax.leq_tm,
         intSyntax.greater_tm, intSyntax.geq_tm, boolSyntax.equality]
      val observed =
        case membership_read atom of
          SOME read => Membership read
        | NONE =>
            case args of
              [left, right] =>
                if ordering andalso literal left then comparison right
                else if ordering andalso literal right then comparison left
                else OtherObservation
            | _ => OtherObservation
    in (binders, observed, held) end

  fun prove_count_assumption premises target =
    let
      val ERR = ERR "count_assumption_prove"
      val order = SmtSkeletonProve.new_semantic_order ()
      val (check, fits, open_binder, peek_binder) = new_count_admission ()
      val aliases = Susp.delay (fn () => count_aliases order premises)
      val conversion = Susp.delay (fn () => count_conversion order
        (Susp.force aliases) open_binder peek_binder
        (target :: List.map Thm.concl premises))
      fun relevant tm = #1 (Susp.force conversion) tm
      fun convert tm = #2 (Susp.force conversion) tm
      fun fallback tm = #3 (Susp.force conversion) tm
      val alias_match = Susp.delay (fn () =>
        count_alias_match order (Susp.force aliases) open_binder premises)
      val goal = Susp.delay (fn () => convert target)
      val native_goal = Susp.delay (fn () => fallback target)
      val matched_goal = Susp.delay (fn () => count_echo_conv target)
      val target_shape = Susp.delay (fn () =>
        count_observation check fits peek_binder target)
      val target_scopes = Susp.delay (fn () => count_scopes peek_binder target)
      val scope_evidence = SmtReplayCanon.new_pointer_table ()
      fun native body = SmtPointerTable.memo scope_evidence body
        (fn () => has_native_bag_encoding body)
      fun scoped_pair source =
        let
          val targets = Susp.force target_scopes
          fun matches (scope, source_bodies) =
            case Redblackmap.peek (targets, scope) of
              SOME target_bodies => List.exists native source_bodies orelse
                                    List.exists native target_bodies
            | NONE => false
        in
          Redblackmap.numItems targets > 0 andalso
          Redblackmap.existsi matches (count_scopes peek_binder source)
        end
      fun transport bridge equality theorem =
        let val wanted = boolSyntax.rhs (Thm.concl equality)
            val actual = Thm.concl theorem
        in Thm.EQ_MP (Thm.SYM equality)
             (Thm.EQ_MP (bridge (actual, wanted)) theorem) end
      fun exact (actual, wanted) =
        if order (actual, wanted) = EQUAL
        then SmtReplayTermBridge.nodewise_equality actual wanted
        else raise ERR "count observations differ"
      (* If a raw capture check refused, the matching application and
         binder Types still select a candidate. The original size refusal
         is reported by count_echo_conv on that candidate's exact term. *)
      val typed_shape = Susp.delay (fn () =>
        SmtReplayTermBridge.new_term_order_using
          SmtReplayTermBridge.free_variable_order
          (fn types => fn (left, right) =>
            types (Term.type_of left, Term.type_of right)) ())
      val sort_order = Susp.delay SmtReplayTermBridge.new_type_order
      fun eligible (binders, observation, held) =
        let
          val (target_binders, target_observation, target_held) =
            Susp.force target_shape
          fun restore values term =
            let
              fun apply (batch, (current, incomplete)) =
                (case SmtResource.optional_step_metadata
                        (restore_observation fits batch) current of
                   SOME (result, pending) =>
                     (result, incomplete orelse not (null pending))
                 | NONE => (current, true))
                handle Conv.UNCHANGED => (current, true)
            in List.foldl apply (term, false) values end
          fun close scope term =
            boolSyntax.list_mk_abs (List.map (fn (_, v) => v) scope, term)
          fun compare (left, right) =
            Susp.force sort_order (Term.type_of left, Term.type_of right) =
              EQUAL andalso
            let
              val (left, left_pending) = restore held left
              val (right, right_pending) = restore target_held right
              val compare =
                if left_pending orelse right_pending then Susp.force typed_shape
                else order
            in
              compare (close binders left, close target_binders right) = EQUAL
            end
          fun matches (left, right) =
            if null binders then
              compare (Term.rand left, Term.rand right) andalso
              compare (Term.rator left, Term.rator right)
            else compare (left, right)
        in List.map #1 binders = List.map #1 target_binders andalso
          (case (observation, target_observation) of
             (Membership source, Comparison target) => matches (source, target)
           | (Comparison source, Membership target) => matches (source, target)
           | _ => false)
        end
      fun matched source =
        let val normalized = Conv.CONV_RULE count_echo_conv source in
          transport exact (Susp.force matched_goal) normalized
        end
      fun observe source = count_observation check fits peek_binder
        (Thm.concl source)
      (* After a refusal, try the matching LET before opening unrelated
         scopes at the enlarged allowance. Use the same checked conversion. *)
      fun root_let tm = boolSyntax.is_let
        (if boolSyntax.is_neg tm then boolSyntax.dest_neg tm else tm)
      fun retry_let source =
        if (root_let (Thm.concl source) orelse root_let target) andalso
           eligible (observe source)
        then matched source else raise ERR "no matching count LET"
      val direct_native = Susp.delay (fn () => Lib.total
        (Lib.tryfind (transport exact (Susp.force native_goal))) premises)
      fun attempt source shape =
        (transport exact (Susp.force goal) (Conv.CONV_RULE convert source)
         handle Feedback.HOL_ERR _ =>
           (case Susp.force direct_native of
              SOME proof => proof
            | NONE => transport exact (Susp.force native_goal)
                (Conv.CONV_RULE fallback source))
         handle Feedback.HOL_ERR _ =>
           if eligible shape then matched source
           else raise ERR "no matching count observation")
      fun scoped_attempt source =
        if scoped_pair (Thm.concl source) then matched source
        else raise ERR "no matching typed count scope"
      fun transport_alias source =
        transport (Susp.force alias_match) (Susp.force goal)
          (Conv.CONV_RULE convert source)
        handle Feedback.HOL_ERR _ =>
          transport (Susp.force alias_match) (Susp.force native_goal)
            (Conv.CONV_RULE fallback source)
      fun search () =
        let
          val candidates = List.map (fn source =>
            (source, observe source)) premises
          val (direct, others) = List.partition
            (fn (_, (_, Membership _, _)) => true | _ => false) candidates
          val sources = direct @ List.filter
            (fn (source, shape) => relevant (Thm.concl source) orelse
              eligible shape) others
          val attempts =
            List.map (fn (source, shape) => fn () => attempt source shape)
              sources @
            List.map (fn source => fn () => scoped_attempt source) premises @
            List.map (fn (source, _) => fn () => transport_alias source) sources
          val slice = Time.fromReal SmtThreadClock.tick
          fun examine budget work =
            let
              val result =
                case budget of
                  SmtResource.Initial => SmtResource.try_cpu_slice slice work ()
                | SmtResource.Slice time =>
                    SmtResource.try_cpu_slice time work ()
                | SmtResource.Unlimited => SOME (work ())
            in
              case result of
                SOME proof => SmtResource.Chosen proof
              | NONE => SmtResource.Deferred
            end handle Feedback.HOL_ERR _ => SmtResource.Declined
        in
          case SmtResource.search_candidates slice examine (seq.fromList attempts) of
            SOME proof => proof
          | NONE => raise ERR "no matching count premise"
        end
      fun ordinary () =
        (Drule.EQT_ELIM (Susp.force goal)
         handle Feedback.HOL_ERR _ => Drule.EQT_ELIM (Susp.force native_goal))
        handle Feedback.HOL_ERR _ =>
          (Lib.tryfind (transport exact (Susp.force goal)) premises
           handle Feedback.HOL_ERR _ => search ())
    in
      if SmtResource.step_factor () = 1 then ordinary ()
      else
        (Lib.tryfind retry_let premises
         handle Feedback.HOL_ERR _ => ordinary ())
    end

  fun count_assumption_prove premises target =
    SmtResource.with_cpu_time SmtResource.max_hypothesis_entailment_time
      (fn _ => SmtResource.raise_limit "count_assumption_prove"
        "bag count normalization timed out")
      (prove_count_assumption premises) target

  (* The fixed slice steers optional projection back to the full ladder.
     The count assumption rung scales this same initial trial. *)
  val count_trial_time = Time.fromReal (4.0 * SmtThreadClock.tick)

  (* The common step ladder tries the other theories before retrying this
     work. The budget covers role discovery and both endpoint conversions. *)
  fun count_assumption_rung premises target =
    SmtResource.limited_rung count_trial_time
      (count_assumption_prove premises) target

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

  (* A proved instance of the sources and the negated goal rules out a
     checked closure. Keep this bounded and optional: other assignments
     and theory methods retain their usual route when it finds nothing. *)
  fun concrete_membership_countermodel sources target =
    let
      val (head, _) = boolSyntax.strip_comb target
      val _ = named "bag" ["BAG_INN"] head orelse
        raise ERR "countermodel" "outside membership search"
      val small = List.length sources <= 4 andalso
        List.all (fn term => SmtResource.dag_nodes_up_to 257 term <= 256)
          (target :: sources)
      val _ = small orelse
        raise ERR "countermodel" "outside small membership search"
      val formula = boolSyntax.list_mk_conj
        (sources @ [boolSyntax.mk_neg target])
      val variables = HOLset.listItems
        (SmtReplayImport.free_variables_dag formula)
      val bags = List.filter (bagSyntax.is_bag_ty o Term.type_of) variables
      val numbers = List.filter
        (fn variable => Term.type_of variable = numSyntax.num) variables
      val _ = List.length bags <= 4 andalso List.length numbers <= 4
        andalso not (List.null numbers) orelse
        raise ERR "countermodel" "too many witness variables"
      val empty_bags = List.map (fn variable =>
        {redex = variable,
         residue = Term.inst
           [{redex = Type.alpha,
             residue = bagSyntax.base_type variable}]
           bagSyntax.EMPTY_BAG_tm}) bags
      val zeroes = List.map (fn variable =>
        {redex = variable, residue = numSyntax.zero_tm}) numbers
      val trial = Time.fromReal 0.2
      fun witness selected () =
        let
          val replacements =
            {redex = selected, residue = numSyntax.term_of_int 1} ::
            List.filter (fn {redex, ...} => not (Term.aconv redex selected))
              zeroes @ empty_bags
          val instance = Term.subst replacements formula
          val theorem = Tactical.TAC_PROOF (([], instance),
            bossLib.SIMP_TAC (bossLib.srw_ss ())
              [bagTheory.BAG_INN, bagTheory.BAG_UNION,
               bagTheory.EMPTY_BAG])
          val _ = Library.check_oracle_tags "SmtBagProve"
            "concrete membership countermodel" theorem
        in
          HOLset.isEmpty (Thm.hypset theorem) andalso
          Term.aconv (Thm.concl theorem) instance
        end
      fun attempt variable = Option.getOpt (Option.join
        (SmtResource.optional_step_metadata
          (fn () => SmtResource.try_cpu_slice trial
            (witness variable) ()) ()), false)
    in List.exists attempt numbers end
    handle Feedback.HOL_ERR _ => false

end
