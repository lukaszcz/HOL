(* Copyright (c) 2026 The HOL4 contributors. *)

(* Equations, end relations and lexicographic comparisons of sequences.
   Read each concatenation as a list of elements and unknown segments.
   Cancel common components using the laws of the relation. A proof
   refutes the negated goal. [cancel_prove] substitutes solved equations,
   cuts an equation where its leading components have provably equal
   lengths, and asks arithmetic about the lengths.  [split_prove] also
   splits leading components whose lengths are unknown (Nielsen's method)
   and matches the elements of sides with the same segments.  A branch is
   not split if its system of equations and facts about numbers was split
   before on it, up to the names of the new unknowns: a goal that needs
   such a system again is not proved. *)

structure SmtSeqEquations :> SmtSeqEquations =
struct

  open HolKernel

  val ERR = Feedback.mk_HOL_ERR "SmtSeqEquations"

  fun const thy name = Term.prim_mk_const {Thy = thy, Name = name}

  val smtstr_rep_tm = const "smtstring" "smtstr_rep"
  val smtstr_concat_tm = const "smtstring" "smtstr_concat"
  val smtstr_len_tm = const "smtstring" "smtstr_len"
  val smtstr_tm = const "smtstring" "SmtStr"
  val str_inj_tm = const "smtstring" "str_inj"
  val seq_eq_tm = const "smtstringz3" "seq_eq"
  val seq_unit_tm = const "smtstringz3" "seq_unit"
  val seq_nth_i_tm = const "smtstringz3" "seq_nth_i"
  val prefix_tm = const "list" "isPREFIX"
  val suffix_tm = const "rich_list" "IS_SUFFIX"
  val smtstr_prefix_tm = const "smtstring" "smtstr_prefixof"
  val smtstr_suffix_tm = const "smtstring" "smtstr_suffixof"
  val llex_tm = const "list" "LLEX"
  val lex_le_tm = const "HolSmt" "smt_lex_le"
  val smtstr_lt_tm = const "smtstring" "smtstr_lt"
  val smtstr_le_tm = const "smtstring" "smtstr_le"
  val string_lt_tm = const "string" "string_lt"
  val string_le_tm = const "string" "string_le"
  val linear_order_tm = const "relation" "StrongLinearOrder"
  val replace_all_heads =
    [const "HolSmt" "smt_seq_replace_all",
     const "HolSmt" "smt_seq_z3_replace_all",
     const "smtstring" "smtstr_replace_all"]
  val ord_tm = const "string" "ORD"

  val smtstr_ty = #1 (Type.dom_rng (Term.type_of smtstr_rep_tm))

  (* The arguments of [constant] in [term], if it is applied to [arity]. *)
  fun args_of constant arity term =
    let val (head, args) = boolSyntax.strip_comb term in
      if Term.is_const head andalso Term.same_const head constant andalso
         List.length args = arity
      then SOME args else NONE
    end

  (* Like [Term.free_in] and [Term.free_vars], but each shared subterm is
     visited once. *)
  fun occurs part term = SmtResource.exists_dag (Term.aconv part) term

  fun variables_of term =
    let
      val found = ref Term.empty_varset
      fun note t =
        (if Term.is_var t then found := HOLset.add (!found, t) else ();
         false)
    in
      ignore (SmtResource.exists_dag note term); !found
    end

  fun is_list term = Lib.can listSyntax.dest_list_type (Term.type_of term)
  fun is_string term = Term.type_of term = smtstr_ty

  fun is_list_equation term =
    boolSyntax.is_eq term andalso is_list (boolSyntax.lhs term)

  fun is_literal_element term =
    numSyntax.is_numeral term orelse intSyntax.is_int_literal term orelse
    stringSyntax.is_char_literal term orelse
    Term.aconv term boolSyntax.T orelse Term.aconv term boolSyntax.F

  (* a solved element may leave one side of a comparison equal to the
     other, which arithmetic does not decide *)
  fun compares_with_itself equal term =
    Term.is_comb term andalso Term.is_comb (Term.rator term) andalso
    Library.is_number_type (Term.type_of (Term.rand term)) andalso
    equal (Term.rand (Term.rator term), Term.rand term)

  val comparison_refl =
    List.map (fn theorem =>
      let val specialised = Drule.SPEC_ALL theorem in
        if boolSyntax.is_neg (Thm.concl specialised) then
          Drule.EQF_INTRO specialised
        else Drule.EQT_INTRO specialised
      end)
      [prim_recTheory.LESS_REFL, arithmeticTheory.LESS_EQ_REFL,
       integerTheory.INT_LT_REFL, integerTheory.INT_LE_REFL,
       realTheory.REAL_LT_REFL, realTheory.REAL_LE_REFL]

  fun rhs_of theorem = boolSyntax.rhs (Thm.concl theorem)

  fun rewr theorem = Conv.REWR_CONV theorem

  val [append_nil_left, append_cons] = Drule.CONJUNCTS listTheory.APPEND
  val [length_nil, length_cons] = Drule.CONJUNCTS listTheory.LENGTH
  val [append_11_left, append_11_right] =
    Drule.CONJUNCTS listTheory.APPEND_11
  val append_11_length =
    Thm.CONJUNCT1 listTheory.APPEND_11_LENGTH
  (* the cancellation rules with their variables bound, left side first *)
  fun closed theorem =
    List.foldr (Lib.uncurry Thm.GEN) theorem
      (Term.free_vars_lr (boolSyntax.lhs (Thm.concl theorem)))
  val append_eq_append = closed listTheory.APPEND_EQ_APPEND
  val smtstr_rep_11 = closed smtstringTheory.smtstr_rep_11
  val smtstr_rep_concat = closed smtstringTheory.smtstr_rep_concat
  val smtstr_rep_str_inj =
    Drule.GEN_ALL smtstringTheory.smtstr_rep_str_inj
  val smtstr_rep_bound = Drule.GEN_ALL smtstringTheory.smtstr_rep_bound
  val ord_bound = Drule.GEN_ALL smtstringTheory.ORD_unicode_bound
  val every_cons = Thm.CONJUNCT2 listTheory.EVERY_DEF
  val every_nil = Thm.CONJUNCT1 listTheory.EVERY_DEF
  val not_not = Thm.CONJUNCT1 boolTheory.NOT_CLAUSES
  val [not_and, not_or] =
    Drule.CONJUNCTS (Drule.SPEC_ALL boolTheory.DE_MORGAN_THM)
  val cons_not_nil = Drule.EQF_INTRO (Drule.SPEC_ALL listTheory.NOT_CONS_NIL)

  (* The predicate [EVERY] takes in [smtstr_rep]'s bound. *)
  val code_point_predicate =
    let
      val (_, body) =
        boolSyntax.dest_forall (Thm.concl smtstringTheory.smtstr_rep_def)
      val (antecedent, _) = boolSyntax.dest_imp body
    in Term.rand (Term.rator antecedent) end

  val character_limit = numSyntax.term_of_int 196607
  val character_ceiling = Arbnum.fromInt 196608

  val and_clean =
    Conv.TRY_CONV
      (Rewrite.GEN_REWRITE_CONV Lib.I Rewrite.empty_rewrites
         [boolTheory.AND_CLAUSES])

  (* ------------------------------------------------------------------ *)
  (* Components                                                          *)
  (* ------------------------------------------------------------------ *)

  datatype component = Element of Term.term | Segment of Term.term

  fun same_component (Element a, Element b) = Term.aconv a b
    | same_component (Segment a, Segment b) = Term.aconv a b
    | same_component _ = false

  fun same_shared_component order (Element a, Element b) =
        Susp.force order (a, b) = EQUAL
    | same_shared_component order (Segment a, Segment b) =
        Susp.force order (a, b) = EQUAL
    | same_shared_component _ _ = false

  fun common_components equal left right =
    let
      fun collect (xs as x :: xt) (ys as y :: yt) prefix =
            if equal (x, y) then collect xt yt (x :: prefix)
            else (List.rev prefix, xs, ys)
        | collect xs ys prefix = (List.rev prefix, xs, ys)
    in collect left right [] end

  fun list_of element_ty components =
    List.foldr
      (fn (Element e, rest) => listSyntax.mk_cons (e, rest)
        | (Segment s, rest) => listSyntax.mk_append (s, rest))
      (listSyntax.mk_nil element_ty) components

  (* The components of a flattened side, where a trailing segment may stand
     without [++ []]. *)
  fun components term =
    if listSyntax.is_cons term then
      let val (head, tail) = listSyntax.dest_cons term
      in Element head :: components tail end
    else if listSyntax.is_append term then
      let val (first, rest) = listSyntax.dest_append term
      in Segment first :: components rest end
    else if listSyntax.is_nil term then []
    else [Segment term]

  (* Instantiate all the binders together to keep the operands shared.
     Local rules can depend on hypotheses that use the same variable names. *)
  fun specialize terms theorem =
    let
      val variables = #1 (boolSyntax.strip_forall (Thm.concl theorem))
      val opened =
        if HOLset.isEmpty (Thm.hypset theorem) then variables
        else List.map (Term.genvar o Term.type_of) variables
    in
      Thm.INST (ListPair.mapEq (op |->) (opened, terms))
        (Drule.SPECL opened theorem)
    end

  fun at ty terms theorem =
    specialize terms (Thm.INST_TYPE [Type.alpha |-> ty] theorem)

  (* |- t ++ rest = flat, for a flattened [rest]; [opaque] concatenations
     are kept as segments. *)
  fun append_to opaque (t, rest) =
    let val at = at (listSyntax.dest_list_type (Term.type_of t)) in
    if listSyntax.is_nil rest andalso Lib.can listSyntax.dest_list t then
      at [t] listTheory.APPEND_NIL
    else if listSyntax.is_cons t then
      let
        val (head, tail) = listSyntax.dest_cons t
        val below = append_to opaque (tail, rest)
        val step = at [tail, rest, head] append_cons
        val cons = Term.rator (listSyntax.mk_cons (head, tail))
      in Thm.TRANS step (Thm.AP_TERM cons below) end
    else if listSyntax.is_append t andalso not (opaque t) then
      let
        val (a, b) = listSyntax.dest_append t
        val assoc = Thm.SYM (at [a, b, rest] listTheory.APPEND_ASSOC)
        val second = append_to opaque (b, rest)
        val middle = rhs_of second
        val first = append_to opaque (a, middle)
        val into = Thm.AP_TERM
          (Term.rator (listSyntax.mk_append (a, middle))) second
      in Thm.TRANS assoc (Thm.TRANS into first) end
    else if listSyntax.is_nil t then at [rest] append_nil_left
    else Thm.REFL (listSyntax.mk_append (t, rest))
    end

  (* |- t = flat, which ends in [] *)
  fun flatten opaque t =
    let
      val element_ty = listSyntax.dest_list_type (Term.type_of t)
      val nil_tm = listSyntax.mk_nil element_ty
    in
      Thm.TRANS (Thm.SYM (at element_ty [t] listTheory.APPEND_NIL))
        (append_to opaque (t, nil_tm))
    end

  (* Estimated expansion steers repeated concatenations to shared segments
     to avoid flattening copies of the same stored nodes. *)
  val segment_expansion_threshold = 1000
  val segment_work_per_node = 4
  fun shared_segments sides =
    let
      val repeated = ref false
      val seen = SmtReplayCanon.new_pointer_table ()
      val shared = SmtReplayCanon.new_pointer_table ()
      val nodes = ref 0
      val large = 1000000000
      fun add (a, b) = if a >= large - b then large else a + b
      fun size t =
        if listSyntax.is_cons t then
          add (1, size (#2 (listSyntax.dest_cons t)))
        else if listSyntax.is_append t then
          case SmtPointerTable.probe seen t of
            SmtPointerTable.Bound n =>
              ((case SmtPointerTable.probe shared t of
                  SmtPointerTable.Bound () => ()
                | SmtPointerTable.Unbound place =>
                    (SmtPointerTable.settle shared place t ();
                     repeated := true));
               n)
          | SmtPointerTable.Unbound place =>
              let
                val (a, b) = listSyntax.dest_append t
                val n = add (size a, size b)
              in
                nodes := !nodes + 1;
                SmtPointerTable.settle seen place t n;
                n
              end
        else 1
      val total = List.foldl (fn (t, n) => add (n, size t)) 0 sides
    in
      if !repeated andalso
         total > segment_expansion_threshold + segment_work_per_node * !nodes
      then
        SOME (fn t =>
          case SmtPointerTable.probe shared t of
            SmtPointerTable.Bound () => true
          | SmtPointerTable.Unbound _ => false)
      else NONE
    end

  fun opaque_for sides = Option.getOpt (shared_segments sides, fn _ => false)

  (* |- (l = []) <=> conjunction of [x = []] for the segments x, or F *)
  fun nil_conv equation =
    let
      val root = boolSyntax.lhs equation
      val ty = listSyntax.dest_list_type (Term.type_of root)
      val nil_tm = listSyntax.mk_nil ty
      val proofs = Susp.delay SmtReplayCanon.new_pointer_table
      fun prove l =
        if listSyntax.is_append l then
          let val table = Susp.force proofs in
            SmtPointerTable.memo table l (fn () =>
              let
                val (a, b) = listSyntax.dest_append l
                val both = at ty [a, b]
                  (Thm.CONJUNCT2 listTheory.APPEND_eq_NIL)
                val related = Thm.MK_COMB
                  (Thm.AP_TERM boolSyntax.conjunction (prove a), prove b)
                val reduced = Thm.TRANS both related
              in Thm.TRANS reduced (Conv.QCONV and_clean (rhs_of reduced)) end)
          end
        else
          let val t = boolSyntax.mk_eq (l, nil_tm) in
            if listSyntax.is_cons l then rewr cons_not_nil t
            else if listSyntax.is_nil l then Drule.EQT_INTRO (Thm.REFL l)
            else Thm.REFL t
          end
    in prove root end

  (* Drops the [++ []] at the end of a flattened side. *)
  fun end_conv t =
    if listSyntax.is_cons t then Conv.RAND_CONV end_conv t
    else if listSyntax.is_append t then
      let val (left, right) = listSyntax.dest_append t in
        if listSyntax.is_nil right then
          at (listSyntax.dest_list_type (Term.type_of t))
            [left] listTheory.APPEND_NIL
        else Conv.RAND_CONV end_conv t
      end
    else Conv.ALL_CONV t

  fun distinct_literals (Element a, Element b) =
        is_literal_element a andalso is_literal_element b andalso
        not (Term.aconv a b)
    | distinct_literals _ = false

  fun evaluate_distinct t =
    Conv.THENC (Conv.LAND_CONV computeLib.EVAL_CONV, and_clean) t

  (* ------------------------------------------------------------------ *)
  (* Elements with the same segments around them                         *)
  (* ------------------------------------------------------------------ *)

  fun sides th = boolSyntax.dest_eq (Thm.concl th)

  (* Sorted terms without the ones that both lists have. *)
  fun uncommon (a, b) =
    let
      val sort = Listsort.sort Term.compare
      fun merge (x :: xs, y :: ys, l, r) =
            (case Term.compare (x, y) of
               LESS => merge (xs, y :: ys, x :: l, r)
             | GREATER => merge (x :: xs, ys, l, y :: r)
             | EQUAL => merge (xs, ys, l, r))
        | merge (xs, ys, l, r) =
            (List.revAppend (l, xs), List.revAppend (r, ys))
    in
      merge (sort a, sort b, [], [])
    end

  (* The elements left over if both sides have the same segments. *)
  fun leftover (m, n) =
    let
      fun parts side =
        List.foldr
          (fn (Element e, (es, ss)) => (e :: es, ss)
            | (Segment s, (es, ss)) => (es, s :: ss))
          ([], []) side
      val (e1, s1) = parts m
      val (e2, s2) = parts n
    in
      case uncommon (s1, s2) of
        ([], []) => SOME (uncommon (e1, e2))
      | _ => NONE
    end

  (* |- a = b if the equality of the literals decides it *)
  fun literal_equality (a, b) =
    if is_literal_element a andalso is_literal_element b then
      SOME (computeLib.EVAL_CONV (boolSyntax.mk_eq (a, b)))
    else NONE

  (* |- LENGTH (FILTER ($= e) (list of the components)) = n + sum.  An
     element in [other] is assumed to differ from [e]; one of which nothing
     is known counts as a segment of its own, [[h]]. *)
  fun count element_ty other e side =
    let
      val at = at element_ty
      val nil_tm = listSyntax.mk_nil element_ty
      fun parts th = numSyntax.dest_plus (rhs_of th)
      fun segment x (list, th) =
        let val (n, s) = parts th in
          Thm.MP
            (at [e, x, list, n, s] HolSmtTheory.list_count_segment) th
        end
      fun miss different h (list, th) =
        Thm.MP
          (Thm.MP
             (at [e, h, list, rhs_of th] HolSmtTheory.list_count_miss)
             different) th
      fun add (Segment x, (list, th)) =
            (listSyntax.mk_append (x, list), segment x (list, th))
        | add (Element h, (list, th)) =
            let
              val whole = listSyntax.mk_cons (h, list)
              val th =
                if Term.aconv h e then
                  let val (n, s) = parts th in
                    Conv.CONV_RULE
                      (Conv.RAND_CONV
                         (Conv.LAND_CONV reduceLib.SUC_CONV))
                      (Thm.MP
                         (at [e, list, n, s] HolSmtTheory.list_count_hit) th)
                  end
                else
                  case literal_equality (e, h) of
                    SOME different =>
                      miss (Drule.EQF_ELIM different) h (list, th)
                  | NONE =>
                      if List.exists (Term.aconv h) other then
                        miss
                          (Thm.ASSUME
                             (boolSyntax.mk_neg (boolSyntax.mk_eq (e, h))))
                          h (list, th)
                      else
                        let
                          val one = listSyntax.mk_list ([h], element_ty)
                          val apart = Drule.ISPECL [h, list]
                            rich_listTheory.CONS_APPEND
                          val filter_length =
                            Term.rator (boolSyntax.lhs (Thm.concl th))
                          val filter =
                            Term.rator (Term.rand
                              (boolSyntax.lhs (Thm.concl th)))
                        in
                          Thm.TRANS
                            (Thm.AP_TERM filter_length (Thm.AP_TERM filter apart))
                            (segment one (list, th))
                        end
            in (whole, th) end
    in
      #2 (List.foldr add (nil_tm, at [e] HolSmtTheory.list_count_nil) side)
    end

  fun share_relation tm =
    let
      val graph = SmtReplayGraph.new ()
      val scope = SmtReplayGraph.root_scope graph
    in #bridge (SmtReplayGraph.import_uncapped graph scope tm) end

  fun shared_statement goal =
    let
      fun children t =
        if Term.is_comb t then
          let val (operator, operand) = Term.dest_comb t
          in [operator, operand] end
        else []
    in SmtPointerTable.shared_enough 8 children
      {hint = SmtReplayImport.pointer_code 16, same = Portable.pointer_eq}
      [goal]
    end

  fun statement_bridge required goal =
    if required orelse shared_statement goal then SOME (share_relation goal)
    else NONE

  fun share_statement required run goal =
    case statement_bridge required goal of
      SOME bridge => Thm.EQ_MP (Thm.SYM bridge) (run (rhs_of bridge))
    | NONE => run goal

  (* Treat lengths of opaque segments as arithmetic unknowns. *)
  fun prove_lengths asked =
    let
      fun prove asked =
        let
          val found = ref Term.empty_tmset
          val () =
            SmtResource.app_dag (fn t =>
              if listSyntax.is_length t then found := HOLset.add (!found, t)
              else ()) asked
          val names =
            List.map (fn t => (t, Term.genvar numSyntax.num))
              (HOLset.listItems (!found))
          val question =
            Term.subst (List.map (fn (t, v) => t |-> v) names) asked
        in
          Thm.INST (List.map (fn (t, v) => v |-> t) names)
            (SmtArithProve.prove question)
        end
    in share_statement false prove asked end

  (* |- F, for |- l = r between the lists of the components [m] and [n],
     from the number of times [e] stands on each side, assuming that the
     elements in [other] differ from it *)
  fun by_count element_ty other e (m, n) equation =
    let
      val nil_count =
        boolSyntax.lhs
          (Thm.concl (at element_ty [e] HolSmtTheory.list_count_nil))
      val filter = Term.rator (Term.rand nil_count)
      val (l, _) = sides equation
      val length = Term.rator (listSyntax.mk_length l)
      val counted = Thm.AP_TERM length (Thm.AP_TERM filter equation)
      val fact =
        Thm.TRANS (Thm.SYM (count element_ty other e m))
          (Thm.TRANS counted (count element_ty other e n))
      val asked = boolSyntax.mk_imp (Thm.concl fact, boolSyntax.F)
      val answer = prove_lengths asked
    in
      Thm.MP answer fact
    end

  (* The last element of a side apart from the components before it *)
  fun snoc element_ty side =
    case List.last side of
      Element e =>
        listSyntax.mk_append
          (list_of element_ty (List.take (side, List.length side - 1)),
           listSyntax.mk_list ([e], element_ty))
    | Segment _ => raise ERR "snoc" "no last element"

  (* |- (l = r) <=> F, for [equation] between the lists of [m] and [n], if
     both have the same segments and the elements left over on the two
     sides can't be the same ones. *)
  fun different_elements element_ty (m, n) equation =
    case leftover (m, n) of
      NONE => NONE
    | SOME ([], []) => NONE
    | SOME (left, right) =>
        if null left orelse null right orelse
           List.all is_literal_element (left @ right)
        then
          let
            val false_ =
              by_count element_ty [] (List.hd (left @ right)) (m, n)
                (Thm.ASSUME equation)
          in
            SOME (Drule.EQF_INTRO
                    (Thm.NOT_INTRO (Thm.DISCH equation false_)))
          end
        else NONE

  (* |- (l = r) <=> nf, for the components [m] and [n] of two flattened
     sides without a common component at either end. *)
  fun decide opaque element_ty (m, n) =
    let
      val list = list_of element_ty
      val l = list m
      val r = list n
      val equation = boolSyntax.mk_eq (l, r)
      fun swapped () =
        let val swap = at (Term.type_of l) [l, r] boolTheory.EQ_SYM_EQ
        in Thm.TRANS swap (decide opaque element_ty (n, m)) end
      val equality = Term.rator (Term.rator equation)
      fun occurs_in x side =
        List.exists (fn c => same_component (c, Segment x)) side
      (* x = a ++ x ++ b leaves nothing in a and b *)
      fun self x other =
        let
          fun split front (c :: back) =
                if same_component (c, Segment x) then (List.rev front, back)
                else split (c :: front) back
            | split _ [] = raise ERR "decide" "segment not found"
          val (front, back) = split [] other
          val a = list front
          val b = list back
          val grouped = listSyntax.mk_append (a, listSyntax.mk_append (x, b))
          val sides =
            Thm.MK_COMB
              (Thm.AP_TERM equality (Drule.ISPEC x listTheory.APPEND_NIL),
               Thm.SYM (flatten opaque grouped))
          val lemma =
            at element_ty [x, a, b] HolSmtTheory.list_eq_self_middle
          val empty =
            Conv.THENC (Conv.BINOP_CONV nil_conv, and_clean) (rhs_of lemma)
        in Thm.TRANS sides (Thm.TRANS lemma empty) end
      (* The last element apart: |- (l = r) <=> nf by [list_snoc_11] *)
      fun last_apart () =
        let
          fun apart side = flatten opaque (snoc element_ty side)
          val both =
            Thm.MK_COMB
              (Thm.AP_TERM equality (Thm.SYM (apart m)), Thm.SYM (apart n))
        in
          Thm.TRANS both
            (Conv.THENC
               (rewr HolSmtTheory.list_snoc_11,
                Conv.THENC
                  (Conv.RAND_CONV computeLib.EVAL_CONV, and_clean))
               (rhs_of both))
        end
      fun ordered () =
        if Term.compare (l, r) = GREATER then swapped ()
        else Conv.QCONV (Conv.BINOP_CONV end_conv) equation
      fun otherwise () =
        case (m, n) of
          ([Segment x], _) =>
            if occurs_in x n then self x n else ordered ()
        | (_, [Segment y]) =>
            if occurs_in y m then swapped () else ordered ()
        | (first :: _, second :: _) =>
            if distinct_literals (first, second) then
              Conv.THENC
                (rewr listTheory.CONS_11, evaluate_distinct) equation
            else if distinct_literals (List.last m, List.last n) then
              last_apart ()
            else ordered ()
        | _ => ordered ()
    in
      case (m, n) of
        ([], []) => Drule.EQT_INTRO (Thm.REFL l)
      | ([], _) => swapped ()
      | (_, []) => nil_conv equation
      | _ =>
          case different_elements element_ty (m, n) equation of
            SOME theorem => theorem
          | NONE => otherwise ()
    end

  (* |- (lhs = rhs) <=> nf *)
  fun flat_equation opaque (lhs, rhs) =
    let
      val element_ty = listSyntax.dest_list_type (Term.type_of lhs)
      val list = list_of element_ty
      val left = flatten opaque lhs
      val right = flatten opaque rhs
      val equality = Term.rator (Term.rator (boolSyntax.mk_eq (lhs, rhs)))
      val flat = Thm.MK_COMB (Thm.AP_TERM equality left, right)
      val common = common_components same_component
      val (front, m, n) =
        common (components (rhs_of left)) (components (rhs_of right))
      val (back, m', n') = common (List.rev m) (List.rev n)
      val (m, n, back) = (List.rev m', List.rev n', List.rev back)
      val cancelled =
        if null front andalso null back then flat
        else
          let
            val p = list front
            val q = list back
            (* |- p ++ (middle ++ q) = the flattened side *)
            fun side middle =
              let
                val t = listSyntax.mk_append
                  (p, listSyntax.mk_append (list middle, q))
              in flatten opaque t end
            val sides =
              Thm.MK_COMB
                (Thm.AP_TERM equality (Thm.SYM (side m)), Thm.SYM (side n))
            (* |- (p ++ (m ++ q) = p ++ (n ++ q)) <=> (m = n), one end at
               a time, instantiating rather than matching *)
            val rest_m = listSyntax.mk_append (list m, q)
            val rest_n = listSyntax.mk_append (list n, q)
            val at = at element_ty
            val cancel =
              Thm.TRANS (at [p, rest_m, rest_n] append_11_left)
                (at [q, list m, list n] append_11_right)
          in
            Thm.TRANS flat (Thm.TRANS sides cancel)
          end
      val decided = decide opaque element_ty (m, n)
    in
      Thm.TRANS cancelled decided
    end

  fun on_shared_sides sides tm run =
    case shared_segments sides of
      NONE => run tm
    | SOME _ =>
        let val bridge = share_relation tm in
          Option.map (Thm.TRANS bridge) (run (rhs_of bridge))
        end

  fun eq_normal (sides as (lhs, rhs)) =
    case shared_segments [lhs, rhs] of
      NONE => flat_equation (fn _ => false) sides
    | SOME _ =>
        (* The same large segment can have been built in separate DAGs.
           Share it across the equation before comparing or cancelling it. *)
        let
          val bridge = share_relation (boolSyntax.mk_eq sides)
          val (left, right) = boolSyntax.dest_eq (rhs_of bridge)
        in
          Thm.TRANS bridge
            (flat_equation (opaque_for [left, right]) (left, right))
        end

  (* ------------------------------------------------------------------ *)
  (* Reading strings as lists                                            *)
  (* ------------------------------------------------------------------ *)

  (* What a branch of the search knows: [solved] rewrites a term to what it
     was found equal to, [bounds] holds [|- e <= 196607] for elements, and
     [every] the same for all elements of a segment. *)
  type table = (Term.term, Thm.thm) Redblackmap.dict

  datatype element_bound = AssumedBound of Thm.thm | RepBound of Thm.thm

  (* [solved] may mention terms that were solved after it. *)
  type knowledge =
    {solved : table, bounds : (Term.term, element_bound) Redblackmap.dict,
     every : table}

  val empty_table : table = Redblackmap.mkDict Term.compare

  val nothing : knowledge =
    {solved = empty_table, bounds = Redblackmap.mkDict Term.compare,
     every = empty_table}

  fun is_nothing ({solved, bounds, every} : knowledge) =
    Redblackmap.numItems solved = 0 andalso
    Redblackmap.numItems bounds = 0 andalso
    Redblackmap.numItems every = 0

  fun lookup table t = Redblackmap.peek (table, t)

  fun memo table f t =
    case SmtPointerTable.probe table t of
      SmtPointerTable.Bound result => result
    | SmtPointerTable.Unbound place =>
        let val result = f t
        in SmtPointerTable.settle table place t result; result end

  (* |- P h, for the bound [P], from |- h <= 196607, and back *)
  fun to_predicate h bound =
    Thm.EQ_MP
      (Thm.SYM (Thm.BETA_CONV
         (Term.mk_comb (code_point_predicate, h)))) bound

  fun from_predicate theorem =
    Conv.CONV_RULE Thm.BETA_CONV theorem

  (* |- e <= 196607 *)
  fun bound_of (known : knowledge) e =
    case lookup (#bounds known) e of
      SOME (AssumedBound theorem) => SOME theorem
    | SOME (RepBound theorem) => SOME theorem
    | NONE =>
        if numSyntax.is_numeral e then
          Lib.total (fn () => Drule.EQT_ELIM (computeLib.EVAL_CONV
            (numSyntax.mk_leq (e, character_limit)))) ()
        else
          case args_of seq_nth_i_tm 2 e of
            SOME [string, index] =>
              SOME (Drule.ISPECL [string, index]
                      smtstringz3Theory.seq_nth_i_bound)
          | _ =>
              case args_of ord_tm 1 e of
                SOME [c] =>
                  SOME (Drule.ISPEC c ord_bound)
              | _ => NONE

  (* An explicit upper bound on a number to be read as a code point. *)
  fun note_bound (th, known as {solved, bounds, every} : knowledge) =
    let
      val tm = Thm.concl th
      fun save (e, upper, proof) =
        let
          val consequent = numSyntax.mk_leq (upper, character_limit)
          val bounded =
            if Term.aconv upper character_limit then proof
            else Thm.MP
              (specialize [e, upper, character_limit]
                arithmeticTheory.LESS_EQ_TRANS)
              (Thm.CONJ proof
                (Drule.EQT_ELIM (computeLib.EVAL_CONV consequent)))
        in
          {solved = solved, every = every,
           bounds = Redblackmap.insert (bounds, e, AssumedBound bounded)}
        end
    in
      if numSyntax.is_leq tm then
        let val (e, upper) = numSyntax.dest_leq tm in
          if numSyntax.is_numeral upper andalso
             Arbnum.< (numSyntax.dest_numeral upper, character_ceiling)
          then save (e, upper, th) else known
        end
      else if numSyntax.is_less tm then
        let val (e, strict) = numSyntax.dest_less tm in
          if numSyntax.is_numeral strict andalso
             Arbnum.<= (numSyntax.dest_numeral strict, character_ceiling)
             andalso not (Term.aconv strict numSyntax.zero_tm) then
            let
              val expanded =
                Conv.CONV_RULE (Conv.RAND_CONV numLib.num_CONV) th
              val weak = Conv.CONV_RULE
                (rewr arithmeticTheory.LT_SUC_LE) expanded
              val (_, upper) = numSyntax.dest_leq (Thm.concl weak)
            in save (e, upper, weak) end
          else known
        end
      else known
    end

  (* |- EVERY (\c. c <= 196607) l *)
  fun every_of (known : knowledge) root =
    let
      val seen = Susp.delay SmtReplayCanon.new_pointer_table
      fun read l =
        if listSyntax.is_append l then memo (Susp.force seen) prove l
        else prove l
      and prove l =
        case lookup (#every known) l of
          SOME theorem => SOME theorem
        | NONE =>
            if listSyntax.is_nil l then
              SOME (Drule.EQT_ELIM
                      (Drule.ISPEC code_point_predicate every_nil))
            else if listSyntax.is_cons l then
              let val (h, t) = listSyntax.dest_cons l in
                case (bound_of known h, read t) of
                  (SOME first, SOME rest) =>
                    SOME (Thm.EQ_MP
                      (Thm.SYM
                         (at numSyntax.num [code_point_predicate, h, t]
                            every_cons))
                      (Thm.CONJ (to_predicate h first) rest))
                | _ => NONE
              end
            else if listSyntax.is_append l then
              let val (a, b) = listSyntax.dest_append l in
                case (read a, read b) of
                  (SOME first, SOME rest) =>
                    SOME (Thm.EQ_MP
                      (Thm.SYM
                         (at numSyntax.num [code_point_predicate, a, b]
                            listTheory.EVERY_APPEND))
                      (Thm.CONJ first rest))
                | _ => NONE
              end
            else
              case args_of smtstr_rep_tm 1 l of
                SOME [s] =>
                  SOME (Drule.ISPEC s smtstr_rep_bound)
              | _ => NONE
    in read root end

  (* What [|- EVERY P l] says about the parts of [l]. *)
  fun note_every theorem known =
    let
      val seen = Susp.delay SmtReplayCanon.new_pointer_table
      fun note theorem (known : knowledge) =
        let
          val l = Term.rand (Thm.concl theorem)
          val {solved, bounds, every} = known
        in
          if listSyntax.is_nil l then known
          else if listSyntax.is_cons l then
            let
              val (h, t) = listSyntax.dest_cons l
              val (first, rest) = Drule.CONJ_PAIR (Thm.EQ_MP
                (at numSyntax.num [code_point_predicate, h, t] every_cons)
                theorem)
            in
              note rest
                {solved = solved, every = every,
                 bounds = Redblackmap.insert
                   (bounds, h, RepBound (from_predicate first))}
            end
          else if listSyntax.is_append l then
            let val table = Susp.force seen in
              case SmtPointerTable.probe table l of
                SmtPointerTable.Bound () => known
              | SmtPointerTable.Unbound place =>
                  let
                    val (a, b) = listSyntax.dest_append l
                    val (first, rest) = Drule.CONJ_PAIR (Thm.EQ_MP
                      (at numSyntax.num [code_point_predicate, a, b]
                         listTheory.EVERY_APPEND) theorem)
                    val () = SmtPointerTable.settle table place l ()
                  in note rest (note first known) end
            end
          else
            {solved = solved, bounds = bounds,
             every = Redblackmap.insert (every, l, theorem)}
        end
    in note theorem known end

  fun el_conv t =
    let val (index, _) = listSyntax.dest_el t in
      if Arbnum.toInt (numSyntax.dest_numeral index) = 0 then
        Conv.THENC (rewr (Thm.CONJUNCT1 listTheory.EL),
                    rewr listTheory.HD) t
      else
        Conv.THENC
          (Conv.RATOR_CONV (Conv.RAND_CONV numLib.num_CONV),
           Conv.THENC
             (rewr (Thm.CONJUNCT2 listTheory.EL),
              Conv.THENC (Conv.RAND_CONV (rewr listTheory.TL), el_conv))) t
    end

  (* |- index < LENGTH l, for [i] the value of [index], if l starts with
     more than i elements *)
  fun below (index, i) l =
    let
      val (head, tail) = listSyntax.dest_cons l
      val element_ty = Term.type_of head
      val length = at element_ty [head, tail] length_cons
      val rest = listSyntax.mk_length tail
      fun less a = Term.mk_comb (numSyntax.less_tm, a)
    in
      if i = Arbnum.zero then
        let val positive = Thm.SPEC rest prim_recTheory.LESS_0 in
          Thm.EQ_MP (Thm.AP_TERM (less index) (Thm.SYM length)) positive
        end
      else
        let
          val successor = numLib.num_CONV index
          val previous = numSyntax.dest_suc (rhs_of successor)
          val inner = below (previous, Arbnum.less1 i) tail
          val step = Thm.EQ_MP
            (Thm.SYM (Drule.SPECL [previous, rest]
               arithmeticTheory.LESS_MONO_EQ)) inner
        in
          Thm.EQ_MP
            (Thm.MK_COMB
               (Thm.AP_TERM numSyntax.less_tm (Thm.SYM successor),
                Thm.SYM length)) step
        end
    end

  datatype end_relation = Prefix | Suffix

  fun end_relation t =
    case args_of prefix_tm 2 t of
      SOME [short, long] => SOME (Prefix, short, long)
    | _ =>
      case args_of suffix_tm 2 t of
        SOME [long, short] => SOME (Suffix, short, long)
      | _ => NONE

  fun end_existence Prefix = rich_listTheory.IS_PREFIX_APPEND
    | end_existence Suffix = rich_listTheory.IS_SUFFIX_APPEND

  fun relation_congruence r (left, right) =
    Thm.MK_COMB (Thm.AP_TERM r left, right)

  (* Cancel identical components at the selected end. A remaining component
     with an unknown length stays symbolic. *)
  fun normal_end_flat (direction, short, long) =
    let
      val ty = listSyntax.dest_list_type (Term.type_of short)
      val nil_tm = listSyntax.mk_nil ty
      val op_tm = case direction of Prefix => prefix_tm | Suffix => suffix_tm
      val r = Term.inst [Type.alpha |-> ty] op_tm
      fun orient_pair (short, long) =
        case direction of Prefix => (short, long) | Suffix => (long, short)
      fun rel pair =
        let val (a, b) = orient_pair pair in Term.list_mk_comb (r, [a, b]) end
      fun lift pair = relation_congruence r (orient_pair pair)
      val opaque = opaque_for [short, long]
      val flat_s = flatten opaque short
      val flat_l = flatten opaque long
      val flat = lift (flat_s, flat_l)
      fun orient pieces =
        case direction of Prefix => pieces | Suffix => List.rev pieces
      val order = Susp.delay SmtReplayTermBridge.new_term_order
      val (front, xs, ys) = common_components (same_shared_component order)
        (orient (components (rhs_of flat_s)))
        (orient (components (rhs_of flat_l)))
      val (p, x, y) = (list_of ty (orient front),
                       list_of ty (orient xs), list_of ty (orient ys))
      fun join tail =
        case direction of Prefix => listSyntax.mk_append (p, tail)
        | Suffix => listSyntax.mk_append (tail, p)
      val cancelled =
        if null front then flat
        else
          let
            val joined = lift
              (Thm.SYM (flatten opaque (join x)),
               Thm.SYM (flatten opaque (join y)))
            val law =
              case direction of Prefix => rich_listTheory.IS_PREFIX_APPENDS
              | Suffix => HolSmtTheory.smt_list_suffix_appends
          in Thm.TRANS flat (Thm.TRANS joined (at ty [p, x, y] law)) end
      fun decide () =
        if null xs then
          let
            val th = case direction of
              Prefix => at ty [y]
                (Drule.GEN_ALL (Thm.CONJUNCT1 listTheory.isPREFIX_THM))
            | Suffix => Drule.EQT_INTRO (Thm.CONJUNCT1
                (at ty [y] HolSmtTheory.smt_list_suffix_nil))
          in SOME th end
        else if null ys then
          let
            val th = case direction of
              Prefix => Drule.GEN_ALL listTheory.isPREFIX_NILR
            | Suffix => Drule.GEN_ALL (Thm.CONJUNCT2
                          (Drule.SPEC_ALL HolSmtTheory.smt_list_suffix_nil))
          in SOME (at ty [x] th) end
        else
          case (xs, ys) of
            (Element a :: rest_a, Element b :: rest_b) =>
              if not (distinct_literals (Element a, Element b)) then NONE
              else
                let
                  val proof =
                    case direction of
                      Prefix =>
                        rewr (List.last (Drule.CONJUNCTS
                          listTheory.isPREFIX_THM)) (rel (x, y))
                    | Suffix =>
                        let
                          val a' = list_of ty (List.rev rest_a)
                          val b' = list_of ty (List.rev rest_b)
                          fun snoc (tail, h) = flatten opaque
                            (listSyntax.mk_append
                               (tail, listSyntax.mk_cons (h, nil_tm)))
                          val joined = lift
                            (Thm.SYM (snoc (a', a)),
                             Thm.SYM (snoc (b', b)))
                        in
                          Thm.TRANS joined
                            (at ty [a, b, a', b']
                               HolSmtTheory.smt_list_suffix_snoc)
                        end
                  val reduced = Thm.TRANS proof
                    (evaluate_distinct (rhs_of proof))
                in
                  if Term.aconv (rhs_of reduced) boolSyntax.F then SOME reduced
                  else NONE
                end
          | _ => NONE
    in
      case decide () of
        SOME decision => SOME (Thm.TRANS cancelled decision)
      | NONE => if null front then NONE else SOME cancelled
    end

  fun normal_end (direction, short, long) =
    let
      val ty = listSyntax.dest_list_type (Term.type_of short)
      val head = case direction of Prefix => prefix_tm | Suffix => suffix_tm
      val args =
        case direction of Prefix => [short, long] | Suffix => [long, short]
      val term = Term.list_mk_comb (Term.inst [Type.alpha |-> ty] head, args)
    in
      on_shared_sides [short, long] term
        (fn shared => normal_end_flat (valOf (end_relation shared)))
    end

  (* Both weak and strict edges retain the element relation. *)
  fun lex_atom t =
    case args_of llex_tm 3 t of
      SOME [r, x, y] => SOME (true, r, x, y)
    | _ =>
      case args_of lex_le_tm 3 t of
        SOME [r, x, y] => SOME (false, r, x, y)
      | _ => NONE

  fun lex_term (strict, r, x, y) =
    let
      val ty = listSyntax.dest_list_type (Term.type_of x)
      val head = if strict then llex_tm else lex_le_tm
    in Term.list_mk_comb (Term.inst [Type.alpha |-> ty] head, [r, x, y]) end

  val lex_orders =
    [HolSmtTheory.smt_lex_num_order, HolSmtTheory.smt_lex_int_order,
     HolSmtTheory.smt_lex_real_order, HolSmtTheory.smt_lex_char_order,
     HolSmtTheory.smt_lex_word_lo_order, HolSmtTheory.smt_lex_word_lt_order]

  type lex_rules =
    {prefix : Thm.thm * Thm.thm,
     irrefl : Thm.thm, not_strict : Thm.thm, not_weak : Thm.thm,
     antisym : Thm.thm, ss : Thm.thm, sw : Thm.thm,
     ws : Thm.thm, ww : Thm.thm}

  fun lex_rules base : lex_rules =
    let
      val r = Term.rand (Thm.concl base)
      val strong = Thm.CONJUNCT1
        (Conv.CONV_RULE (rewr relationTheory.StrongLinearOrder) base)
      val irrefl =
        Thm.CONJUNCT1 (Conv.CONV_RULE (rewr relationTheory.StrongOrder) strong)
      val prefix = Drule.CONJ_PAIR (Thm.MP
        (Drule.ISPEC r HolSmtTheory.smt_lex_common_prefix) irrefl)
      val order =
        Thm.MP (Drule.ISPEC r HolSmtTheory.smt_lex_order) base
      val [irrefl, not_strict, not_weak, antisym, ss, sw, ws, ww] =
        Drule.CONJUNCTS (Thm.MP
          (Drule.ISPEC r HolSmtTheory.smt_lex_steps) order)
    in
      {prefix = prefix, irrefl = irrefl, not_strict = not_strict,
       not_weak = not_weak, antisym = antisym, ss = ss, sw = sw,
       ws = ws, ww = ww}
    end

  (* A decided head comparison must not evaluate the rest of the lists. *)
  fun literal_order t =
    is_literal_element t orelse wordsSyntax.is_word_literal t orelse
    realSyntax.is_real_literal t

  fun literal_key t =
    is_literal_element t orelse realSyntax.is_real_literal t

  fun singleton_key t =
    if listSyntax.is_cons t then
      let val (head, tail) = listSyntax.dest_cons t
      in literal_key head andalso listSyntax.is_nil tail end
    else false

  fun literal_order_key t =
    let val t = if boolSyntax.is_neg t then boolSyntax.dest_neg t else t in
      if Term.is_comb t andalso Term.is_comb (Term.rator t) andalso
         (listSyntax.is_cons (Term.rand t) orelse
          listSyntax.is_cons (Term.rand (Term.rator t))) then
        case lex_atom t of
          SOME (_, r, a, b) =>
            let
              val (left, right) = (singleton_key a, singleton_key b)
              fun short t = Term.is_var t orelse listSyntax.is_nil t
            in
              Term.is_const r andalso (left orelse right) andalso
              (left orelse short a) andalso (right orelse short b)
            end
        | NONE => false
      else false
    end

  (* Small ground heads and singleton bounds are cheap native keys.
     Separating their shapes avoids filling one DAG memo bucket with
     comparisons of many independently allocated numeric literals. *)
  fun sequence_term_order small =
    let
      val shared = Susp.delay SmtReplayTermBridge.new_term_order
      fun compare (a, b) =
        if Portable.pointer_eq (a, b) then EQUAL
        else if Term.is_var a andalso Term.is_var b then
          (case String.compare (#1 (Term.dest_var a), #1 (Term.dest_var b)) of
             EQUAL => Susp.force shared (a, b)
           | order => order)
        else case (small a, small b) of
          (true, true) => Term.compare (a, b)
        | (true, false) => LESS
        | (false, true) => GREATER
        | _ => Susp.force shared (a, b)
    in compare end

  fun normal_lex_flat one element prefix (strict, r, x, y) =
    let
      val opaque = opaque_for [x, y]
      val (fx, fy) = (flatten opaque x, flatten opaque y)
      val term = lex_term (strict, r, x, y)
      val operator = Term.rator (Term.rator term)
      val flat = relation_congruence operator (fx, fy)
      val order = Susp.delay SmtReplayTermBridge.new_term_order
      val (xs, ys) = (components (rhs_of fx), components (rhs_of fy))
      val same = same_shared_component order
      val (common, xs, ys) =
        if one then
          case (xs, ys) of
            (a :: left, b :: right) =>
              if same (a, b) then ([a], left, right) else ([], xs, ys)
          | _ => ([], xs, ys)
        else common_components same xs ys
      val ty = listSyntax.dest_list_type (Term.type_of x)
      val list = list_of ty
      val (a, b) = (list xs, list ys)
      val reduced =
        if null common then flat
        else
          let
            val p = list common
            fun side z = Thm.SYM (flatten opaque (listSyntax.mk_append (p, z)))
            val joined = relation_congruence operator (side a, side b)
            val law = if strict then #1 prefix else #2 prefix
          in Thm.TRANS flat (Thm.TRANS joined (specialize [p, a, b] law)) end

      fun strict_decision () =
        if null ys then
          SOME (Drule.EQF_INTRO
            (Drule.ISPECL [r, a] HolSmtTheory.smt_lex_nil_right))
        else if null xs then
          let
            val nonempty = rewr (Thm.CONJUNCT1 listTheory.LLEX_def)
              (lex_term (true, r, a, b))
            val empty = nil_conv (boolSyntax.mk_eq (b, a))
            val simplified = Thm.TRANS nonempty
              (Thm.AP_TERM boolSyntax.negation empty)
            val result = rhs_of empty
            val clean =
              if Term.aconv result boolSyntax.T orelse
                 Term.aconv result boolSyntax.F then
                computeLib.EVAL_CONV (rhs_of simplified)
              else Thm.REFL (rhs_of simplified)
          in SOME (Thm.TRANS simplified clean) end
        else
          case (xs, ys) of
            (Element h :: as', Element k :: bs') =>
              if literal_order h andalso literal_order k then
                let
                  val ordered = element (h, k)
                  val head = [r, h, k, list as', list bs']
                in
                  if Term.aconv (rhs_of ordered) boolSyntax.T then
                    SOME (Drule.EQT_INTRO (Thm.MP
                      (at ty head HolSmtTheory.smt_lex_cons_less)
                      (Drule.EQT_ELIM ordered)))
                  else if Term.aconv (rhs_of ordered) boolSyntax.F andalso
                          not (Term.aconv h k) then
                    SOME (Drule.EQF_INTRO (Thm.MP
                      (at ty head HolSmtTheory.smt_lex_cons_greater)
                      (Thm.CONJ (Drule.EQF_ELIM ordered)
                        (Drule.EQF_ELIM
                          (computeLib.EVAL_CONV (boolSyntax.mk_eq (h, k)))))))
                  else NONE
                end
              else NONE
          | _ => NONE
      fun decision () =
        if strict then strict_decision ()
        else if null xs then
          SOME (at ty [r, b] HolSmtTheory.smt_lex_le_nil_left)
        else if null ys then
          SOME (at ty [r, a] HolSmtTheory.smt_lex_le_nil_right)
        else
          Option.map (fn th =>
            let
              val expanded = at ty [r, a, b]
                HolSmtTheory.smt_lex_le_expand
              val disj = Thm.AP_THM (Thm.AP_TERM boolSyntax.disjunction th)
                (boolSyntax.mk_eq (a, b))
            in
              if Term.aconv (rhs_of th) boolSyntax.T then
                Thm.TRANS expanded (Thm.TRANS disj
                  (Conv.QCONV (simpLib.SIMP_CONV boolSimps.bool_ss [])
                    (rhs_of disj)))
              else
                let
                  val eq = eq_normal (a, b)
                  val merged = Thm.TRANS disj
                    (Thm.AP_TERM (Term.rator (rhs_of disj)) eq)
                in Thm.TRANS expanded (Thm.TRANS merged
                  (Conv.QCONV (simpLib.SIMP_CONV boolSimps.bool_ss [])
                    (rhs_of merged))) end
            end) (strict_decision ())
    in
      case if one then NONE else decision () of
        SOME theorem => SOME (Thm.TRANS reduced theorem)
      | NONE =>
          let
            val trim = Conv.QCONV end_conv
            val canonical = Thm.TRANS reduced
              (relation_congruence operator (trim a, trim b))
          in
            if Susp.force order (term, rhs_of canonical) = EQUAL then NONE
            else SOME canonical
          end
    end

  fun normal_lex one element prefix (atom as (_, _, x, y)) =
    on_shared_sides [x, y] (lex_term atom) (fn shared =>
      normal_lex_flat one element prefix (valOf (lex_atom shared)))

  (* Rewrite strings on their list representations, lengths as sums,
     and replace solved terms. Visit each shared subterm once. *)
  fun tidy (known : knowledge) =
    let
      val reps = SmtReplayCanon.new_pointer_table ()
      val order = Susp.delay SmtReplayTermBridge.new_term_order
      fun equal (left, right) =
        if Term.is_comb left andalso Term.is_comb right then
          Susp.force order (left, right) = EQUAL
        else Term.aconv left right
      val lengths = SmtReplayCanon.new_pointer_table ()
      fun join operator (first, second) =
        Thm.MK_COMB (Thm.AP_TERM operator first, second)
      fun operator_of t = Term.rator (Term.rator t)

      (* Only substitute inside solved values. An operator in a value can
         refer back to the solved term indirectly: a head expression
         [seq_nth_i s 0], for example, needs [smtstr_rep s] to evaluate. *)
      val substitute : (Term.term -> Thm.thm option) ref =
        ref (fn _ => NONE)
      val values = ref empty_table

      (* |- t = value, with every solved term replaced *)
      fun solved_value t =
        case lookup (#solved known) t of
          NONE => NONE
        | SOME theorem =>
            case lookup (!values) t of
              SOME value => SOME value
            | NONE =>
                let
                  val value =
                    case (!substitute) (rhs_of theorem) of
                      NONE => theorem
                    | SOME further => Thm.TRANS theorem further
                in
                  values := Redblackmap.insert (!values, t, value);
                  SOME value
                end

      fun rep x = memo reps rep_of x
      and rep_of x =
        let val term = Term.mk_comb (smtstr_rep_tm, x) in
          case solved_value term of
            SOME theorem => theorem
          | NONE =>
              case args_of smtstr_concat_tm 2 x of
                SOME [a, b] =>
                  let
                    val step = specialize [a, b] smtstr_rep_concat
                  in
                    Thm.TRANS step
                      (join (operator_of (rhs_of step)) (rep a, rep b))
                  end
              | _ => rep_value term x
        end
      and rep_value term x =
        case args_of smtstr_tm 1 x of
          SOME [l] =>
            (case every_of known l of
               SOME every =>
                 Thm.MP
                   (specialize [l] smtstringTheory.smtstr_rep_def) every
             | NONE => Thm.REFL term)
        | _ =>
            case args_of str_inj_tm 1 x of
              SOME [s] =>
                if stringSyntax.is_string_literal s then
                  let
                    val step =
                      Drule.ISPEC s smtstr_rep_str_inj
                  in
                    Conv.CONV_RULE (Conv.RAND_CONV computeLib.EVAL_CONV) step
                  end
                else Thm.REFL term
            | _ => Thm.REFL term

      (* |- LENGTH l = sum.  A concatenation that is too large to write out
         as a tree stays in one piece. *)
      fun length top =
        let
          val keep = opaque_for [top]
          fun walk l = memo lengths length_of l
          and length_of l =
            if listSyntax.is_append l andalso not (keep l) then
              let
                val (a, b) = listSyntax.dest_append l
                val element_ty = listSyntax.dest_list_type (Term.type_of l)
                val step = at element_ty [a, b] listTheory.LENGTH_APPEND
              in
                Thm.TRANS step
                  (join (operator_of (rhs_of step)) (walk a, walk b))
              end
            else if listSyntax.is_cons l then
              let
                val (h, t) = listSyntax.dest_cons l
                val step = at (Term.type_of h) [h, t] length_cons
              in
                Thm.TRANS step
                  (Thm.AP_TERM (Term.rator (rhs_of step)) (walk t))
              end
            else if listSyntax.is_nil l then
              rewr length_nil (listSyntax.mk_length l)
            else Thm.REFL (listSyntax.mk_length l)
        in
          walk top
        end

      fun changed theorem =
        if Term.aconv (boolSyntax.lhs (Thm.concl theorem)) (rhs_of theorem)
        then NONE else SOME theorem

      fun string_equation (a, b) =
        let
          val step = Thm.SYM
            (specialize [a, b] smtstr_rep_11)
          val equality = operator_of (rhs_of step)
        in Thm.TRANS step (join equality (rep a, rep b)) end

      fun string_length x =
        let
          val step = specialize [x] smtstringTheory.smtstr_len_def
          val list = rep x
          val sum = Thm.TRANS
            (Thm.AP_TERM (Term.rator (Term.rand (rhs_of step))) list)
            (length (rhs_of list))
        in
          Thm.TRANS step (Thm.AP_TERM (Term.rator (rhs_of step)) sum)
        end

      fun nth (string, index) =
        let
          val list = rep string
          val l = rhs_of list
          val in_l = below (index, numSyntax.dest_numeral index) l
          val in_range = Thm.EQ_MP
            (Thm.AP_TERM (Term.rator (Thm.concl in_l))
               (Thm.AP_TERM (Term.rator (listSyntax.mk_length l))
                  (Thm.SYM list)))
            in_l
          val step = Thm.MP
            (specialize [string, index] smtstringz3Theory.seq_nth_i_def)
            in_range
          val into = Thm.TRANS step
            (Thm.AP_TERM (Term.rator (rhs_of step)) list)
        in
          Thm.TRANS into (el_conv (rhs_of into))
        end

      fun word_value t =
        let
          val e = wordsSyntax.dest_n2w (wordsSyntax.dest_w2n t) |> #1
          val bound = Option.valOf (bound_of known e)
          val theorem = Drule.MATCH_MP
            smtstringz3Theory.char_word18_w2n_n2w bound
        in
          if Term.aconv (boolSyntax.lhs (Thm.concl theorem)) t then theorem
          else raise ERR "word_value" "not a character word"
        end

      fun string_end direction definition s u =
        let
          val step = specialize [s, u] definition
          val r = Term.rator (Term.rator (rhs_of step))
          val pair =
            case direction of Prefix => (rep s, rep u)
            | Suffix => (rep u, rep s)
          val represented = Thm.TRANS step (join r pair)
        in
          case Option.mapPartial normal_end
            (end_relation (rhs_of represented)) of
            SOME theorem => Thm.TRANS represented theorem
          | NONE => represented
        end

      fun string_le a b =
        let
          val step = specialize [a, b] smtstringTheory.smtstr_le_def
          val equality = Thm.SYM (specialize [a, b] smtstr_rep_11)
          val order = specialize [a, b] smtstringTheory.smtstr_lt_def
          val unfolded = Thm.TRANS step (join boolSyntax.disjunction
            (order, equality))
          val lt = #1 (boolSyntax.dest_disj (rhs_of unfolded))
          val (_, r, x, y) = valOf (lex_atom lt)
          val joined = Thm.TRANS unfolded (Thm.SYM
            (at numSyntax.num [r, x, y] HolSmtTheory.smt_lex_le_expand))
          val op_tm = Term.rator (Term.rator (rhs_of joined))
        in Thm.TRANS joined (join op_tm (rep a, rep b)) end

      fun node t =
        case args_of smtstr_lt_tm 2 t of
          SOME [a, b] =>
            SOME (string_end Prefix smtstringTheory.smtstr_lt_def a b)
        | _ =>
        case args_of smtstr_le_tm 2 t of
          SOME [a, b] =>
            SOME (string_le a b)
        | _ =>
        if Option.isSome (args_of string_lt_tm 2 t) then
          SOME (Conv.RATOR_CONV (Conv.RATOR_CONV
            (rewr stringTheory.string_lt_LLEX)) t)
        else if Option.isSome (args_of string_le_tm 2 t) then
          SOME (rewr HolSmtTheory.smt_string_lex_le t)
        else if boolSyntax.is_disj t then
          let
            val (a, b) = boolSyntax.dest_disj t
            fun assemble (less, eq) =
              case lex_atom less of
                SOME (true, r, x, y) =>
                  if boolSyntax.is_eq eq then
                    let
                      val (l, k) = boolSyntax.dest_eq eq
                      val ty = listSyntax.dest_list_type (Term.type_of x)
                      val law = at ty [r, x, y] HolSmtTheory.smt_lex_le_expand
                    in
                      if equal (l, x) andalso equal (k, y) then SOME law
                      else if equal (l, y) andalso equal (k, x) then
                        SOME (Conv.CONV_RULE (Conv.RAND_CONV (Conv.RAND_CONV
                          Conv.SYM_CONV)) law)
                      else NONE
                    end
                  else NONE
              | _ => NONE
          in
            case assemble (a, b) of
              SOME law => SOME (Thm.SYM law)
            | NONE => Option.map (Thm.SYM o Conv.CONV_RULE
                (Conv.RAND_CONV (rewr boolTheory.DISJ_COMM))) (assemble (b, a))
          end
        else
        case end_relation t of
          SOME ends => normal_end ends
        | NONE =>
        case args_of smtstr_prefix_tm 2 t of
          SOME [s, u] => SOME (string_end Prefix
                         smtstringTheory.smtstr_prefixof_def s u)
        | _ =>
        case args_of smtstr_suffix_tm 2 t of
          SOME [s, u] => SOME (string_end Suffix
                         smtstringTheory.smtstr_suffixof_def s u)
        | _ =>
        if boolSyntax.is_eq t then
          let val (a, b) = boolSyntax.dest_eq t in
            if is_string a then SOME (string_equation (a, b))
            else if is_literal_element a andalso is_literal_element b then
              SOME (computeLib.EVAL_CONV t)
            else NONE
          end
        else if compares_with_itself equal t then
          Lib.total (Conv.FIRST_CONV (List.map rewr comparison_refl)) t
        else
          case args_of seq_eq_tm 2 t of
            SOME [a, b] =>
              let
                val step = specialize [a, b] smtstringz3Theory.seq_eq_def
              in SOME (Thm.TRANS step (string_equation (a, b))) end
          | _ =>
          case args_of seq_unit_tm 1 t of
            SOME [c] =>
              SOME (Drule.ISPEC c smtstringz3Theory.seq_unit_def)
          | _ =>
          case args_of smtstr_len_tm 1 t of
            SOME [x] => SOME (string_length x)
          | _ =>
          case args_of smtstr_rep_tm 1 t of
            SOME [x] => changed (rep x)
          | _ =>
          case args_of seq_nth_i_tm 2 t of
            SOME [string, index] => Lib.total nth (string, index)
          | _ =>
          if listSyntax.is_length t then
            changed (length (listSyntax.dest_length t))
          else if listSyntax.is_el t andalso
                  numSyntax.is_numeral (#1 (listSyntax.dest_el t)) then
            Lib.total el_conv t
          else if numSyntax.is_numeral t then NONE
          else if intSyntax.is_Num t andalso
                  intSyntax.is_int_literal (intSyntax.dest_Num t) then
            Lib.total computeLib.EVAL_CONV t
          else if wordsSyntax.is_w2n t then
            if wordsSyntax.is_word_literal (wordsSyntax.dest_w2n t) then
              Lib.total computeLib.EVAL_CONV t
            else Lib.total word_value t
          else NONE

      fun literal_list t =
        listSyntax.is_nil t orelse
        listSyntax.is_cons t andalso
        let val (h, rest) = listSyntax.dest_cons t
        in is_literal_element h andalso literal_list rest end

      (* Under a binder nothing is replaced once something is known: the
         bound variable may have the name of a solved one.  A list of
         literals has nothing to replace, and walking a long one as a
         shared term would cost the square of its length. *)
      fun whole t =
        if Term.is_abs t andalso not (is_nothing known) then SOME NONE
        else
          case solved_value t of
            SOME theorem => SOME (SOME theorem)
          | NONE => if literal_list t then SOME NONE else NONE
      val () = substitute := SmtReplayCanon.rewrite_shared
        {whole = whole, node = fn _ => NONE}
      val rewrite =
        SmtReplayCanon.rewrite_shared {whole = whole, node = node}
    in
      fn t => case rewrite t of SOME theorem => theorem | NONE => Thm.REFL t
    end

  fun normal_conv t =
    let
      val _ =
        boolSyntax.is_eq t andalso
        (is_list (boolSyntax.lhs t) orelse is_string (boolSyntax.lhs t))
        orelse raise ERR "normal_conv" "not an equation between sequences"
      val (lhs, rhs) = boolSyntax.dest_eq t
      fun normalised () =
        let
          val read = tidy nothing t
          val (l, r) = boolSyntax.dest_eq (rhs_of read)
        in
          Thm.TRANS read (eq_normal (l, r))
        end
    in
      if Portable.pointer_eq (lhs, rhs) then Drule.EQT_INTRO (Thm.REFL lhs)
      else normalised ()
    end

  (* ------------------------------------------------------------------ *)
  (* The proofs                                                          *)
  (* ------------------------------------------------------------------ *)

  datatype kind = Equation | Disequation | End | Order | Literal | Pending

  type fact =
    {kind : kind, theorem : Thm.thm, variables : Term.term HOLset.set}

  (* The facts of a branch, whose contradiction is sought.  [facts] has the
     newest first.  [stated] finds the theorem of an equation, disequation
     or literal by its conclusion; a theorem that was rewritten since stays
     there, as it still holds. *)
  type state =
    {known : knowledge,
     stated : (Term.term, Thm.thm) Redblackmap.dict,
     facts : fact list}

  fun start () : state =
    {known = nothing, facts = [],
     stated = Redblackmap.mkDict (sequence_term_order literal_order_key)}

  fun stated ({stated, ...} : state) t = Redblackmap.peek (stated, t)

  fun negate t =
    if boolSyntax.is_neg t then boolSyntax.dest_neg t
    else boolSyntax.mk_neg t

  (* |- F, found while facts are added *)
  exception Closed of Thm.thm
  (* a branch that no rule takes further, and a branch that was split as
     often as this pass of the search allows *)
  exception Open
  exception Cut

  fun contradiction negative positive =
    let
      val target = boolSyntax.dest_neg (Thm.concl negative)
      val source = Thm.concl positive
      val positive =
        if Portable.pointer_eq (source, target) then positive
        else Thm.EQ_MP (SmtReplayTermBridge.nodewise_equality source target)
               positive
    in
      Thm.MP (Thm.NOT_ELIM negative) positive
    end

  fun of_kind kind (st : state) =
    List.foldl (fn (fact, found) =>
      if #kind fact = kind then #theorem fact :: found else found)
      [] (#facts st)

  fun with_facts facts ({known, stated, ...} : state) : state =
    {known = known, stated = stated, facts = facts}

  fun is_atom t =
    not (listSyntax.is_cons t orelse listSyntax.is_nil t orelse
         listSyntax.is_append t)

  (* Decompose facts known together. A proof of one shared conjunct suffices
     for every occurrence of it. *)
  fun conjunctive_facts theorem =
    let
      val seen = Susp.delay SmtReplayCanon.new_pointer_table
      val negated = Susp.delay SmtReplayCanon.new_pointer_table
      fun once seen tm next otherwise =
        let val table = Susp.force seen in
          case SmtPointerTable.probe table tm of
            SmtPointerTable.Bound () => otherwise ()
          | SmtPointerTable.Unbound place =>
              (SmtPointerTable.settle table place tm (); next ())
        end
      fun collect [] facts = List.rev facts
        | collect (th :: rest) facts =
            let
              val tm = Thm.concl th
              fun skip () = collect rest facts
            in
              if boolSyntax.is_conj tm then
                once seen tm (fn () =>
                  collect (Thm.CONJUNCT1 th :: Thm.CONJUNCT2 th :: rest) facts)
                  skip
              else if boolSyntax.is_neg tm then
                let
                  val body = boolSyntax.dest_neg tm
                  fun next theorem = once negated body (fn () =>
                    collect (Conv.CONV_RULE (rewr theorem) th :: rest) facts)
                    skip
                in
                  if boolSyntax.is_imp_only body then next boolTheory.NOT_IMP
                  else if boolSyntax.is_disj body then next not_or
                  else if boolSyntax.is_neg body then next not_not
                  else collect rest (th :: facts)
                end
              else collect rest (th :: facts)
            end
    in collect [theorem] [] end

  fun check_complement st theorem =
    let val c = Thm.concl theorem in
      case stated st (negate c) of
        NONE => ()
      | SOME other => raise Closed
          (if boolSyntax.is_neg c then contradiction theorem other
           else contradiction other theorem)
    end

  fun reflexivity (left, right) =
    if Portable.pointer_eq (left, right) then SOME (Thm.REFL left)
    else if Term.is_comb left andalso Term.is_comb right orelse
            Term.is_abs left andalso Term.is_abs right then
      Lib.total (SmtReplayTermBridge.nodewise_equality left) right
    else if Term.aconv left right then SOME (Thm.REFL left)
    else NONE

  fun add (st : state) theorem =
    (* the parts of a conjunction first: rewriting the whole of a long one
       at every level would be quadratic *)
    if boolSyntax.is_conj (Thm.concl theorem) then
      add_conjuncts st theorem
    else
    let
      val conclusion = Thm.concl theorem
      val conversion =
        SmtReplayTermBridge.exact_left conclusion (tidy (#known st) conclusion)
      val th = Thm.EQ_MP conversion theorem
      val c = Thm.concl th
      val () = check_complement st th

      (* Earlier checks also cover facts kept with this exact conclusion. *)
      fun keep kind theorem =
        let
          val conclusion = Thm.concl theorem
          val () =
            if Portable.pointer_eq (c, conclusion) then ()
            else check_complement st theorem
          val fact = {kind = kind, theorem = theorem,
                      variables = variables_of conclusion}
          val stated = Redblackmap.insert (#stated st, conclusion, theorem)
        in
          {known = #known st, stated = stated, facts = fact :: #facts st}
        end
    in
      if Term.aconv c boolSyntax.F then raise Closed th
      else if Term.aconv c boolSyntax.T then st
      else if boolSyntax.is_conj c then
        add_conjuncts st th
      else if Option.isSome
        (lex_atom (if boolSyntax.is_neg c then boolSyntax.dest_neg c else c))
      then keep Order th
      else if boolSyntax.is_neg c then add_negation st keep th
      else if boolSyntax.is_disj c orelse boolSyntax.is_imp_only c orelse
              boolSyntax.is_cond c then keep Pending th
      else if boolSyntax.is_eq c then
        let val (a, b) = boolSyntax.dest_eq c in
          if is_list a then add_equation st keep th
          else if Option.isSome (reflexivity (a, b)) then st
          else if Term.type_of a = Type.bool then keep Pending th
          else if Term.is_var a andalso not (occurs a b) then
            solve st a th
          else if Term.is_var b andalso not (occurs b a) then
            solve st b (Thm.SYM th)
          else keep Literal th
        end
      else if Option.isSome (end_relation c) then keep End th
      else keep Literal th
    end

  and add_conjuncts st th =
    List.foldl (fn (fact, st) => add st fact) st (conjunctive_facts th)

  (* A disequation between lists is kept in normal form. *)
  and add_negation st keep th =
    let
      val body = boolSyntax.dest_neg (Thm.concl th)
      fun continue rule = add st (Conv.CONV_RULE rule th)
    in
      if Term.aconv body boolSyntax.T then
        raise Closed (contradiction th boolTheory.TRUTH)
      else if Term.aconv body boolSyntax.F then st
      else if boolSyntax.is_neg body orelse boolSyntax.is_disj body orelse
              boolSyntax.is_imp_only body then add_conjuncts st th
      else if boolSyntax.is_conj body then keep Pending th
      else if is_list_equation body then
        let
          val (a, b) = boolSyntax.dest_eq body
          val normal = eq_normal (a, b)
          val nf = rhs_of normal
          fun both_cons () =
            listSyntax.is_cons a andalso listSyntax.is_cons b
        in
          if Term.aconv nf boolSyntax.T then
            raise Closed (contradiction th
              (Thm.EQ_MP (Thm.SYM normal) boolTheory.TRUTH))
          else if Term.aconv nf boolSyntax.F then st
          else if not (Option.isSome (reflexivity (nf, body))) then
            add st
              (Thm.EQ_MP (Thm.AP_TERM boolSyntax.negation normal) th)
          else if both_cons () then
            continue (Conv.RAND_CONV (rewr listTheory.CONS_11))
          else keep Disequation th
        end
      else if boolSyntax.is_eq body then
        let val (a, b) = boolSyntax.dest_eq body in
          case reflexivity (a, b) of
            SOME positive => raise Closed (contradiction th positive)
          | NONE => if Term.type_of a = Type.bool then keep Pending th
                    else keep Literal th
        end
      else if boolSyntax.is_cond body then keep Pending th
      else keep Literal th
    end

  and add_equation st keep th =
    let
      val (l, r) = boolSyntax.dest_eq (Thm.concl th)
      val normal = eq_normal (l, r)
      val reduced = Thm.EQ_MP normal th
      val c = Thm.concl reduced
    in
      if not (is_list_equation c) then add st reduced
      else
        let val (a, b) = boolSyntax.dest_eq c in
          if is_atom a andalso not (occurs a b) then
            solve st a reduced
          else if is_atom b andalso not (occurs b a) then
            solve st b (Thm.SYM reduced)
          else
            case (components a, components b) of
              (Element _ :: _, Element _ :: _) =>
                add st (Conv.CONV_RULE (rewr listTheory.CONS_11) reduced)
            | (m, n) =>
                case (List.last m, List.last n) of
                  (Element _, Element _) => add_last st reduced (m, n)
                | _ => keep Equation reduced
        end
    end

  (* Both sides end in an element: the elements and the rest are equal. *)
  and add_last st th (m, n) =
    let
      val (l, r) = boolSyntax.dest_eq (Thm.concl th)
      val element_ty = listSyntax.dest_list_type (Term.type_of l)
      fun apart (side, components) =
        let val keep = opaque_for [side] in
          Thm.TRANS (flatten keep side)
            (Thm.SYM (flatten keep (snoc element_ty components)))
        end
      val equality = Term.rator (Term.rator (Thm.concl th))
      val both = Thm.EQ_MP
        (Thm.MK_COMB (Thm.AP_TERM equality (apart (l, m)), apart (r, n))) th
    in
      add st (Conv.CONV_RULE (rewr HolSmtTheory.list_snoc_11) both)
    end

  (* [th] is |- v = e with v not in e: replace v.  The facts that mention
     the variables of v are read again. *)
  and solve (st : state) v th =
    let
      val {solved, bounds, every} = #known st
      val known =
        {solved = Redblackmap.insert (solved, v, th), bounds = bounds,
         every = every}
      val known =
        case every_of (#known st) v of
          SOME theorem =>
            note_every
              (Thm.EQ_MP (Thm.AP_TERM (Term.rator (Thm.concl theorem)) th)
                 theorem) known
        | NONE => known
      val variables = variables_of v
      fun affected (fact : fact) =
        HOLset.isEmpty variables orelse
        Option.isSome
          (HOLset.find (fn x => HOLset.member (#variables fact, x))
             variables)
      val (again, others) = List.partition affected (#facts st)
    in
      List.foldr (fn (fact, st) => add st (#theorem fact))
        {known = known, stated = #stated st, facts = others} again
    end

  fun extend_facts ({known, stated, facts} : state) incoming continue =
    let
      val known = List.foldl note_bound known incoming
      val st = {known = known, stated = stated, facts = facts}
    in
      continue (List.foldl (fn (th, st) => add st th) st incoming)
    end handle Closed theorem => theorem

  fun extend st fact continue = extend_facts st
    (conjunctive_facts fact) continue

  fun uses assumption theorem =
    List.exists (Term.aconv assumption) (Thm.hyp theorem)

  (* Runs [continue] on the witness of an existential theorem. *)
  fun choose existential continue =
    let
      val (v, body) = boolSyntax.dest_exists (Thm.concl existential)
      val witness = Term.genvar (Term.type_of v)
      val assumption = Term.subst [v |-> witness] body
      val theorem = continue (Thm.ASSUME assumption)
    in
      if uses assumption theorem then
        Thm.CHOOSE (witness, existential) theorem
      else theorem
    end

  (* The second case is left out if the first proof does not need its own. *)
  fun cases disjunction first second =
    let
      val (p, q) = boolSyntax.dest_disj (Thm.concl disjunction)
      val left = first (Thm.ASSUME p)
    in
      if uses p left then
        Thm.DISJ_CASES disjunction left (second (Thm.ASSUME q))
      else left
    end

  fun components_of th =
    let val (l, r) = sides th in (components l, components r) end

  (* ---- Questions to arithmetic ------------------------------------- *)

  fun has_number t =
    SmtResource.exists_dag (Library.is_number_type o Term.type_of) t

  (* |- LENGTH a = LENGTH b, as sums *)
  fun lengths_of (st : state) th =
    let
      val (l, _) = sides th
      val length = Term.rator (listSyntax.mk_length l)
    in
      Thm.EQ_MP
        (tidy (#known st) (Thm.concl (Thm.AP_TERM length th)))
        (Thm.AP_TERM length th)
    end

  (* ~(LENGTH a = 0) for a disequation ~(a = []) *)
  fun nonzero_length th =
    let
      val (a, b) =
        boolSyntax.dest_eq (boolSyntax.dest_neg (Thm.concl th))
      fun from (x, not_nil) =
        SOME (Thm.EQ_MP
          (Thm.AP_TERM boolSyntax.negation
             (Thm.SYM (Drule.ISPEC x listTheory.LENGTH_NIL))) not_nil)
    in
      if listSyntax.is_nil b then from (a, th)
      else if listSyntax.is_nil a then from (b, Drule.NOT_EQ_SYM th)
      else NONE
    end

  (* The groups of [items] that share variables, directly or through other
     items. *)
  fun connected (variables : 'a -> Term.term HOLset.set) (items : 'a list) =
    let
      val items = Vector.fromList items
      val seen = Array.array (Vector.length items, false)
      val holders =
        Vector.foldli (fn (i, item, map) =>
          HOLset.foldl (fn (v, map) =>
            Redblackmap.update (map, v, fn found =>
              i :: Option.getOpt (found, []))) map (variables item))
          (Redblackmap.mkDict Term.compare) items
      fun visit ([], _, group) = List.rev group
        | visit (i :: rest, map, group) =
            if Array.sub (seen, i) then visit (rest, map, group)
            else
              let
                val item = Vector.sub (items, i)
                val () = Array.update (seen, i, true)
                val (rest, map) =
                  HOLset.foldl (fn (v, (rest, map)) =>
                    case Redblackmap.peek (map, v) of
                      NONE => (rest, map)
                    | SOME others =>
                        (others @ rest, #1 (Redblackmap.remove (map, v))))
                    (rest, map) (variables item)
              in visit (rest, map, item :: group) end
    in
      List.rev (Vector.foldli (fn (i, _, groups) =>
        if Array.sub (seen, i) then groups
        else visit ([i], holders, []) :: groups) [] items)
    end

  (* Equal element counts give an all-zero solution. A side whose segments
     occur only there can meet any other side with at least as many elements. *)
  fun balanced equations =
    let
      fun segments side =
        List.mapPartial (fn Segment s => SOME s | Element _ => NONE) side
      fun elements side = List.length side - List.length (segments side)
      fun count ((l, r), map) =
        List.foldl (fn (s, map) =>
          Redblackmap.update (map, s, fn n => Option.getOpt (n, 0) + 1))
          map (segments l @ segments r)
      fun round equations =
        (* Equal offsets leave zero as a common length for every segment. *)
        if List.all (fn (l, r) => elements l = elements r) equations then true
        else
          let
            val occurrences =
              List.foldl count (Redblackmap.mkDict Term.compare) equations
            fun own s = Redblackmap.peek (occurrences, s) = SOME 1
            fun meets (side, other) =
              not (null (segments side)) andalso
              List.all own (segments side) andalso
              elements side <= elements other
            val rest =
              List.filter (fn (l, r) => not (meets (l, r) orelse meets (r, l)))
                equations
          in
            List.length rest < List.length equations andalso round rest
          end
    in
      round equations
    end

  (* A fact that arithmetic can read.  An [anchor] says something by itself
     about a length or a number. *)
  type numeric_fact =
    {variables : Term.term HOLset.set, anchor : bool,
     equation : (component list * component list) option,
     provide : unit -> Thm.thm}

  fun numeric_facts (st : state) =
    List.mapPartial (fn {kind, theorem, variables} : fact =>
      let
        fun fact anchor equation provide =
          SOME {variables = variables, anchor = anchor,
                equation = equation, provide = provide} :
          numeric_fact option
      in
        case kind of
          Equation =>
            fact false (SOME (components_of theorem))
              (fn () => lengths_of st theorem)
        | Disequation =>
            Option.mapPartial (fn nonzero => fact true NONE (fn () => nonzero))
              (nonzero_length theorem)
        | Literal =>
            if has_number (Thm.concl theorem) then
              fact true NONE (fn () => theorem)
            else NONE
        | End => NONE
        | Order => NONE
        | Pending => NONE
      end) (List.rev (#facts st))

  (* |- goal, from [facts] and the bounds of the elements that they
     mention.  [refused] holds the questions that arithmetic declined. *)
  fun ask refused (st : state) (facts : numeric_fact list) goal =
    let
      val variables =
        List.foldl (fn (fact, found) =>
          HOLset.union (found, #variables fact)) (variables_of goal) facts
      val bounds =
        (* Explicit bounds are already among the numeric premises. *)
        Redblackmap.foldl (fn (e, bound, found) =>
          case bound of
            AssumedBound _ => found
          | RepBound theorem =>
              let val mentioned = variables_of e in
                if not (HOLset.isEmpty mentioned) andalso
                   HOLset.isSubset (mentioned, variables)
                then theorem :: found else found
              end) [] (#bounds (#known st))
      val facts = List.map (fn fact => #provide fact ()) facts @ bounds
      val asked =
        boolSyntax.list_mk_imp (List.map Thm.concl facts, goal)
    in
      if HOLset.member (!refused, asked) then NONE
      else
        let
          val instance = prove_lengths asked
        in
          SOME (List.foldl (fn (fact, th) => Thm.MP th fact) instance facts)
        end
        handle Feedback.HOL_ERR _ =>
          (refused := HOLset.add (!refused, asked); NONE)
    end

  (* The facts that arithmetic can read, in groups that share variables, with
     the variables of each group.  Computed once for a state, when first
     asked for. *)
  type numeric_groups =
    (Term.term HOLset.set * numeric_fact list) list Susp.susp

  fun numeric_groups (st : state) : numeric_groups =
    Susp.delay (fn () =>
      List.map (fn facts : numeric_fact list =>
        (List.foldl (fn (fact, found) =>
           HOLset.union (found, #variables fact)) Term.empty_varset facts,
         facts))
        (connected #variables (numeric_facts st)))

  (* |- F, from the lengths and numbers of one group.  A group of equations
     alone whose lengths plainly have a solution is not asked about. *)
  fun refutation refused (st : state) (groups : numeric_groups) =
    Lib.get_first (fn (_, facts : numeric_fact list) =>
      if List.exists #anchor facts orelse
         not (balanced (List.mapPartial #equation facts))
      then ask refused st facts boolSyntax.F
      else NONE)
      (Susp.force groups)

  (* |- goal, from the facts connected with its variables, if one of them
     says something about a length or a number. *)
  fun implied refused (st : state) (groups : numeric_groups) goal =
    let
      val variables = variables_of goal
      fun shares (mentioned, _) =
        Option.isSome
          (HOLset.find (fn x => HOLset.member (mentioned, x)) variables)
      val facts =
        List.concat (List.map #2 (List.filter shares (Susp.force groups)))
    in
      if List.exists #anchor facts then ask refused st facts goal else NONE
    end

  (* ---- Cuts -------------------------------------------------------- *)

  (* |- side = first ++ rest, for the first component of a side *)
  fun apart_head side =
    let val element_ty = listSyntax.dest_list_type (Term.type_of side) in
      if listSyntax.is_cons side then
        let val (head, rest) = listSyntax.dest_cons side in
          at element_ty [head, rest] rich_listTheory.CONS_APPEND
        end
      else if listSyntax.is_append side then Thm.REFL side
      else Thm.SYM (at element_ty [side] listTheory.APPEND_NIL)
    end

  (* |- l = r with the first components of l and r apart *)
  fun apart_heads th =
    let
      val (l, r) = sides th
      val equality = Term.rator (Term.rator (Thm.concl th))
    in
      Thm.EQ_MP
        (Thm.MK_COMB (Thm.AP_TERM equality (apart_head l), apart_head r)) th
    end

  (* Two leading components of provably equal length are equal, and so are
     the rests. *)
  fun cut_of refused (st : state) groups th =
    let
      val (left, right) = sides th
      val element_ty = listSyntax.dest_list_type (Term.type_of left)
      fun leading t =
        if listSyntax.is_cons t then
          listSyntax.mk_list ([#1 (listSyntax.dest_cons t)], element_ty)
        else if listSyntax.is_append t then #1 (listSyntax.dest_append t)
        else t
      val same = boolSyntax.mk_eq
        (listSyntax.mk_length (leading left),
         listSyntax.mk_length (leading right))
      val read = tidy (#known st) same
      val goal = rhs_of read
      val equal =
        if Term.aconv goal boolSyntax.T then SOME boolTheory.TRUTH
        else if Term.aconv goal boolSyntax.F then NONE
        else implied refused st groups goal
    in
      Option.map (fn equal =>
        let
          val apart = apart_heads th
          val (l, r) = sides apart
          val (x, rest_x) = listSyntax.dest_append l
          val (y, rest_y) = listSyntax.dest_append r
        in
          Thm.EQ_MP
            (Thm.MP (at element_ty [x, rest_x, y, rest_y] append_11_length)
              (Thm.EQ_MP (Thm.SYM read) equal)) apart
        end) equal
    end

  (* |- F or a split, for an equation whose sides have the same segments:
     an element of one side left over equals one left over on the other.
     [continue] takes the branches. *)
  fun match_elements (st : state) continue th =
    let
      val (m, n) = components_of th
    in
      case leftover (m, n) of
        SOME (e :: _, others as _ :: _) =>
          let
            val element_ty = Term.type_of e
            fun differs r =
              case literal_equality (e, r) of
                SOME equality => Term.aconv (rhs_of equality) boolSyntax.F
              | NONE => false
            (* [others] is sorted *)
            fun unique (a :: (rest as b :: _)) =
                  if Term.aconv a b then unique rest else a :: unique rest
              | unique short = short
            val candidates = List.filter (not o differs) (unique others)
            fun solvable (a, b) =
              not (is_literal_element a) andalso not (occurs a b)
            fun progress r = solvable (e, r) orelse solvable (r, e)
          in
            if not (List.all progress candidates) then NONE
            else
              let
                val (l, r) = sides th
                val equality = Term.rator (Term.rator (Thm.concl th))
                val keep = opaque_for [l, r]
                val flat = Thm.EQ_MP
                  (Thm.MK_COMB
                     (Thm.AP_TERM equality (flatten keep l), flatten keep r))
                  th
                (* the disjunction of e = r for the candidates r, or F *)
                val refuted =
                  by_count element_ty candidates e (m, n) flat
                val choice =
                  if null candidates then refuted
                  else
                    let
                      val goal = boolSyntax.list_mk_disj
                        (List.map (fn r => boolSyntax.mk_eq (e, r))
                           candidates)
                      (* |- ~d for each disjunct d of the goal *)
                      fun parts th =
                        if boolSyntax.is_disj
                             (boolSyntax.dest_neg (Thm.concl th))
                        then
                          let
                            val (p, q) = Drule.CONJ_PAIR
                              (Conv.CONV_RULE (rewr not_or) th)
                          in parts p @ parts q end
                        else [th]
                      val differ =
                        parts (Thm.ASSUME (boolSyntax.mk_neg goal))
                    in
                      Thm.CCONTR goal
                        (List.foldl (fn (different, theorem) =>
                           Drule.PROVE_HYP different theorem)
                           refuted differ)
                    end
                (* |- e = r *)
                fun equate th =
                  let
                    val (a, b) = sides th
                    val (v, th) =
                      if solvable (a, b) andalso
                         (Term.is_var a orelse not (Term.is_var b))
                      then (a, th)
                      else if solvable (b, a) then (b, Thm.SYM th)
                      else (a, th)
                  in
                    continue (solve st v th) handle Closed theorem => theorem
                  end
                fun split choice =
                  if boolSyntax.is_disj (Thm.concl choice) then
                    cases choice equate split
                  else equate choice
              in
                SOME (if null candidates then choice else split choice)
              end
          end
      | _ => NONE
    end

  (* ---- Known lengths ----------------------------------------------- *)

  (* The segments that an element access reaches, with the position of the
     element within the segment. *)
  fun accesses (st : state) =
    let
      val found = ref []
      fun reach (Element _ :: rest, i) =
            if i = Arbnum.zero then ()
            else reach (rest, Arbnum.less1 i)
        | reach (Segment x :: _, i) = found := (x, i) :: !found
        | reach ([], _) = ()
      fun note (list, index) =
        if numSyntax.is_numeral index then
          reach (components (rhs_of (flatten (opaque_for [list]) list)),
                 numSyntax.dest_numeral index)
        else ()
      fun visit t =
        if listSyntax.is_el t then
          let val (index, list) = listSyntax.dest_el t
          in note (list, index) end
        else
          case args_of seq_nth_i_tm 2 t of
            SOME [string, index] =>
              note
                (rhs_of (tidy (#known st)
                   (Term.mk_comb (smtstr_rep_tm, string))), index)
          | _ => ()
    in
      List.app (fn fact : fact =>
        SmtResource.app_dag visit (Thm.concl (#theorem fact))) (#facts st);
      !found
    end

  (* The segments that stand against an element at an end of a
     disequation. *)
  fun against_elements (st : state) =
    let
      fun ends ([], _) = []
        | ends (_, []) = []
        | ends (Element _ :: _, Segment x :: _) = [x]
        | ends (Segment x :: _, Element _ :: _) = [x]
        | ends _ = []
    in
      List.concat (List.map (fn th =>
        let
          val (a, b) =
            boolSyntax.dest_eq (boolSyntax.dest_neg (Thm.concl th))
          val (m, n) = (components a, components b)
        in ends (m, n) @ ends (List.rev m, List.rev n) end)
        (of_kind Disequation st))
    end

  (* |- LENGTH a = n for a segment a that is empty, or whose elements an
     access or a disequation needs *)
  fun known_length (st : state) =
    let
      val needed = ref NONE
      fun wanted () =
        case !needed of
          SOME found => found
        | NONE =>
            let val found = (accesses st, against_elements st)
            in needed := SOME found; found end
      fun used (a, n) =
        n = Arbnum.zero orelse
        let val (reached, against) = wanted () in
          List.exists (fn (x, i) =>
            Arbnum.< (i, n) andalso Term.aconv x a) reached orelse
          List.exists (Term.aconv a) against
        end
      fun read th =
        let val (l, r) = sides th in
          if intSyntax.is_injected l andalso intSyntax.is_injected r then
            read (Conv.CONV_RULE (rewr integerTheory.INT_INJ) th)
          else if numSyntax.is_numeral l then read (Thm.SYM th)
          else
            let
              val a = listSyntax.dest_length l
              val n = numSyntax.dest_numeral r
            in
              if is_atom a andalso used (a, n) then SOME (a, n, th) else NONE
            end
        end
    in
      Lib.get_first (fn th => read th handle Feedback.HOL_ERR _ => NONE)
        (of_kind Literal st)
    end

  (* |- LENGTH a = 0 for a segment a of a disequation whose length the
     facts leave no choice *)
  fun empty_segment refused (st : state) groups =
    let
      fun segments th =
        let
          val (a, b) =
            boolSyntax.dest_eq (boolSyntax.dest_neg (Thm.concl th))
        in
          if is_list a then
            List.mapPartial (fn Segment s => SOME s | Element _ => NONE)
              (components a @ components b)
          else []
        end
      fun empty a =
        let
          val length = listSyntax.mk_length a
          val read = tidy (#known st)
            (boolSyntax.mk_eq (length, numSyntax.zero_tm))
        in
          if not (is_atom a) then NONE
          else
            Option.map (fn zero => (a, Thm.EQ_MP (Thm.SYM read) zero))
              (implied refused st groups (rhs_of read))
        end
    in
      Lib.get_first empty
        (List.concat (List.map segments (of_kind Disequation st)))
    end

  (* ---- Splits ------------------------------------------------------ *)

  (* The equations of groups of connected facts that can lead to a
     contradiction: one with a disequation, a literal, or two elements to
     compare. *)
  fun splittable (st : state) =
    let
      val facts =
        List.filter (fn fact : fact => #kind fact <> Pending)
          (List.rev (#facts st))
      fun elements th =
        let val (m, n) = components_of th in
          List.length
            (List.filter (fn Element _ => true | Segment _ => false) (m @ n))
        end
      fun candidates group =
        let
          val equations =
            List.mapPartial (fn fact : fact =>
              if #kind fact = Equation then SOME (#theorem fact) else NONE)
              group
        in
          if List.length equations < List.length group orelse
             List.foldl (fn (th, n) => n + elements th) 0 equations >= 2
          then equations
          else []
        end
    in
      List.concat (List.map candidates (connected #variables facts))
    end

  (* The sides of the equations as components, and the literals about
     numbers, with the unknowns that are not [original] named by
     occurrence.  A segment is named only if it is itself an unknown, so no
     shared concatenation is walked. *)
  fun shape_of original equations literals =
    let
      fun new (unknowns, t) =
        Term.mk_var
          ("%" ^ Int.toString (Redblackmap.numItems unknowns), Term.type_of t)
      fun name (t, (unknowns, named)) =
        if not (Term.is_var t) orelse HOLset.member (original, t) then
          (unknowns, t :: named)
        else
          case Redblackmap.peek (unknowns, t) of
            SOME known => (unknowns, known :: named)
          | NONE =>
              let val fresh = new (unknowns, t)
              in (Redblackmap.insert (unknowns, t, fresh), fresh :: named) end
      fun name_all (side, (unknowns, sides)) =
        let val (unknowns, named) = List.foldl name (unknowns, []) side
        in (unknowns, List.rev named :: sides) end
      fun names sides =
        List.foldl name_all (Redblackmap.mkDict Term.compare, []) sides
      fun term (Element e) = e
        | term (Segment segment) = segment
      fun sides_of th =
        let val (m, n) = components_of th
        in [List.map term m, List.map term n] end
      val compare = List.collate (List.collate Term.compare)
      val sorted =
        List.map #2
          (Listsort.sort (fn ((a, _), (b, _)) => compare (a, b))
             (List.map (fn th =>
                let val sides = sides_of th
                in (List.rev (#2 (names sides)), sides) end)
                equations))
      val (unknowns, named) = names (List.concat sorted)
      val numbers = List.map Thm.concl literals
      (* the unknowns that only literals have *)
      val unknowns =
        List.foldl (fn (literal, unknowns) =>
          List.foldl (fn (v, unknowns) =>
              if Term.is_var v andalso not (HOLset.member (original, v))
              then #1 (name (v, (unknowns, [])))
              else unknowns)
            unknowns (HOLset.listItems (variables_of literal)))
          unknowns (Listsort.sort Term.compare numbers)
      val renamed = SmtReplayCanon.new_pointer_table ()
      fun rename t = memo renamed rename_node t
      and rename_node t =
        if Term.is_comb t then
          Term.mk_comb (rename (Term.rator t), rename (Term.rand t))
        else if Term.is_var t then Option.getOpt (lookup unknowns t, t)
        else t
    in
      (List.rev named, Listsort.sort Term.compare (List.map rename numbers))
    end

  fun same_shape ((sides, numbers), (sides', numbers')) =
    ListPair.allEq (ListPair.allEq (fn (t, u) => Term.aconv t u))
      (sides, sides') andalso
    ListPair.allEq (fn (t, u) => Term.aconv t u) (numbers, numbers')

  fun size_of equations =
    List.foldl (fn (th, n) =>
      let val (m, k) = components_of th
      in n + List.length m + List.length k end)
      0 equations

  type history =
    {original : Term.term HOLset.set,  (* the variables of the goal *)
     refused : Term.term HOLset.set ref, (* what arithmetic declined *)
     split_before : (Term.term list list * Term.term list) list,
     depth : int,                      (* splits on this branch *)
     (* How often a branch may be split: [factor] times the size of the
        system first split, set there. *)
     factor : int,
     limit : int option}

  (* Prefer the equations whose sides are already flat. *)
  fun has_shared_segment th =
    let
      val (m, n) = components_of th
      fun shared (Segment t) = listSyntax.is_append t
        | shared (Element _) = false
    in
      List.exists shared m orelse List.exists shared n
    end

  (* The first Boolean case to consider and the state without it. *)
  fun take_fact kind (st : state) =
    let
      fun split (passed, (fact : fact) :: ahead) =
            if #kind fact = kind then
              SOME (#theorem fact,
                    with_facts (List.rev (List.revAppend (passed, ahead))) st)
            else split (fact :: passed, ahead)
        | split (_, []) = NONE
    in
      split ([], List.rev (#facts st))
    end

  (* An equivalence can follow just by normalizing the sequence equations
     on its sides, without considering any of the Boolean cases. *)
  fun boolean_contradiction negative =
    let
      fun boolean_equation t =
        boolSyntax.is_eq t andalso Term.type_of (boolSyntax.lhs t) = Type.bool
      fun whole t =
        if is_list_equation t then
          SOME (SOME (eq_normal (boolSyntax.dest_eq t)))
        else
          case lex_atom t of
            SOME (true, _, x, _) =>
              if listSyntax.is_nil x then
                SOME (SOME (rewr (Thm.CONJUNCT1 listTheory.LLEX_def) t))
              else SOME NONE
          | _ =>
              if boolean_equation t orelse boolSyntax.is_imp_only t orelse
                 boolSyntax.is_neg t orelse boolSyntax.is_conj t orelse
                 boolSyntax.is_disj t orelse boolSyntax.is_cond t then NONE
              else SOME NONE
      fun node t =
        if boolSyntax.is_imp_only t then SOME (rewr boolTheory.IMP_DISJ_THM t)
        else NONE
    in
      case Lib.total boolSyntax.dest_neg (Thm.concl negative) of
        NONE => NONE
      | SOME t =>
          if boolean_equation t then
            case SmtReplayCanon.rewrite_shared {whole = whole, node = node} t of
              SOME normal =>
                Option.map
                  (fn same => contradiction negative
                    (Thm.EQ_MP (Thm.SYM normal) same))
                  (reflexivity (boolSyntax.dest_eq (rhs_of normal)))
            | NONE => NONE
          else NONE
    end

  type edge =
    {strict : bool, source : Term.term, target : Term.term, theorem : Thm.thm}

  (* Keep asserted, implicit and cancelled edges in the same graph.
     Only actual operands and their reduced forms can seed cancellations. *)
  fun order_closure want known (rules : lex_rules) r element edges =
    let
      val order = sequence_term_order (fn t =>
        singleton_key t orelse literal_key t)
      val next = ref 0
      val terms = ref (Redblackmap.mkDict order)
      val actual = ref Inttab.empty
      val graph = ref Int_Graph.empty
      val progress = ref 0
      fun vertex tm =
        case Redblackmap.peek (!terms, tm) of
          SOME n => n
        | NONE =>
            let val n = !next in
              next := n + 1;
              terms := Redblackmap.insert (!terms, tm, n);
              graph := Int_Graph.default_node (n, Inttab.empty) (!graph);
              n
            end
      fun arc g a b = Inttab.lookup (Int_Graph.get_node g a) b
      fun edge_at a b =
        case (Redblackmap.peek (!terms, a), Redblackmap.peek (!terms, b)) of
          (SOME i, SOME j) => arc (!graph) i j
        | _ => NONE
      fun enough strict (SOME (edge : edge)) = #strict edge orelse not strict
        | enough _ NONE = false
      fun has_edge (strict, a, b) = enough strict (edge_at a b)
      fun add original (edge : edge) =
        let
          val (x, y) = (#source edge, #target edge)
          val (a, b) = (vertex x, vertex y)
          val () = if original then
              actual := Inttab.update (a, x) (Inttab.update (b, y) (!actual))
            else ()
        in
          if enough (#strict edge) (arc (!graph) a b) then ()
          else
            (progress := !progress + 1;
             graph := (!graph
               |> Int_Graph.map_node a (Inttab.update (b, edge))
               |> Int_Graph.add_edge (a, b)))
        end
      fun successors g a = Inttab.dest (Int_Graph.get_node g a)
      fun path g members start stop =
        let
          val seen = ref (Inttab.make [(start, ())])
          fun visit [] = NONE
            | visit ((n, edge, trail) :: todo) =
                if n = stop then SOME (List.rev (edge :: trail))
                else if Inttab.defined (!seen) n orelse
                        not (Inttab.defined members n) then visit todo
                else
                  (seen := Inttab.update (n, ()) (!seen);
                   visit (List.foldl
                     (fn ((m, e), rest) => (m, e, edge :: trail) :: rest)
                     todo (successors g n)))
        in
          valOf (visit
            (List.map (fn (m, e) => (m, e, [])) (successors g start)))
        end
      fun align (source, target) (edge : edge) =
        let
          val theorem = #theorem edge
          val x = #source edge
          val y = #target edge
        in
          if Portable.pointer_eq (x, source) andalso
             Portable.pointer_eq (y, target) then theorem
          else
            Thm.EQ_MP (relation_congruence
              (Term.rator (Term.rator (Thm.concl theorem)))
              (SmtReplayTermBridge.nodewise_equality x source,
               SmtReplayTermBridge.nodewise_equality y target)) theorem
        end
      fun join (b : edge, a : edge) : edge =
        let
          val law = case (#strict a, #strict b) of
            (true, true) => #ss rules | (true, false) => #sw rules
          | (false, true) => #ws rules | (false, false) => #ww rules
          val (x, y, z) = (#source a, #target a, #target b)
          val theorem = Thm.MP (specialize [x, y, z] law)
            (Thm.CONJ (#theorem a) (align (y, z) b))
        in
          {strict = #strict a orelse #strict b, source = x, target = z,
           theorem = theorem}
        end
      fun prove (first :: rest) = List.foldl join first rest
        | prove [] = raise Empty
      val normal = normal_lex false element (#prefix rules)
      val project = normal_lex true element (#prefix rules)
      fun prove_edge strict x y =
        if order (x, y) = EQUAL orelse has_edge (strict, x, y) then ()
        else
          case normal (strict, r, x, y) of
            SOME law =>
              if Term.aconv (rhs_of law) boolSyntax.T then
                add false {strict = strict, source = x, target = y,
                           theorem = Drule.EQT_ELIM law}
              else ()
          | NONE => ()
      fun prefix x y =
        (prove_edge true x y; prove_edge false x y)
      fun compare_head (Element a, Element b) = order (a, b)
        | compare_head (Segment a, Segment b) = order (a, b)
        | compare_head (Element _, Segment _) = LESS
        | compare_head (Segment _, Element _) = GREATER
      val shapes = ref Inttab.empty
      fun shape (id, term) =
        case Inttab.lookup (!shapes) id of
          SOME parts => ((id, term), parts)
        | NONE =>
            let
              val parts = if is_atom term then [Segment term]
                else components (rhs_of (flatten (opaque_for [term]) term))
              val () = shapes := Inttab.update (id, parts) (!shapes)
            in ((id, term), parts) end
      fun groups paths =
        let
          fun group ((endpoint, []), (ends, branches)) =
                (endpoint :: ends, branches)
            | group ((endpoint, head :: tail), (ends, branches)) =
                (ends, Redblackmap.insertWith (fn (old, new) => new @ old)
                  (branches, head, [(endpoint, tail)]))
          val (ends, branches) = List.foldl group
            ([], Redblackmap.mkDict compare_head) paths
        in (ends, Redblackmap.listItems branches) end
      exception Unordered
      fun checked_compare (a, b) =
        if order (a, b) = EQUAL then EQUAL
        else if Term.aconv (rhs_of (element (a, b))) boolSyntax.T then LESS
        else if Term.aconv (rhs_of (element (b, a))) boolSyntax.T then GREATER
        else raise Unordered
      (* Decoded values can order the candidates for the native relations.
         The edges themselves still require checked comparisons. *)
      val literal_ordering =
        if Term.same_const r numSyntax.less_tm then
          fn (a, b) => Arbnum.compare
            (numSyntax.dest_numeral a, numSyntax.dest_numeral b)
        else if Term.same_const r intSyntax.less_tm then
          fn (a, b) => Arbint.compare
            (intSyntax.int_of_term a, intSyntax.int_of_term b)
        else if Term.same_const r stringSyntax.char_lt_tm then
          fn (a, b) => Char.compare
            (stringSyntax.fromHOLchar a, stringSyntax.fromHOLchar b)
        else checked_compare
      fun literal_compare ((a, _), (b, _)) = literal_ordering (a, b)

      (* Each literal branch has a lower boundary at its one-element
         extension of the common prefix. It only needs strict edges to
         the next boundary to reach all the larger branches. *)
      fun implicit paths =
        let
          val ty = #1 (Type.dom_rng (Term.type_of r))
          fun visit parent ancestor paths =
            let
              val (ends, children) = groups paths
              val anchor =
                case ends of
                  [] => ancestor
                | (_, first) :: rest =>
                    (Option.app (fn x => prefix x first) ancestor;
                     List.app (fn (_, term) =>
                       (prefix first term; prefix term first)) rest;
                     SOME first)
              val literals = List.mapPartial
                (fn (Element t, child) =>
                    if literal_order t then SOME (t, child) else NONE
                  | _ => NONE) children
              fun boundary (head, child) =
                case List.find (null o #2) child of
                  SOME ((_, term), _) => term
                | NONE => list_of ty (List.rev (Element head :: parent))
              val ordered =
                Listsort.sort literal_compare literals handle Unordered => []
              fun connect [] bounds = bounds
                | connect ((head, child) :: rest) bounds =
                    let
                      val first = boundary (head, child)
                      val () = case rest of
                        next :: _ =>
                          let val target = boundary next in
                            List.app (fn ((_, term), _) =>
                              prove_edge true term target) child
                          end
                      | [] => ()
                      val () = Option.app (fn x => prefix x first) anchor
                    in connect rest (Redblackmap.insert (bounds, head, first))
                    end
              val bounds = case ordered of
                _ :: _ :: _ => connect ordered (Redblackmap.mkDict order)
              | _ => Redblackmap.mkDict order
              fun descend (head, child) =
                let val lower = case head of
                  Element t =>
                    (case Redblackmap.peek (bounds, t) of
                       SOME b => SOME b | NONE => anchor)
                | _ => anchor
                in visit (head :: parent) lower child end
            in List.app descend children end
        in visit [] NONE paths end

      val derived = ref (Redblackmap.mkDict order)
      val reductions = ref Inttab.empty
      fun reduce source target strict trail =
        let
          val previous = Option.getOpt
            (Inttab.lookup (!reductions) source, Inttab.empty)
        in
          case Inttab.lookup previous target of
            SOME true => ()
          | cached =>
              if not strict andalso Option.isSome cached then ()
              else
                let
                  val () = reductions := Inttab.update
                    (source, Inttab.update (target, strict) previous)
                    (!reductions)
                  val x = valOf (Inttab.lookup (!actual) source)
                  val y = valOf (Inttab.lookup (!actual) target)
                  val proof = Susp.delay (fn () =>
                    align (x, y) (prove (List.rev trail)))
                  fun derive law = Thm.EQ_MP law (Susp.force proof)
                  fun insert law =
                    let val rhs = rhs_of law in
                      case lex_atom rhs of
                        SOME (strict, _, a, b) =>
                          if has_edge (strict, a, b) then ()
                          else add true {strict = strict, source = a,
                                         target = b, theorem = derive law}
                      | NONE =>
                          if Term.aconv rhs boolSyntax.F then
                            raise Closed (derive law)
                          else if Term.aconv rhs boolSyntax.T orelse
                                  known rhs orelse Option.isSome
                                    (Redblackmap.peek (!derived, rhs))
                               then ()
                          else derived := Redblackmap.insert
                            (!derived, rhs, derive law)
                    end
                  val atom = (strict, r, x, y)
                in
                  Option.app insert (normal atom);
                  (* Project each excursion by the same component. Its
                     fully cancelled form can drop a longer prefix, which
                     would leave different endpoints for composition. *)
                  Option.app insert (project atom)
                end
        end

      (* Split a path where it next reaches the same first component.
         The reduced paths can be composed in the ordinary graph. *)
      fun excursions g members relevant start =
        let
          fun visit [] _ _ = ()
            | visit ((n, strict, trail) :: todo) weak strong =
                if Inttab.defined (if strict then strong else weak) n orelse
                   not (Inttab.defined relevant n) then
                  visit todo weak strong
                else if Inttab.defined members n then
                  (if n = start then () else reduce start n strict trail;
                   if strict then
                     visit todo weak (Inttab.update (n, ()) strong)
                   else visit todo (Inttab.update (n, ()) weak) strong)
                else
                  let
                    fun add ((m, edge : edge), todo) =
                      (m, strict orelse #strict edge, edge :: trail) :: todo
                    val next = List.foldl add todo (successors g n)
                  in
                    if strict then
                      visit next weak (Inttab.update (n, ()) strong)
                    else visit next (Inttab.update (n, ()) weak) strong
                  end
          val start_edges = List.map (fn (n, edge : edge) =>
            (n, #strict edge, [edge])) (successors g start)
        in visit start_edges Inttab.empty Inttab.empty end
      fun cancel_paths g (_, paths) =
        case paths of
          [] => ()
        | [_] => ()
        | _ =>
            let
              val ids = List.map (#1 o #1) paths
              fun set keys = Inttab.make (List.map (fn n => (n, ())) keys)
              val members = set ids
              val relevant = set (Int_Graph.all_preds g ids)
            in List.app (excursions g members relevant) ids end
      fun component g nodes =
        let
          val members = Inttab.make (List.map (fn n => (n, ())) nodes)
          fun strong a =
            Lib.get_first (fn (b, edge : edge) =>
              if #strict edge andalso Inttab.defined members b
              then SOME (a, b, edge) else NONE) (successors g a)
        in
          case Lib.get_first strong nodes of
            SOME (a, b, edge) =>
              let
                val cycle =
                  if a = b then edge else prove (edge :: path g members b a)
                val no = specialize [#source cycle] (#irrefl rules)
              in raise Closed (contradiction no (#theorem cycle)) end
          | NONE =>
              case List.filter (Inttab.defined (!actual)) nodes of
                a :: (others as _ :: _) =>
                  let
                    fun source n = valOf (Inttab.lookup (!actual) n)
                    fun equality b =
                      if not (want (source a, source b)) then NONE
                      else
                        let
                          val forward = prove (path g members a b)
                          val backward = prove (path g members b a)
                          val endpoints = (#source forward, #target forward)
                          val same = specialize [#1 endpoints, #2 endpoints]
                            (#antisym rules)
                        in
                          SOME (Thm.MP same (Thm.CONJ (#theorem forward)
                            (align (#2 endpoints, #1 endpoints) backward)))
                        end
                  in Lib.get_first equality others end
              | _ => NONE
        end
      val () = List.app (add true) edges
      fun close count paths =
        let
          val entries = Inttab.dest (!actual)
          val n = length entries
          val paths =
            if n = count then paths
            else
              let val paths = List.map shape entries in
                implicit paths;
                #2 (groups paths)
              end
          val g = !graph
          val equalities =
            List.mapPartial (component g) (Int_Graph.strong_conn g)
          val previous = !progress
          val () = List.app (cancel_paths g) paths
        in
          if previous = !progress then
            equalities @ List.map #2 (Redblackmap.listItems (!derived))
          else close n paths
        end
    in close 0 [] end

  fun new_equation st (a, b) =
    not (Option.isSome (stated st (boolSyntax.mk_eq (a, b))) orelse
         Option.isSome (stated st (boolSyntax.mk_eq (b, a))))

  fun order_inferences st =
    let
      val order = Susp.delay SmtReplayTermBridge.new_term_order
      fun group (theorem, groups) =
        let
          val c = Thm.concl theorem
          val atom = if boolSyntax.is_neg c then boolSyntax.dest_neg c else c
          val (_, r, _, _) = valOf (lex_atom atom)
        in Redblackmap.insertWith (fn (old, new) => new @ old)
          (groups, r, [theorem]) end
      val groups = List.foldl group
        (Redblackmap.mkDict (fn pair => Susp.force order pair))
        (of_kind Order st)
      fun by_relation (r, theorems) =
        let
          val element_ty = #1 (Type.dom_rng (Term.type_of r))
          val lin = Term.inst [Type.alpha |-> element_ty] linear_order_tm
          val target = Term.mk_comb (lin, r)
          fun known_order theorem =
            let val subst = Term.match_term (Thm.concl theorem) target
            in Drule.INST_TY_TERM subst theorem end
          val base = case stated st target of
            SOME theorem => SOME theorem
          | NONE => Lib.total (Lib.tryfind known_order) lex_orders
        in
          case base of
            NONE => []
          | SOME base =>
              let
                val rules = lex_rules base
                val order = sequence_term_order literal_key
                val compare = Lib.pair_compare (order, order)
                val decisions = ref (Redblackmap.mkDict compare)
                fun element args =
                  case Redblackmap.peek (!decisions, args) of
                    SOME decision => decision
                  | NONE =>
                      let
                        val (a, b) = args
                        val decision = computeLib.EVAL_CONV
                          (Term.list_mk_comb (r, [a, b]))
                      in
                        decisions := Redblackmap.insert
                          (!decisions, args, decision);
                        decision
                      end
                val normal = normal_lex false element (#prefix rules)
                fun sign th =
                  if boolSyntax.is_neg (Thm.concl th) then
                    let
                      val (strict, _, x, y) =
                        valOf (lex_atom (boolSyntax.dest_neg (Thm.concl th)))
                      val law = if strict then #not_strict rules
                                else #not_weak rules
                    in Thm.EQ_MP (specialize [x, y] law) th end
                  else th
                fun disclose (th, (edges, facts)) =
                  if Term.aconv (Thm.concl th) boolSyntax.F then
                    raise Closed th
                  else if Term.aconv (Thm.concl th) boolSyntax.T then
                    (edges, facts)
                  else
                    case lex_atom (Thm.concl th) of
                      SOME (strict, _, x, y) =>
                        ({strict = strict, source = x, target = y,
                          theorem = th} :: edges, facts)
                    | NONE => (edges, th :: facts)
                fun record (th, acc) =
                  let
                    val oriented = sign th
                    val atom = valOf (lex_atom (Thm.concl oriented))
                    val acc = disclose (oriented, acc)
                  in
                    case normal atom of
                      SOME law => disclose (Thm.EQ_MP law oriented, acc)
                    | NONE => acc
                  end
                val (edges, facts) = List.foldl record ([], []) theorems
              in
                order_closure (new_equation st) (Option.isSome o stated st)
                  rules r element edges @ facts
              end
        end
    in List.concat (List.map by_relation (Redblackmap.listItems groups)) end

  fun end_atom t =
    case args_of smtstr_prefix_tm 2 t of
      SOME [short, long] => SOME (Prefix, short, long)
    | _ =>
      case args_of smtstr_suffix_tm 2 t of
        SOME [short, long] => SOME (Suffix, short, long)
      | _ => end_relation t

  val [smtstr_prefix_trans, smtstr_suffix_trans] =
    List.map (fn th => Thm.GENL (Term.free_vars_lr (Thm.concl th)) th)
      [smtstringTheory.smtstr_prefixof_trans,
       smtstringTheory.smtstr_suffixof_trans]

  (* Use original prefix and suffix facts as edges. Search for paths that
     can contradict a negated end relation or equality before decomposing
     any end fact into a concatenation equation. *)
  fun end_refutation positives literals =
    let
      val order = Susp.delay SmtReplayTermBridge.new_term_order
      fun same pair = Susp.force order pair = EQUAL
      fun edges direction =
        List.foldl (fn (th, graph) =>
          let val (d, a, b) = valOf (end_atom (Thm.concl th)) in
            if direction = d then
              Redblackmap.insertWith (op @) (graph, a, [(b, th)])
            else graph
          end) (Redblackmap.mkDict (Susp.force order)) positives
      val prefixes = Susp.delay (fn () => edges Prefix)
      val suffixes = Susp.delay (fn () => edges Suffix)
      fun find_path (direction, first, last) =
        let
          val graph = Susp.force
            (case direction of Prefix => prefixes | Suffix => suffixes)
          val trans = case direction of
            Prefix => rich_listTheory.IS_PREFIX_TRANS
          | Suffix => rich_listTheory.IS_SUFFIX_TRANS
          fun join ((z, next), (y, proof)) =
            if is_string first then
              let val rule = case direction of
                Prefix => smtstr_prefix_trans | Suffix => smtstr_suffix_trans
              in (z, Thm.MP (specialize [first, y, z] rule)
                         (Thm.CONJ proof next)) end
            else
              let val ty = listSyntax.dest_list_type (Term.type_of first)
              in (z, Thm.MP (at ty [z, y, first] trans) (Thm.CONJ next proof))
              end
          fun prove (edge :: rest) = #2 (List.foldl join edge rest)
            | prove [] = raise Empty
          fun successors a = Option.getOpt (Redblackmap.peek (graph, a), [])
          fun finish candidate =
            let
              fun decided law =
                if Term.aconv (rhs_of law) boolSyntax.T then
                  SOME (Drule.EQT_ELIM law)
                else NONE
            in
              if Option.isSome (args_of smtstr_concat_tm 2 last) then
                let val operator = case direction of
                  Prefix => smtstr_prefix_tm | Suffix => smtstr_suffix_tm
                in decided (tidy nothing
                  (Term.list_mk_comb (operator, [candidate, last]))) end
              else if listSyntax.is_append last orelse
                      listSyntax.is_cons last then
                Option.mapPartial decided (normal_end (direction, candidate,
                                                       last))
              else NONE
            end
          fun search [] _ = NONE
            | search ((edge as (node, _), path) :: rest) seen =
                if same (node, last) then
                  SOME (prove (List.rev (edge :: path)))
                else if HOLset.member (seen, node) then search rest seen
                else
                  let val path = edge :: path in
                    case finish node of
                      SOME final =>
                        SOME (prove (List.rev ((last, final) :: path)))
                    | NONE => search
                        (List.foldr (fn (next, todo) => (next, path) :: todo)
                          rest (successors node))
                        (HOLset.add (seen, node))
                  end
        in search (List.map (fn e => (e, [])) (successors first))
             (HOLset.empty (Susp.force order))
        end
      fun antisymmetry (x, y) direction =
        case find_path (direction, x, y) of
          NONE => NONE
        | SOME forward =>
            case find_path (direction, y, x) of
              NONE => NONE
            | SOME backward =>
                let
                  val law = case direction of
                    Prefix => listTheory.isPREFIX_ANTISYM
                  | Suffix => HolSmtTheory.smt_list_suffix_antisym
                  fun conclude (a, b) first second =
                    let val ty = listSyntax.dest_list_type (Term.type_of a)
                    in Thm.MP (at ty [a, b] law) (Thm.CONJ first second) end
                in
                  if is_string x then
                    let
                      val definition = case direction of
                        Prefix => smtstringTheory.smtstr_prefixof_def
                      | Suffix => smtstringTheory.smtstr_suffixof_def
                      val read = Conv.CONV_RULE (rewr definition)
                      fun rep s = Term.mk_comb (smtstr_rep_tm, s)
                    in SOME (Thm.EQ_MP (specialize [x, y] smtstr_rep_11)
                      (conclude (rep x, rep y) (read forward) (read backward)))
                    end
                  else SOME (conclude (x, y) forward backward)
                end
      fun refute denied =
        if boolSyntax.is_neg (Thm.concl denied) then
          let
            val body = boolSyntax.dest_neg (Thm.concl denied)
            val positive = case end_atom body of
              SOME ends => find_path ends
            | NONE =>
                if boolSyntax.is_eq body andalso
                   (is_list (boolSyntax.lhs body) orelse
                    is_string (boolSyntax.lhs body)) then
                  Lib.get_first (antisymmetry (boolSyntax.dest_eq body))
                    [Prefix, Suffix]
                else NONE
          in Option.map (contradiction denied) positive end
        else NONE
    in
      if null positives then NONE else Lib.get_first refute literals
    end

  (* The refutation of the facts of [st].  Without [history] the branch ends
     where only case splits or matching elements are left, so it ends by
     itself. *)
  fun refute_state (refused, history : history option) compact (st : state) =
    let
      val again = refute_state (refused, history) compact
      val groups = numeric_groups st
      fun unknown th =
        let val c = Thm.concl th in
          if boolSyntax.is_eq c then new_equation st (sides th)
          else not (Term.aconv c boolSyntax.T orelse
                    Option.isSome (stated st c))
        end
      fun use_order th =
        let
          (* A normalized or discarded consequence can still be returned
             by the order graph. Remember its original conclusion. *)
          val () = check_complement st th
          val st =
            {known = #known st, facts = #facts st,
             stated = Redblackmap.insert (#stated st, Thm.concl th, th)}
        in
          case Lib.total (Conv.CONV_RULE (rewr smtstr_rep_11)) th of
            SOME value =>
              let val (a, b) = sides value in
                if not (occurs a b) then again (solve st a value)
                else if not (occurs b a) then
                  again (solve st b (Thm.SYM value))
                else extend st th again
              end
          | NONE => extend st th again
        end
    in
      case (case of_kind End st of
              [] => NONE
            | ends => end_refutation ends
                (of_kind Literal st @ of_kind Disequation st)) of
        SOME theorem => theorem
      | NONE =>
      case List.find unknown (order_inferences st) of
        SOME theorem => use_order theorem
      | NONE =>
      case refutation refused st groups of
        SOME theorem => theorem
      | NONE =>
      case Lib.get_first (cut_of refused st groups) (of_kind Equation st) of
        SOME cut => extend st cut again
      | NONE =>
      case known_length st of
        SOME found => split_length again st found
      | NONE =>
      case take_fact End st of
        SOME (end_fact, without) =>
          let
            val (direction, short, long) = valOf
              (end_relation (Thm.concl end_fact))
            fun use equation = extend without equation again
          in
            if Susp.force compact then
              (* Avoid kernel substitution under the existential when its
                 body or the surrounding hypotheses share large operands. *)
              let
                val rule = case direction of
                  Prefix => smtstringz3Theory.seq_witness_suffix_split
                | Suffix => HolSmtTheory.smt_list_suffix_take
                val ty = listSyntax.dest_list_type (Term.type_of short)
              in use (Thm.MP (at ty [short, long] rule) end_fact) end
            else choose (Conv.CONV_RULE (rewr (end_existence direction))
                           end_fact) use
          end
      | NONE =>
      case history of
        NONE =>
          (case Lib.get_first boolean_contradiction (of_kind Pending st) of
             SOME theorem => theorem
           | NONE => raise Open)
      | SOME history =>
          case take_fact Pending st of
            SOME (pending, without) => branch again without pending
          | NONE => search history compact st
    end

  and branch again st th =
    let
      val c = Thm.concl th
      fun rewrite rule = extend st (Conv.CONV_RULE rule th) again
    in
      if boolSyntax.is_disj c then
        cases th (fn p => extend st p again) (fn q => extend st q again)
      else if boolSyntax.is_eq c then rewrite (rewr boolTheory.EQ_EXPAND)
      else if boolSyntax.is_imp_only c then rewrite (rewr boolTheory.IMP_DISJ_THM)
      else if boolSyntax.is_cond c then rewrite (rewr boolTheory.COND_EXPAND)
      else
        let val body = boolSyntax.dest_neg c in
          if boolSyntax.is_eq body then rewrite (rewr HolSmtTheory.not_iff_cases)
          else if boolSyntax.is_conj body then rewrite (rewr not_and)
          else rewrite (Conv.RAND_CONV (rewr boolTheory.COND_EXPAND))
        end
    end

  and search (history as {refused, ...} : history) compact (st : state) =
    let
      val equations = of_kind Equation st
    in
      case Lib.get_first
             (match_elements st (refute_state (refused, SOME history) compact))
             (List.filter (not o has_shared_segment) equations) of
        SOME theorem => theorem
      | NONE => split history compact st
    end

  and split_length again st (a, n, th) =
    if n = Arbnum.zero then
      extend st
        (Thm.EQ_MP (Drule.ISPEC a listTheory.LENGTH_NIL) th) again
    else
      let
        val suc = numLib.num_CONV (#2 (sides th))
        val m = numSyntax.dest_suc (rhs_of suc)
        val parts = Thm.EQ_MP
          (Drule.ISPECL [a, m] listTheory.LENGTH_CONS) (Thm.TRANS th suc)
      in
        choose parts (fn inner =>
          choose inner (fn both =>
            extend st (Thm.CONJUNCT2 both) (fn st =>
              extend st (Thm.CONJUNCT1 both) again)))
      end

  and split ({original, refused, split_before, depth, factor, limit}
               : history) compact (st : state) =
    let
      val (flat, shared) = List.partition (not o has_shared_segment)
        (splittable st)
      val equations = flat @ shared
    in
      if null equations then
        (* nothing to split: a disequation may speak of segments that the
           lengths leave empty *)
        case empty_segment refused st (numeric_groups st) of
          NONE => raise Open
        | SOME (a, zero) =>
            extend st
              (Thm.EQ_MP (Drule.ISPEC a listTheory.LENGTH_NIL) zero)
              (refute_state (refused, SOME
                 {original = original, refused = refused,
                  split_before = split_before, depth = depth,
                  factor = factor, limit = limit}) compact)
      else
    let
      val limit = Option.getOpt (limit, factor * size_of equations)
      val _ = depth < limit orelse raise Cut
      val shape =
        shape_of original (of_kind Equation st)
          (List.filter (has_number o Thm.concl) (of_kind Literal st))
      val _ =
        not (List.exists (fn other => same_shape (shape, other)) split_before)
        orelse raise Open
      val again = refute_state (refused, SOME
        {original = original, refused = refused,
         split_before = shape :: split_before, depth = depth + 1,
         factor = factor, limit = SOME limit}) compact
      fun element_head th =
        case components_of th of
          (Element _ :: _, Segment x :: _) => SOME x
        | (Segment x :: _, Element _ :: _) => SOME x
        | _ => NONE
    in
      case Lib.get_first element_head equations of
        SOME x => split_first again st x
      | NONE => split_segments again st (List.hd equations)
    end
    end

  (* x = [] \/ x = h :: t *)
  and split_first again st x =
    cases (Drule.ISPEC x listTheory.list_CASES)
      (fn empty => extend st empty again)
      (fn cons =>
         choose cons (fn inner =>
           choose inner (fn parts => extend st parts again)))

  (* x ++ X = y ++ Y: one of x and y is a prefix of the other *)
  and split_segments again st th =
    let
      val apart = apart_heads th
      val (left, right) = sides apart
      val (x, rest_x) = listSyntax.dest_append left
      val (y, rest_y) = listSyntax.dest_append right
      fun branch existential =
        choose existential (fn both =>
          extend st (Thm.CONJUNCT1 both) (fn st =>
            extend st (Thm.CONJUNCT2 both) again))
    in
      cases
        (Thm.EQ_MP
           (at (listSyntax.dest_list_type (Term.type_of x))
             [x, rest_x, y, rest_y] append_eq_append) apart)
        branch branch
    end

  fun is_concatenation t =
    listSyntax.is_cons t orelse listSyntax.is_append t orelse
    Option.isSome (args_of smtstr_concat_tm 2 t) orelse
    Option.isSome (args_of seq_unit_tm 1 t) orelse
    (case args_of str_inj_tm 1 t of
       SOME [s] => stringSyntax.is_string_literal s
     | _ => false) orelse
    (case args_of smtstr_tm 1 t of
       SOME [l] => listSyntax.is_cons l
     | _ => false)

  fun has_concatenation_equation goal =
    SmtResource.exists_dag (fn t =>
      let
        val sides =
          if boolSyntax.is_eq t then
            let val (a, b) = boolSyntax.dest_eq t
            in if is_list a orelse is_string a then [a, b] else [] end
          else Option.getOpt (args_of seq_eq_tm 2 t, [])
      in List.exists is_concatenation sides end) goal

  fun has_order_constraint goal =
    SmtResource.exists_dag (fn t => Term.is_const t andalso
      List.exists (Term.same_const t)
        [llex_tm, lex_le_tm, smtstr_lt_tm, smtstr_le_tm,
         string_lt_tm, string_le_tm]) goal

  fun has_sequence_constraint goal =
    has_concatenation_equation goal orelse
    SmtResource.exists_dag (fn t => Term.is_const t andalso
      List.exists (Term.same_const t)
        [prefix_tm, suffix_tm, smtstr_prefix_tm, smtstr_suffix_tm,
         llex_tm, lex_le_tm, smtstr_lt_tm, smtstr_le_tm,
         string_lt_tm, string_le_tm]) goal

  fun has_replacement goal =
    SmtResource.exists_dag (fn t =>
      Term.is_const t andalso
      List.exists (Term.same_const t) replace_all_heads) goal

  val replacement_rules = SmtSharedSimp.rules (simpLib.++
    (boolSimps.bool_ss, simpLib.rewrites
      [HolSmtTheory.smt_seq_z3_replace_all_def,
       HolSmtTheory.smt_seq_replace_all_empty,
       HolSmtTheory.smt_seq_replace_all_nil,
       HolSmtTheory.smt_seq_replace_all_self,
       HolSmtTheory.smt_seq_replace_all_id,
       HolSmtTheory.smt_seq_replace_all_absent,
       HolSmtTheory.smt_seq_replace_all_prefix,
       smtstringTheory.smtstr_replace_all_empty_pattern,
       smtstringTheory.smtstr_replace_all_nil,
       smtstringTheory.smtstr_replace_all_match,
       smtstringTheory.smtstr_replace_all_id,
       smtstringTheory.smtstr_replace_all_absent,
       smtstringTheory.smtstr_replace_all_prefix]))

  fun replacement_normal_form goal =
    if has_replacement goal then
      SmtSharedSimp.normal_form replacement_rules [] goal
    else NONE

  fun with_replacements normal run goal =
    case normal of
      NONE => run goal
    | SOME theorem =>
        let
          val reduced = rhs_of theorem
          val proof = if Term.aconv reduced boolSyntax.T then boolTheory.TRUTH
                      else run reduced
        in Thm.EQ_MP (Thm.SYM theorem) proof end

  fun prove_length_bound facts goal =
    let
      val target = boolSyntax.list_mk_imp (List.map Thm.concl facts, goal)
      fun prove target =
        let
          val normal = tidy nothing target
          val theorem = prove_lengths (rhs_of normal)
        in Thm.EQ_MP (Thm.SYM normal) theorem end
    in Drule.LIST_MP facts (share_statement false prove target) end

  fun cancel_fact theorem =
    let val equation = Thm.concl theorem in
      if not (has_concatenation_equation equation) then []
      else
        let
          val simplified = Thm.EQ_MP (normal_conv equation) theorem
          fun string_equality fact =
            Conv.CONV_RULE (rewr smtstr_rep_11) fact
            handle Feedback.HOL_ERR _ => fact
        in List.map string_equality (conjunctive_facts simplified) end
    end
    handle Feedback.HOL_ERR _ => []

  (* |- goal, by refuting its negation *)
  fun by_refutation goal refute =
    let
      val assumption = Thm.ASSUME (boolSyntax.mk_neg goal)
      val facts = conjunctive_facts assumption
      val (ends, others) = List.partition
        (Option.isSome o end_atom o Thm.concl) facts
      val contradiction =
        case end_refutation ends others of
          SOME proof => proof
        | NONE =>
            extend_facts (start ()) facts
              (refute (Susp.delay (fn () => shared_statement goal)))
    in Thm.CCONTR goal contradiction end

  fun cancel goal =
    let
      val sequence = has_sequence_constraint goal
      val replace = has_replacement goal
      fun refute target = by_refutation target
        (refute_state
          (ref (HOLset.empty (SmtReplayTermBridge.new_term_order ())), NONE))
      fun run target =
        let
          fun fallback () =
            case replacement_normal_form target of
              SOME theorem => with_replacements (SOME theorem) refute target
            | NONE => raise Open
        in
          if replace then
            (fallback () handle Open => if sequence then refute target
                                       else raise Open)
          else refute target
        end
    in
      if sequence orelse replace then share_statement replace run goal
      else raise ERR "cancel_prove" "no sequence constraint"
    end handle Open =>
      raise ERR "cancel_prove" "no contradiction without splitting"

  type failure = Term.term * SmtResource.step_budget * IntInf.int * exn

  val cancellation_failures = ThreadCell.new
    (fn () => NONE : failure list ref option)

  fun with_cancellation_cache run x =
    Portable.with_flag (cancellation_failures (), SOME (ref [])) run x

  fun cancel_prove goal =
    case !(cancellation_failures ()) of
      NONE => cancel goal
    | SOME failures =>
        let
          val budget = SmtResource.current_budget ()
          val factor = SmtResource.step_factor ()
          fun same (term, previous, previous_factor, _) =
            budget = previous andalso factor = previous_factor andalso
            (Portable.pointer_eq (goal, term) orelse
             Option.isSome (reflexivity (goal, term)))
        in
          case List.find same (!failures) of
            SOME (_, _, _, error) => raise error
          | NONE =>
              let
                fun attempt goal = Exn.Res (cancel goal)
                  handle error as Feedback.HOL_ERR detail =>
                    if SmtResource.is_limit detail then raise error
                    else Exn.Exn error
                val ((result, limited), breached) =
                  SmtResource.track_step_breach
                    (SmtResource.track_local_limits attempt) goal
                val () = case result of
                  Exn.Exn error =>
                    if limited orelse breached then ()
                    else
                      failures := (goal, budget, factor, error) :: !failures
                | Exn.Res _ => ()
              in Exn.release result end
        end

  fun order_prove goal =
    if has_order_constraint goal then cancel_prove goal
    else raise ERR "order_prove" "no lexicographic constraint"

  fun timed_search goal =
    let
      val prepared = Susp.delay (fn () =>
        let
          val replacement = has_replacement goal
          val sequence = has_sequence_constraint goal
          val () = if replacement orelse sequence then ()
                   else raise ERR "split_prove" "no sequence constraint"
          val bridge = statement_bridge replacement goal
          val target = case bridge of SOME th => rhs_of th | NONE => goal
          val normal = if replacement then replacement_normal_form target
                       else NONE
        in
          if Option.isSome normal orelse sequence then
            case (bridge, normal) of
              (SOME a, SOME b) => SOME (Thm.TRANS a b)
            | (SOME _, NONE) => bridge
            | _ => normal
          else raise ERR "split_prove" "no sequence constraint"
        end)
      val original = Susp.delay (fn () => variables_of goal)
      val next_factor = ref 1
      fun pass refused factor =
        with_replacements (Susp.force prepared) (fn goal =>
          by_refutation goal
            (refute_state (refused, SOME
               {original = Susp.force original, refused = refused,
                split_before = [], depth = 0, factor = factor, limit = NONE})))
          goal
      fun run () =
        let
          val refused =
            ref (HOLset.empty (SmtReplayTermBridge.new_term_order ()))
          fun deepen factor = pass refused factor
            handle Cut => deepen (2 * factor)
          fun breach message =
            (SmtResource.budget_breached (); raise ERR "split_prove" message)
          fun timed method factor =
            case SmtResource.try_within_cpu_time
                (SmtResource.base_step_time "Sequence") method factor of
              SOME result => result
            | NONE =>
                let val message = "the search reached its time bound" in
                  if SmtResource.in_replay_step () then
                    raise ERR "split_prove" message
                  else breach message
                end
        in
          case SmtResource.current_budget () of
            SmtResource.Unbudgeted =>
              if SmtResource.in_replay_step () then
                timed deepen (!next_factor)
              else deepen (!next_factor)
          | SmtResource.Budgeted =>
              (timed (pass refused) 1
               handle Cut => (next_factor := 2;
                 breach "the search reached its first depth bound"))
        end
        handle Open =>
          raise ERR "split_prove" "the search ended without a contradiction"
    in
      run
    end

  fun split_rung goal = SmtResource.budget_rung (timed_search goal)

  fun split_prove goal = SmtResource.steering_rung_keep_error (timed_search goal)

  fun with_split cheap goal =
    cheap goal handle failure as Feedback.HOL_ERR _ =>
      (split_prove goal handle Feedback.HOL_ERR _ => raise failure)

  val prove = with_split cancel_prove

  (* A side of distinct variables can take any value of the other side. *)
  fun free_side side =
    let
      fun split term =
        case args_of smtstr_concat_tm 2 term of
          SOME [a, b] => SOME (a, b)
        | _ => Lib.total listSyntax.dest_append term
      fun collect t variables =
        if Term.is_var t andalso not (HOLset.member (variables, t)) then
          SOME (HOLset.add (variables, t))
        else
          case split t of
            SOME (a, b) => Option.mapPartial (collect b) (collect a variables)
          | NONE => NONE
    in collect side Term.empty_varset end

  fun context_equation t =
    if is_list_equation t orelse boolSyntax.is_eq t andalso
          is_string (boolSyntax.lhs t) then
      SOME (boolSyntax.dest_eq t)
    else
      case args_of seq_eq_tm 2 t of
        SOME [a, b] => SOME (a, b)
      | _ => NONE

  (* Each candidate is a set of variables that can satisfy this premise
     independently, provided those variables occur in no other premise. *)
  fun context_fact t =
    let
      fun variable t =
        let val v = if boolSyntax.is_neg t then boolSyntax.dest_neg t else t
        in if Term.is_var v then SOME v else NONE end
    in
      case context_equation t of
        SOME (left, right) =>
          let
            val l = free_side left
            val r = free_side right
            val lv = case l of SOME v => v | NONE => variables_of left
            val rv = case r of SOME v => v | NONE => variables_of right
            val candidates =
              if HOLset.isEmpty (HOLset.intersection (lv, rv)) then
                List.mapPartial Lib.I [l, r] else []
          in (t, HOLset.union (lv, rv), candidates) end
      | NONE =>
          if boolSyntax.is_disj t then
            let val (a, b) = boolSyntax.dest_disj t in
              case (variable a, variable b) of
                (SOME p, SOME q) =>
                  let val first = HOLset.singleton Term.compare p in
                    (t, HOLset.add (first, q), [first])
                  end
              | _ => (t, variables_of t, [])
            end
          else
            (case variable t of
               SOME v =>
                 let val vars = HOLset.singleton Term.compare v
                 in (t, vars, [vars]) end
             | NONE => (t, variables_of t, []))
    end

  fun prepare_context context target =
    let
      val facts = List.map context_fact context
      val target_vars = variables_of target
      fun distinct ((_, vars, _), (seen, shared)) =
        (HOLset.union (seen, vars),
         HOLset.union (shared, HOLset.intersection (seen, vars)))
      val (_, shared) = List.foldl distinct (target_vars, Term.empty_varset)
        facts
      fun retain (t, vars, candidates) =
        if List.exists (fn vs =>
             HOLset.isEmpty (HOLset.intersection (vs, shared))) candidates
        then NONE else SOME (t, vars)
      val retained = List.mapPartial retain facts
      fun prove_context () =
        let
          fun describe (is_goal, tm, vars) =
            {is_goal = is_goal, term = tm, vars = vars,
             sequence = has_sequence_constraint tm}
          val facts = describe (true, target, target_vars) ::
            List.map (fn (tm, vars) => describe (false, tm, vars)) retained
          fun relevant facts =
            if List.exists #sequence facts then
              List.mapPartial (fn fact =>
                if #is_goal fact then NONE else SOME (#term fact)) facts
            else []
          val selected = if List.exists #sequence facts then
              List.concat (List.map relevant (connected #vars facts))
            else []
          val () = if null selected then
            raise ERR "contextual_prove" "no contributing premises" else ()
          val theorem = prove (boolSyntax.list_mk_imp (selected, target))
        in
          List.foldl (fn (hypothesis, th) => Thm.MP th (Thm.ASSUME hypothesis))
            theorem selected
        end
    in (List.map #1 retained, prove_context) end

end
