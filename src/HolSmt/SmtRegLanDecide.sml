(* Copyright (c) 2026 The HOL4 contributors. *)

(* Regular expressions are mirrored in a private datatype of hash-consed normal
   forms.  Its constructors apply the laws that identify derivatives:
   concatenations nest to the right and have no union on their left, other
   than a character set; unions and intersections are sorted and without
   duplicates.  The ranges in a union form one character set, a sorted list
   of disjoint, non-adjacent intervals.  Modulo those laws an expression has
   only finitely many derivatives (Brzozowski), so exploring derivatives ends
   without any bound on their number.

   Exploration builds no theorems: each normal form carries a suspended proof,
   which is forced only for results that a theorem needs. *)

structure SmtRegLanDecide :> SmtRegLanDecide =
struct

  open HolKernel boolLib
  open smtstringTheory

  val ERR = Feedback.mk_HOL_ERR "SmtRegLanDecide"

  val max_code = SmtLib_String_Literal.max_code_point

  (* -------------------------------------------------------------------- *)
  (* Terms                                                                *)
  (* -------------------------------------------------------------------- *)

  val reglan_ty = mk_thy_type {Thy = "smtstring", Tyop = "reglan", Args = []}

  fun const name = prim_mk_const {Thy = "smtstring", Name = name}

  val none_tm = const "reglan_none"
  val all_tm = const "reglan_all"
  val allchar_tm = const "reglan_allchar"
  val to_re_tm = const "reglan_to_re"
  val range_tm = const "reglan_range"
  val concat_tm = const "reglan_concat"
  val union_tm = const "reglan_union"
  val inter_tm = const "reglan_inter"
  val diff_tm = const "reglan_diff"
  val comp_tm = const "reglan_comp"
  val star_tm = const "reglan_star"
  val plus_tm = const "reglan_plus"
  val opt_tm = const "reglan_opt"
  val power_tm = const "reglan_power"
  val loop_tm = const "reglan_loop"
  val nullable_tm = const "re_nullable"
  val deriv_tm = const "re_deriv"
  val rep_tm = const "smtstr_rep"
  val string_tm = const "SmtStr"
  val in_re_tm = const "smt_in_re"
  val char_in_tm = const "reglan_char_in"

  (* The variables of the proofs are generated, so that they differ from the
     variables of the expressions. *)
  val char_var = genvar numSyntax.num

  val code_tm = numSyntax.term_of_int
  val max_code_tm = code_tm max_code

  fun mk_string codes =
    mk_comb (string_tm, listSyntax.mk_list (codes, numSyntax.num))

  fun mk_range_tm (a, b) =
    list_mk_comb (range_tm, [mk_string [code_tm a], mk_string [code_tm b]])

  (* Modus ponens with a law that has no hypotheses, instantiated by matching
     its antecedent.  The expressions can be large: MATCH_MP would compute the
     free variables of the instance at every step. *)
  fun mp law =
    let
      val law = SPEC_ALL law
      val (antecedent, _) = dest_imp (concl law)
    in
      fn th => MP (INST_TY_TERM (match_term antecedent (concl th)) law) th
    end

  (* A ground formula over numerals. *)
  fun ground_prove tm = EQT_ELIM (reduceLib.REDUCE_CONV tm)

  (* th, weakened to the disjunction of t and the terms of rest, one of which
     it proves *)
  fun one_of (_, []) th = th
    | one_of (t, u :: rest) th =
        if aconv t (concl th) then DISJ1 th (list_mk_disj (u :: rest))
        else DISJ2 t (one_of (u, rest) th)

  (* -------------------------------------------------------------------- *)
  (* Equivalence steps                                                    *)
  (* -------------------------------------------------------------------- *)

  fun equiv_lhs tm = rand (rator tm)

  val expression_var = mk_var ("r", reglan_ty)

  fun refl tm = INST [expression_var |-> tm] reglan_equiv_refl

  fun trans th1 th2 = mp reglan_equiv_trans (CONJ th1 th2)

  (* A law |- reglan_equiv l r, or one with a single antecedent, instantiated
     so that l is the given term. *)
  fun rewr law tm = PART_MATCH equiv_lhs law tm

  fun apply law tm premises =
    mp (PART_MATCH (equiv_lhs o snd o dest_imp) law tm)
      (LIST_CONJ premises)

  fun cong2 law th1 th2 = mp law (CONJ th1 th2)

  (* -------------------------------------------------------------------- *)
  (* Normal forms                                                         *)
  (* -------------------------------------------------------------------- *)

  type interval = int * int

  datatype re =
    Re of {id : int, shape : shape, term : term, nullable : bool,
           (* the intervals, if the expression is a character set *)
           chars : interval list option,
           (* the character sets that a derivative depends on *)
           ranges : interval list list,
           nullable_thm : thm Susp.susp}
  and shape =
      Empty
    | Universal
    | Nil                              (* the empty word only *)
    | Range of int * int               (* one character of an interval *)
    | Concat of re * re
    | Union of re * re                 (* head, then larger members *)
    | Inter of re * re
    | Comp of re
    | Star of re
    | Loop of re * Arbnum.num * Arbnum.num

  fun id_of (Re {id, ...}) = id
  fun shape_of (Re {shape, ...}) = shape
  fun term_of (Re {term, ...}) = term
  fun nullable (Re {nullable, ...}) = nullable
  fun chars_of (Re {chars, ...}) = chars
  fun ranges_of (Re {ranges, ...}) = ranges
  fun nullable_thm (Re {nullable_thm, ...}) = Susp.force nullable_thm

  fun same r s = id_of r = id_of s
  fun is_empty r = case shape_of r of Empty => true | _ => false
  fun is_universal r = case shape_of r of Universal => true | _ => false

  (* A normal form together with the proof that it is equivalent to the
     expression it was built from. *)
  type normal = re * thm Susp.susp

  fun proved (r, p) = (r, Susp.delay p)
  fun proof_of ((_, p) : normal) = Susp.force p
  fun unchanged r = proved (r, fn () => refl (term_of r))
  fun by_law (r, law, tm) = proved (r, fn () => rewr law tm)

  fun is_number m n = Arbnum.compare (m, n) = EQUAL

  val interval_compare = Lib.pair_compare (Int.compare, Int.compare)

  val set_compare = Lib.list_compare interval_compare

  fun merge_ranges ([], rs) = rs
    | merge_ranges (rs, []) = rs
    | merge_ranges (all_r as r :: rs, all_s as s :: ss) =
        case set_compare (r, s) of
          LESS => r :: merge_ranges (rs, all_s)
        | GREATER => s :: merge_ranges (all_r, ss)
        | EQUAL => r :: merge_ranges (rs, ss)

  fun covers code (a, b) = a <= code andalso code <= b

  type key = int list * Arbnum.num list

  val key_compare : key * key -> order =
    Lib.pair_compare
      (Lib.list_compare Int.compare, Lib.list_compare Arbnum.compare)

  fun key_of shape : key =
    case shape of
      Empty => ([0], [])
    | Universal => ([1], [])
    | Nil => ([2], [])
    | Range (a, b) => ([3, a, b], [])
    | Concat (r, s) => ([4, id_of r, id_of s], [])
    | Union (r, s) => ([5, id_of r, id_of s], [])
    | Inter (r, s) => ([6, id_of r, id_of s], [])
    | Comp r => ([7, id_of r], [])
    | Star r => ([8, id_of r], [])
    | Loop (r, i, n) => ([9, id_of r], [i, n])

  (* The tables of one call. *)
  type session =
    {nodes : (key, re) Redblackmap.dict ref,
     (* concatenations, unions and intersections of two normal forms, keyed
        by the operation: a tag of a semilattice, or 2 for concatenation *)
     pairs : (key, normal) Redblackmap.dict ref,
     (* derivatives, keyed by membership in the character sets *)
     derivs : (key, normal) Redblackmap.dict ref,
     (* facts about the characters of an interval, which pairs share *)
     facts : (key, thm) Redblackmap.dict ref,
     (* the variables that stand for normal forms in the proof *)
     names : (key, term) Redblackmap.dict ref,
     converted : (term, normal) Redblackmap.dict ref}

  fun new_session () : session =
    {nodes = ref (Redblackmap.mkDict key_compare),
     pairs = ref (Redblackmap.mkDict key_compare),
     derivs = ref (Redblackmap.mkDict key_compare),
     facts = ref (Redblackmap.mkDict key_compare),
     names = ref (Redblackmap.mkDict key_compare),
     converted = ref (Redblackmap.mkDict Term.compare)}

  fun memo table key compute =
    case Redblackmap.peek (!table, key) of
      SOME value => value
    | NONE =>
        let val value = compute ()
        in table := Redblackmap.insert (!table, key, value); value end

  (* |- re_nullable tm = T or F, from the theorems of the children of tm.
     They are looked up, as rewriting with them would index the expressions
     of the children. *)
  fun nullability tm children () =
    let
      val facts = List.map nullable_thm children
      fun child t =
        case List.find (fn th => aconv (lhs (concl th)) t) facts of
          SOME th => th
        | NONE => raise ERR "nullability" "not a child"
    in
      (PURE_ONCE_REWRITE_CONV [re_nullable_def] THENC
       ONCE_DEPTH_CONV child THENC
       PURE_REWRITE_CONV [REFL_CLAUSE] THENC
       reduceLib.REDUCE_CONV) (mk_comb (nullable_tm, tm))
    end

  fun node (s : session) shape =
    memo (#nodes s) (key_of shape) (fn () =>
      let
        fun app1 c r = mk_comb (c, term_of r)
        fun app2 c (r, t) = list_mk_comb (c, [term_of r, term_of t])
        val (tm, empty_word, children) =
          case shape of
            Empty => (none_tm, false, [])
          | Universal => (all_tm, true, [])
          | Nil => (mk_comb (to_re_tm, mk_string []), true, [])
          | Range (a, b) =>
              (if a = 0 andalso b = max_code then allchar_tm
               else mk_range_tm (a, b), false, [])
          | Concat (r, t) =>
              (app2 concat_tm (r, t), nullable r andalso nullable t, [r, t])
          | Union (r, t) =>
              (app2 union_tm (r, t), nullable r orelse nullable t, [r, t])
          | Inter (r, t) =>
              (app2 inter_tm (r, t), nullable r andalso nullable t, [r, t])
          | Comp r => (app1 comp_tm r, not (nullable r), [r])
          | Star r => (app1 star_tm r, true, [r])
          | Loop (r, i, n) =>
              (list_mk_comb (loop_tm,
                 [term_of r, numSyntax.mk_numeral i, numSyntax.mk_numeral n]),
               is_number Arbnum.zero i orelse nullable r, [r])
        val chars =
          case shape of
            Range interval => SOME [interval]
          | Union (r, t) =>
              (case (shape_of r, chars_of t) of
                 (Range interval, SOME intervals) =>
                   SOME (interval :: intervals)
               | _ => NONE)
          | _ => NONE
        val ranges =
          case (chars, shape) of
            (SOME intervals, _) => [intervals]
          | (NONE, Concat (r, t)) =>
              if nullable r then merge_ranges (ranges_of r, ranges_of t)
              else ranges_of r
          | _ =>
              List.foldl (fn (r, sets) => merge_ranges (ranges_of r, sets))
                [] children
      in
        Re {id = Redblackmap.numItems (!(#nodes s)), shape = shape, term = tm,
            nullable = empty_word, chars = chars, ranges = ranges,
            nullable_thm = Susp.delay (nullability tm children)}
      end)

  (* -------------------------------------------------------------------- *)
  (* The order of operands                                                *)
  (* -------------------------------------------------------------------- *)

  (* The body, upper bound and continuation of L{0,k} or L{0,k} . t *)
  fun bounded_loop r =
    let
      fun from_zero r =
        case shape_of r of
          Loop (body, i, k) =>
            if is_number Arbnum.zero i then SOME (body, k) else NONE
        | _ => NONE
    in
      case shape_of r of
        Concat (h, t) =>
          Option.map (fn (body, k) => (body, k, SOME t)) (from_zero h)
      | _ => Option.map (fn (body, k) => (body, k, NONE)) (from_zero r)
    end

  (* The factor of a normal form that two unions are merged by, and what
     follows it.  A character set or a loop from zero counts as followed by
     nothing, so that all of them come first. *)
  fun parts r : re option * re option =
    case shape_of r of
      Concat (h, t) => (SOME t, SOME h)
    | _ =>
        if Option.isSome (chars_of r) orelse Option.isSome (bounded_loop r)
        then (NONE, SOME r)
        else (SOME r, NONE)

  (* What a factor is compared by: kind, intervals, operands, numbers. *)
  fun view r : int * interval list * re list * Arbnum.num list =
    case (chars_of r, bounded_loop r) of
      (SOME intervals, _) => (0, intervals, [], [])
    | (NONE, SOME (body, k, NONE)) => (1, [], [body], [k])
    | _ =>
        case shape_of r of
          Empty => (2, [], [], [])
        | Universal => (3, [], [], [])
        | Nil => (4, [], [], [])
        | Range interval => (0, [interval], [], [])
        | Concat (h, t) => (5, [], [h, t], [])
        | Union (h, t) => (6, [], [h, t], [])
        | Inter (h, t) => (7, [], [h, t], [])
        | Comp y => (8, [], [y], [])
        | Star y => (9, [], [y], [])
        | Loop (y, i, n) => (10, [], [y], [i, n])

  (* A total order that depends on the expressions only.  Expressions are
     compared by what follows their first factor and then by that factor, so
     that x . t comes next to t, and L{0,i} . t next to L{0,k} . t: the
     operands of a union that combine are neighbours, and meet when two unions
     are merged.  Larger numbers come first.  Normal forms are shared, so a
     comparison follows one path down to the first difference. *)
  fun compare_normal (r, t) =
    if same r t then EQUAL
    else
      case (parts r, parts t) of
        ((SOME _, NONE), (SOME _, NONE)) => compare_factor (r, t)
      | ((rest1, first1), (rest2, first2)) =>
          (case Portable.option_compare compare_normal (rest1, rest2) of
             EQUAL => Portable.option_compare compare_factor (first1, first2)
           | order => order)

  and compare_factor (r, t) =
    if same r t then EQUAL
    else
      let
        val (kind1, sets1, operands1, numbers1) = view r
        val (kind2, sets2, operands2, numbers2) = view t
        fun next EQUAL compare = compare ()
          | next order _ = order
      in
        next (Int.compare (kind1, kind2)) (fn () =>
          next (set_compare (sets1, sets2)) (fn () =>
            next (Lib.list_compare compare_normal (operands1, operands2))
              (fn () => Lib.list_compare Arbnum.compare (numbers2, numbers1))))
      end

  (* -------------------------------------------------------------------- *)
  (* Constructors                                                         *)
  (* -------------------------------------------------------------------- *)

  fun range s (a, b) : normal =
    let
      val raw = mk_range_tm (a, b)
      fun bound c = numSyntax.mk_leq (code_tm c, max_code_tm)
    in
      if b < a then
        proved (node s Empty, fn () =>
          mp reglan_equiv_range_reversed
            (ground_prove
               (list_mk_conj
                  [numSyntax.mk_less (code_tm b, code_tm a), bound a,
                   bound b])))
      else if a = 0 andalso b = max_code then
        by_law (node s (Range (a, b)), reglan_equiv_range_full, raw)
      else unchanged (node s (Range (a, b)))
    end

  (* Unions, intersections and character sets are sorted operand lists, built
     from the right by join.  split takes the first operand off a list, and
     two operands for which join gives one normal form are combined. *)
  datatype semilattice =
    Semilattice of
      {tag : int, operator : term, join_shape : re * re -> shape,
       split : re -> re * re option,
       join : session -> re * re -> normal option,
       unit : shape, zero : shape,
       cong : thm, assoc : thm, comm : thm, left_comm : thm, idem : thm,
       gather : thm, gather_left : thm,
       unit_left : thm, unit_right : thm, zero_left : thm, zero_right : thm}

  (* The union or intersection of two normal forms: a merge of their sorted
     operand lists. *)
  fun combine s (lattice as Semilattice l) (x, y) : normal =
    memo (#pairs s) ([#tag l, id_of x, id_of y], []) (fn () =>
      let
        fun mk (a, b) = list_mk_comb (#operator l, [a, b])
        val raw = mk (term_of x, term_of y)
        val unit = node s (#unit l)
        val zero = node s (#zero l)
        fun law (r, th) = by_law (r, th, raw)
      in
        if same x unit then law (y, #unit_left l)
        else if same y unit then law (x, #unit_right l)
        else if same x zero then law (zero, #zero_left l)
        else if same y zero then law (zero, #zero_right l)
        else
          let
            val (hx, tx) = #split l x
            val (hy, ty) = #split l y
            (* the list q, extended by the operands of t *)
            fun extend ((q, q_proof : unit -> thm), NONE) = (q, q_proof)
              | extend ((q, q_proof), SOME t) =
                  let val r = combine s lattice (q, t)
                  in
                    (#1 r, fn () =>
                      trans
                        (cong2 (#cong l) (q_proof ()) (refl (term_of t)))
                        (proof_of r))
                  end
            (* the first operands give m: gather them, then add the rest *)
            fun joined (m : normal) =
              let
                val rearrange =
                  case (tx, ty) of
                    (NONE, NONE) => NONE
                  | (SOME _, NONE) =>
                      SOME (fn () => rewr (#gather_left l) raw)
                  | (NONE, SOME t) =>
                      SOME (fn () =>
                        mp reglan_equiv_sym
                          (rewr (#assoc l)
                             (mk (mk (term_of hx, term_of hy), term_of t))))
                  | (SOME _, SOME _) => SOME (fn () => rewr (#gather l) raw)
                val (r, r_proof) =
                  extend (extend ((#1 m, fn () => proof_of m), tx), ty)
              in
                case rearrange of
                  NONE => proved (r, r_proof)
                | SOME step =>
                    proved (r, fn () => trans (step ()) (r_proof ()))
              end
            (* h joined to the result of merging the rest, after the step *)
            fun below step h (rest, rest') =
              let val tail as (m, _) = combine s lattice (rest, rest')
              in
                proved (node s (#join_shape l (h, m)), fn () =>
                  trans (rewr step raw)
                    (cong2 (#cong l) (refl (term_of h)) (proof_of tail)))
              end
            val first =
              if same hx hy then
                SOME (by_law (hx, #idem l, mk (term_of hx, term_of hx)))
              else #join l s (hx, hy)
          in
            case first of
              SOME m => joined m
            | NONE =>
                if compare_normal (hx, hy) = LESS then
                  case tx of
                    NONE => unchanged (node s (#join_shape l (x, y)))
                  | SOME tx => below (#assoc l) hx (tx, y)
                else
                  case ty of
                    NONE =>
                      law (node s (#join_shape l (y, x)), #comm l)
                  | SOME ty => below (#left_comm l) hy (x, ty)
          end
      end)

  fun split_union r =
    case shape_of r of Union (h, t) => (h, SOME t) | _ => (r, NONE)

  fun union_like (tag, split, join) =
    Semilattice
      {tag = tag, operator = union_tm, join_shape = Union, split = split,
       join = join, unit = Empty, zero = Universal,
       cong = reglan_union_equiv, assoc = reglan_equiv_union_assoc,
       comm = reglan_equiv_union_comm,
       left_comm = reglan_equiv_union_left_comm,
       idem = reglan_equiv_union_idem,
       gather = reglan_equiv_union_gather,
       gather_left = reglan_equiv_union_gather_left,
       unit_left = reglan_equiv_union_none_left,
       unit_right = reglan_equiv_union_none_right,
       zero_left = reglan_equiv_union_universal_left,
       zero_right = reglan_equiv_union_universal_right}

  (* Two intervals that overlap or touch are one. *)
  fun join_ranges s (x, y) : normal option =
    case (shape_of x, shape_of y) of
      (Range (a, b), Range (c, d)) =>
        if c > b + 1 orelse a > d + 1 then NONE
        else
          let
            val (lo, hi) = (Int.min (a, c), Int.max (b, d))
            val m = range s (lo, hi)
            (* the full set is written reglan_allchar *)
            fun as_range r (a, b) =
              if a = 0 andalso b = max_code then
                mp reglan_equiv_sym reglan_equiv_range_full
              else refl (term_of r)
            fun leq (i, j) = numSyntax.mk_leq (code_tm i, code_tm j)
            fun successor i =
              numSyntax.mk_plus (code_tm i, numSyntax.term_of_int 1)
          in
            SOME (proved (#1 m, fn () =>
              trans
                (cong2 reglan_union_equiv (as_range x (a, b))
                   (as_range y (c, d)))
                (trans
                   (mp reglan_equiv_union_ranges
                      (ground_prove
                         (list_mk_conj
                            [numSyntax.mk_leq (code_tm c, successor b),
                             numSyntax.mk_leq (code_tm a, successor d),
                             leq (a, b), leq (c, d),
                             leq (b, max_code), leq (d, max_code),
                             mk_eq (code_tm lo,
                                    numSyntax.mk_min (code_tm a, code_tm c)),
                             mk_eq (code_tm hi,
                                    numSyntax.mk_max (code_tm b,
                                                      code_tm d))])))
                   (proof_of m))))
          end
    | _ => NONE

  val chars_lattice = union_like (3, split_union, join_ranges)

  (* Of two loops of one expression from zero, followed by the same, the
     longer one absorbs the shorter one. *)
  fun join_loops (x, y) : normal option =
    case (bounded_loop x, bounded_loop y) of
      (SOME (body, i, t), SOME (body', k, t')) =>
        if same body body' andalso
           (case (t, t') of
              (NONE, NONE) => true
            | (SOME t, SOME t') => same t t'
            | _ => false)
        then
          let
            fun absorb (shorter, longer) (i, k) () =
              let
                val laws =
                  mp reglan_equiv_union_loop
                    (ground_prove
                       (numSyntax.mk_leq
                          (numSyntax.mk_numeral i, numSyntax.mk_numeral k)))
                val law =
                  if Option.isSome t then SPEC_ALL (CONJUNCT2 laws)
                  else CONJUNCT1 laws
              in
                rewr law
                  (list_mk_comb (union_tm, [term_of shorter, term_of longer]))
              end
          in
            SOME
              (if Arbnum.<= (i, k) then proved (y, absorb (x, y) (i, k))
               else
                 proved (x, fn () =>
                   trans
                     (rewr reglan_equiv_union_comm
                        (list_mk_comb (union_tm, [term_of x, term_of y])))
                     (absorb (y, x) (k, i) ())))
          end
        else NONE
    | _ => NONE

  (* The ranges of a union are one operand of it, a character set. *)
  val union_lattice =
    union_like
      (0,
       fn r =>
         if Option.isSome (chars_of r) then (r, NONE) else split_union r,
       fn s => fn (x, y) =>
         if Option.isSome (chars_of x) andalso Option.isSome (chars_of y) then
           SOME (combine s chars_lattice (x, y))
         else join_loops (x, y))

  val inter_lattice =
    Semilattice
      {tag = 1, operator = inter_tm, join_shape = Inter,
       split = fn r =>
         case shape_of r of Inter (h, t) => (h, SOME t) | _ => (r, NONE),
       join = fn _ => fn _ => NONE, unit = Universal, zero = Empty,
       cong = reglan_inter_equiv, assoc = reglan_equiv_inter_assoc,
       comm = reglan_equiv_inter_comm,
       left_comm = reglan_equiv_inter_left_comm,
       idem = reglan_equiv_inter_idem,
       gather = reglan_equiv_inter_gather,
       gather_left = reglan_equiv_inter_gather_left,
       unit_left = reglan_equiv_inter_universal_left,
       unit_right = reglan_equiv_inter_universal_right,
       zero_left = reglan_equiv_inter_none_left,
       zero_right = reglan_equiv_inter_none_right}

  fun union s = combine s union_lattice
  fun inter s = combine s inter_lattice

  (* The normal form of a binary operation whose operands are given with
     their own proofs. *)
  fun of_operands cong build (a : normal, b : normal) : normal =
    let val c = build (#1 a, #1 b)
    in
      proved (#1 c, fn () =>
        trans (cong2 cong (proof_of a) (proof_of b)) (proof_of c))
    end

  fun union_of s = of_operands reglan_union_equiv (union s)

  fun concat s (x, y) : normal =
    memo (#pairs s) ([2, id_of x, id_of y], []) (fn () =>
      let
        val raw = list_mk_comb (concat_tm, [term_of x, term_of y])
        fun law (r, th) = by_law (r, th, raw)
      in
        case (shape_of x, shape_of y) of
          (Empty, _) => law (x, reglan_equiv_concat_none_left)
        | (_, Empty) => law (y, reglan_equiv_concat_none_right)
        | (Nil, _) => law (y, reglan_equiv_concat_nil_left)
        | (_, Nil) => law (x, reglan_equiv_concat_nil_right)
        | (Concat (x1, x2), _) =>
            let
              val inner = concat s (x2, y)
              val outer = concat s (x1, #1 inner)
            in
              proved (#1 outer, fn () =>
                trans (rewr reglan_equiv_concat_assoc raw)
                  (trans
                     (cong2 reglan_concat_equiv (refl (term_of x1))
                        (proof_of inner))
                     (proof_of outer)))
            end
        | (Union (h, t), _) =>
            if Option.isSome (chars_of x) then
              unchanged (node s (Concat (x, y)))
            else
              let val split = union_of s (concat s (h, y), concat s (t, y))
              in
                proved (#1 split, fn () =>
                  trans (rewr reglan_equiv_concat_union raw) (proof_of split))
              end
        | _ => unchanged (node s (Concat (x, y)))
      end)

  fun comp s x : normal =
    let
      val raw = mk_comb (comp_tm, term_of x)
      fun law (r, th) = by_law (r, th, raw)
    in
      case shape_of x of
        Comp y => law (y, reglan_equiv_comp_comp)
      | Empty => law (node s Universal, reglan_equiv_comp_none)
      | Universal => law (node s Empty, reglan_equiv_comp_universal)
      | _ => unchanged (node s (Comp x))
    end

  fun star s x : normal =
    let
      val raw = mk_comb (star_tm, term_of x)
      fun law (r, th) = by_law (r, th, raw)
      fun universal th = law (node s Universal, th)
    in
      case shape_of x of
        Star _ => law (x, reglan_equiv_star_star)
      | Empty => law (node s Nil, reglan_equiv_star_none)
      | Nil => law (x, reglan_equiv_star_epsilon)
      | Universal => universal reglan_equiv_star_universal
      | Range (a, b) =>
          if a = 0 andalso b = max_code then
            universal reglan_equiv_star_allchar
          else unchanged (node s (Star x))
      | _ => unchanged (node s (Star x))
    end

  fun loop s (x, i, n) : normal =
    let
      val i_tm = numSyntax.mk_numeral i
      val n_tm = numSyntax.mk_numeral n
      val raw = list_mk_comb (loop_tm, [term_of x, i_tm, n_tm])
      fun law (r, th) = by_law (r, th, raw)
    in
      if Arbnum.< (n, i) then
        proved (node s Empty, fn () =>
          apply reglan_equiv_loop_empty raw
            [ground_prove (numSyntax.mk_less (n_tm, i_tm))])
      else if is_number Arbnum.zero n then
        law (node s Nil, reglan_equiv_loop_zero)
      else if (case shape_of x of Star _ => true | _ => false) then
        proved (x, fn () =>
          apply reglan_equiv_loop_star raw
            [ground_prove
               (numSyntax.mk_less (numSyntax.term_of_int 0, n_tm)),
             ground_prove (numSyntax.mk_leq (i_tm, n_tm))])
      else if nullable x andalso not (is_number Arbnum.zero i) then
        let val lower = loop s (x, Arbnum.zero, n)
        in
          proved (#1 lower, fn () =>
            trans
              (apply reglan_equiv_loop_nullable raw
                 [EQT_ELIM (nullable_thm x),
                  ground_prove (numSyntax.mk_leq (i_tm, n_tm))])
              (proof_of lower))
        end
      else if is_number Arbnum.one i andalso is_number Arbnum.one n then
        law (x, reglan_equiv_loop_once)
      else unchanged (node s (Loop (x, i, n)))
    end

  (* -------------------------------------------------------------------- *)
  (* Conversion of terms                                                  *)
  (* -------------------------------------------------------------------- *)

  (* The code points of a literal string, with |- smtstr_rep t = [...]. *)
  fun literal t =
    let
      val th = computeLib.EVAL_CONV (mk_comb (rep_tm, t))
      val (codes, _) = listSyntax.dest_list (rhs (concl th))
        handle HOL_ERR _ =>
          raise ERR "literal" ("not a literal string: " ^ term_to_string t)
    in
      (List.map numSyntax.int_of_term codes, th)
    end

  (* reglan_to_re t, given |- smtstr_rep t = [codes] *)
  fun word s (t, codes, rep) : normal =
    case codes of
      [] =>
        proved (node s Nil, fn () => mp reglan_equiv_to_re_nil rep)
    | c :: rest =>
        let
          val cons = mp reglan_equiv_to_re_cons rep
          val (step, facts) = CONJ_PAIR cons
          val tail_rep = CONJUNCT1 facts
          val next = word s (rand (lhs (concl tail_rep)), rest, tail_rep)
          val first = range s (c, c)
          val joined = concat s (#1 first, #1 next)
        in
          proved (#1 joined, fn () =>
            trans step
              (trans (cong2 reglan_concat_equiv (proof_of first)
                        (proof_of next))
                 (proof_of joined)))
        end

  fun not_one_long t =
    mk_neg
      (mk_eq (listSyntax.mk_length (mk_comb (rep_tm, t)),
              numSyntax.term_of_int 1))

  fun range_of_strings s (tm, lo, hi) : normal =
    let
      val (lo_codes, lo_rep) = literal lo
      val (hi_codes, hi_rep) = literal hi
    in
      case (lo_codes, hi_codes) of
        ([a], [b]) =>
          let val bounds = range s (a, b)
          in
            proved (#1 bounds, fn () =>
              trans
                (CONJUNCT1 (mp reglan_equiv_range_literal
                              (CONJ lo_rep hi_rep)))
                (proof_of bounds))
          end
      | _ =>
          proved (node s Empty, fn () =>
            apply reglan_equiv_range_length tm
              [EQT_ELIM
                 ((PURE_REWRITE_CONV [lo_rep, hi_rep] THENC
                   computeLib.EVAL_CONV)
                    (mk_disj (not_one_long lo, not_one_long hi)))])
    end

  fun number t =
    numSyntax.dest_numeral t
    handle HOL_ERR _ =>
      raise ERR "number" ("not a numeral: " ^ term_to_string t)

  fun convert (s : session) tm : normal =
    memo (#converted s) tm (fn () =>
      let
        val (head, args) = strip_comb tm
        fun is c = same_const head c
        (* rewrite by a law and convert the result *)
        fun expand law =
          let
            val step = rewr law tm
            val next = convert s (rand (concl step))
          in
            proved (#1 next, fn () => trans step (proof_of next))
          end
        fun unary cong build r =
          let
            val a = convert s r
            val b = build (#1 a)
          in
            proved (#1 b, fn () =>
              trans (apply cong tm [proof_of a]) (proof_of b))
          end
        fun binary cong build (r, t) =
          of_operands cong build (convert s r, convert s t)
      in
        case args of
          [] =>
            if is none_tm then unchanged (node s Empty)
            else if is all_tm then unchanged (node s Universal)
            else if is allchar_tm then unchanged (node s (Range (0, max_code)))
            else not_closed tm
        | [a] =>
            if is to_re_tm then
              let val (codes, rep) = literal a in word s (a, codes, rep) end
            else if is comp_tm then unary reglan_comp_equiv (comp s) a
            else if is star_tm then unary reglan_star_equiv (star s) a
            else if is plus_tm then expand reglan_equiv_plus
            else if is opt_tm then expand reglan_equiv_opt
            else not_closed tm
        | [a, b] =>
            if is range_tm then range_of_strings s (tm, a, b)
            else if is concat_tm then
              binary reglan_concat_equiv (concat s) (a, b)
            else if is union_tm then
              binary reglan_union_equiv (union s) (a, b)
            else if is inter_tm then
              binary reglan_inter_equiv (inter s) (a, b)
            else if is diff_tm then expand reglan_equiv_diff
            else if is power_tm then expand reglan_equiv_power_loop
            else not_closed tm
        | [r, i, n] =>
            if is loop_tm then
              let
                val bounds = (number i, number n)
              in
                unary reglan_loop_equiv
                  (fn x => loop s (x, #1 bounds, #2 bounds)) r
              end
            else not_closed tm
        | _ => not_closed tm
      end)

  and not_closed tm =
    raise ERR "convert"
      ("not a closed regular expression: " ^ term_to_string tm)

  (* -------------------------------------------------------------------- *)
  (* Derivatives                                                          *)
  (* -------------------------------------------------------------------- *)

  fun char_in (a, b) =
    list_mk_comb (char_in_tm, [code_tm a, code_tm b, char_var])

  val valid_char = numSyntax.mk_leq (char_var, max_code_tm)

  fun char_set intervals = list_mk_disj (List.map char_in intervals)

  (* The derivative of x by a character c <= max_code that lies in the sets
     for which member holds.  The proof has those facts about c among its
     hypotheses. *)
  fun deriv (s : session) member x : normal =
    let
      val key =
        (id_of x :: List.map (fn r => if member r then 1 else 0)
                      (ranges_of x), [])
    in
      memo (#derivs s) key (fn () => derivative s member x)
    end

  and derivative s member x : normal =
    let
      val raw = list_mk_comb (deriv_tm, [char_var, term_of x])
      val d = deriv s member
      fun law (r, th) = by_law (r, th, raw)
      (* a step by a derivative law into the constructor's raw form, then the
         normalisation of that form *)
      fun after (result : normal) step =
        proved (#1 result, fn () => trans (step ()) (proof_of result))
      fun both build lemma (y, z) =
        let val (p, q) = (d y, d z)
        in
          after (build (#1 p, #1 q))
            (fn () => apply lemma raw [proof_of p, proof_of q])
        end
      (* |- the derivative of the union of the intervals is the empty word
         if c is in one of them, else nothing *)
      fun of_intervals ((a, b), []) =
            apply reglan_deriv_range
              (list_mk_comb (deriv_tm, [char_var, mk_range_tm (a, b)]))
              [ground_prove (numSyntax.mk_leq (code_tm a, max_code_tm)),
               ground_prove (numSyntax.mk_leq (code_tm b, max_code_tm))]
        | of_intervals (interval, next :: rest) =
            mp reglan_deriv_chars
              (CONJ (of_intervals (interval, []))
                 (of_intervals (next, rest)))
      fun of_chars intervals =
        let
          val whole = (hd intervals, tl intervals)
          val inside = member intervals
          val condition = char_set intervals
        in
          proved (node s (if inside then Nil else Empty), fn () =>
            (* every character is in the full set *)
            if intervals = [(0, max_code)] then
              apply reglan_deriv_allchar raw [ASSUME valid_char]
            else if inside then
              mp reglan_equiv_chosen
                (CONJ (of_intervals whole) (ASSUME condition))
            else
              mp reglan_equiv_rejected
                (CONJ (of_intervals whole) (ASSUME (mk_neg condition))))
        end
      fun of_shape () =
        case shape_of x of
          Empty => law (x, reglan_deriv_none)
        | Universal =>
            proved (x, fn () => apply reglan_deriv_universal raw
                                  [ASSUME valid_char])
        | Nil => law (node s Empty, reglan_deriv_to_re_nil)
        | Range interval => of_chars [interval]
        | Concat (h, t) =>
            let
              val dh = d h
              val left = concat s (#1 dh, t)
            in
              if nullable h then
                let
                  val dt = d t
                  val sum = union s (#1 left, #1 dt)
                in
                  after sum (fn () =>
                    trans
                      (apply reglan_deriv_concat_nullable raw
                         [EQT_ELIM (nullable_thm h), proof_of dh, proof_of dt])
                      (cong2 reglan_union_equiv (proof_of left)
                         (refl (term_of (#1 dt)))))
                end
              else
                after left (fn () =>
                  apply reglan_deriv_concat_strict raw
                    [EQF_ELIM (nullable_thm h), proof_of dh])
            end
        | Union (y, z) => both (union s) reglan_deriv_union (y, z)
        | Inter (y, z) => both (inter s) reglan_deriv_inter (y, z)
        | Comp y =>
            let val p = d y
            in
              after (comp s (#1 p)) (fn () =>
                apply reglan_deriv_comp raw [ASSUME valid_char, proof_of p])
            end
        | Star y =>
            let val p = d y
            in
              after (concat s (#1 p, x))
                (fn () => apply reglan_deriv_star raw [proof_of p])
            end
        | Loop (y, i, n) =>
            let
              val m = Arbnum.less1 n
              val k =
                if is_number Arbnum.zero i then i else Arbnum.less1 i
              val p = d y
              val rest = loop s (y, k, m)
              val whole = concat s (#1 p, #1 rest)
              val num = numSyntax.mk_numeral
            in
              after whole (fn () =>
                trans
                  (apply reglan_deriv_loop raw
                     [ground_prove
                        (mk_eq (num n, numSyntax.mk_suc (num m))),
                      ground_prove
                        (mk_eq
                           (numSyntax.mk_minus
                              (num i, numSyntax.term_of_int 1),
                            num k)),
                      proof_of p])
                  (cong2 reglan_concat_equiv (refl (term_of (#1 p)))
                     (proof_of rest)))
            end
    in
      case chars_of x of
        SOME intervals => of_chars intervals
      | NONE => of_shape ()
    end

  (* -------------------------------------------------------------------- *)
  (* Character classes                                                    *)
  (* -------------------------------------------------------------------- *)

  type char_class =
    {member : interval list -> bool,
     intervals : interval list}        (* sorted *)

  (* The coarsest partition of 0..max_code by which of the sets in ranges
     contain a code point. *)
  fun partition (ranges : interval list list) : char_class list =
    let
      val starts =
        Lib.sort (Lib.curry (op <=))
          (Lib.mk_set
             (0 :: List.concat
                     (List.map (fn (a, b) =>
                        if b < max_code then [a, b + 1] else [a])
                        (List.concat ranges))))
      fun elementary (lo :: (rest as next :: _)) =
            (lo, next - 1) :: elementary rest
        | elementary [lo] = [(lo, max_code)]
        | elementary [] = []
      fun membership (lo, _) = List.map (List.exists (covers lo)) ranges
      val compare_membership = Lib.list_compare Lib.bool_compare
      val classes =
        List.foldr (fn (interval, classes) =>
          let
            val key = membership interval
            val others =
              Option.getOpt (Redblackmap.peek (classes, key), [])
          in Redblackmap.insert (classes, key, interval :: others) end)
          (Redblackmap.mkDict compare_membership) (elementary starts)
      fun class (bits, intervals) =
        let val table = ListPair.zip (ranges, bits)
        in
          {member = fn set => Lib.assoc set table, intervals = intervals}
        end
    in
      List.map class (Redblackmap.listItems classes)
    end

  (* -------------------------------------------------------------------- *)
  (* Exploration                                                          *)
  (* -------------------------------------------------------------------- *)

  datatype relation = Equivalence | Inclusion

  (* A pair of normal forms with its successor for each character class. *)
  type explored =
    {pair : re * re,
     successors : (char_class * normal * normal) list}

  fun pair_key (x, y) : key = ([id_of x, id_of y], [])

  (* Pairs that are related whatever their derivatives are; the closure
     theorems do not ask for them to be in the relation. *)
  fun trivial relation (x, y) =
    same x y orelse
    (relation = Inclusion andalso (is_empty x orelse is_universal y))

  fun agree Equivalence (x, y) = nullable x = nullable y
    | agree Inclusion (x, y) = not (nullable x) orelse nullable y

  (* A word on one line, as a concatenation of SMT-LIB literals in which a
     long run of one character is written once, with its length. *)
  fun show_word codes =
    let
      fun literal codes =
        "\"" ^ SmtLib_String_Literal.encode_string_literal codes ^ "\""
      fun run c (d :: rest, n) =
            if c = d then run c (rest, n + 1) else (n, d :: rest)
        | run _ ([], n) = (n, [])
      fun plain ([], parts) = parts
        | plain (short, parts) = literal (List.rev short) :: parts
      fun scan ([], short, parts) = List.rev (plain (short, parts))
        | scan (c :: rest, short, parts) =
            let val (n, rest) = run c (rest, 1)
            in
              if n <= 3 then
                scan (rest, List.tabulate (n, fn _ => c) @ short, parts)
              else
                scan (rest, [],
                      (literal [c] ^ " (" ^ Int.toString n ^ " times)") ::
                      plain (short, parts))
            end
    in
      if List.null codes then literal []
      else String.concatWith " ^ " (scan (codes, [], []))
    end

  fun separating relation (x, _) word =
    let
      val side =
        case relation of
          Inclusion => "in the first language but not in the second"
        | Equivalence =>
            if nullable x then "in the first language only"
            else "in the second language only"
    in
      ERR "explore"
        ("the separating word " ^ show_word word ^ " is " ^ side)
    end

  (* All pairs that derivatives reach from the start pair, breadth first, so
     that a separating word is a shortest one. *)
  fun explore s relation start : explored list =
    let
      fun check (pair, word) =
        if agree relation pair then ()
        else raise separating relation pair (List.rev word)
      fun visit ((successor, word), (queue, seen)) =
        if trivial relation successor orelse
           Redblackset.member (seen, pair_key successor)
        then (queue, seen)
        else
          (check (successor, word);
           ((successor, word) :: queue,
            Redblackset.add (seen, pair_key successor)))
      fun walk ([], [], _, explored) = List.rev explored
        | walk ([], back, seen, explored) =
            walk (List.rev back, [], seen, explored)
        | walk ((pair as (x, y), word) :: front, back, seen, explored) =
            let
              val classes =
                partition (merge_ranges (ranges_of x, ranges_of y))
              val successors =
                List.map (fn class : char_class =>
                  (class, deriv s (#member class) x,
                   deriv s (#member class) y)) classes
              val (back, seen) =
                List.foldl (fn ((class : char_class, dx, dy), found) =>
                  visit (((#1 dx, #1 dy),
                          #1 (hd (#intervals class)) :: word), found))
                  (back, seen) successors
            in
              walk (front, back, seen,
                    {pair = pair, successors = successors} :: explored)
            end
      val (queue, seen) =
        visit ((start, []), ([], Redblackset.empty key_compare))
    in
      walk (queue, [], seen, [])
    end

  (* -------------------------------------------------------------------- *)
  (* The proof of an explored relation                                    *)
  (* -------------------------------------------------------------------- *)

  val relation_var =
    genvar (list_mk_fun ([reglan_ty, reglan_ty], bool))
  val left_var = genvar reglan_ty
  val right_var = genvar reglan_ty

  (* The theorem that closes a relation. *)
  fun closure_theorem relation =
    INST [mk_var ("R", type_of relation_var) |-> relation_var]
      (case relation of
         Equivalence => reglan_bisim
       | Inclusion => reglan_sim)

  (* What the closure theorem asks of a pair, at left_var and right_var: the
     condition on the empty word and on the successors by each c.  goal is
     what it asks of the successors by char_var. *)
  fun obligation relation =
    let
      val (antecedent, _) = dest_imp (concl (closure_theorem relation))
      val (vars, body) = strip_forall antecedent
      val property =
        subst [el 1 vars |-> left_var, el 2 vars |-> right_var]
          (snd (dest_imp body))
      val (c, goal) = dest_forall (snd (dest_conj property))
    in
      {property = property, goal = subst [c |-> char_var] goal}
    end

  (* The expressions of a pair may be large and a relation has many pairs, so
     the relation speaks of a variable for each normal form, defined by a
     hypothesis.  |- v = term_of r *)
  fun naming (s : session) r =
    if is_empty r then REFL none_tm
    else
      ASSUME (mk_eq (memo (#names s) ([id_of r], []) (fn () =>
                       genvar reglan_ty),
                     term_of r))

  fun name_of s r = lhs (concl (naming s r))

  (* |- the pair (x, y) is trivial or in the relation, by name *)
  fun successor_related s relation (x, y) =
    let
      val (a, b) = (name_of s x, name_of s y)
      val in_relation = list_mk_comb (relation_var, [a, b])
      val others =
        (case relation of
           Equivalence => []
         | Inclusion => [mk_eq (a, none_tm), mk_eq (b, all_tm)]) @
        [in_relation]
    in
      one_of (mk_eq (a, b), others)
        (if same x y then REFL a
         else if not (trivial relation (x, y)) then ASSUME in_relation
         else if is_empty x then REFL none_tm
         else naming s y)
    end

  (* |- ?a' b'. (a', b') is trivial or in the relation /\ derivative
     equivalences, from the successor (x, y), given for each side
     |- reglan_equiv (re_deriv c t) (term_of successor) *)
  fun witness s relation goal (x, x_th) (y, y_th) =
    let
      fun named (r, th) =
        trans th (mp reglan_eq_imp_equiv (SYM (naming s r)))
      val (a', inner) = dest_exists goal
      val inner = subst [a' |-> name_of s x] inner
    in
      EXISTS (goal, name_of s x)
        (EXISTS (inner, name_of s y)
           (LIST_CONJ [successor_related s relation (x, y), named (x, x_th),
                       named (y, y_th)]))
    end

  (* |- !c. ?a' b'. R a' b' /\ ...: one proof for each class, under the
     memberships that define it, and a case split along its intervals. *)
  fun step_theorem s relation goal
                   ({pair = (x, y), successors} : explored) =
    let
      val ranges = merge_ranges (ranges_of x, ranges_of y)
      fun class_theorem ({member, intervals}, dx : normal, dy : normal) =
        let
          val th =
            witness s relation goal (#1 dx, proof_of dx)
              (#1 dy, proof_of dy)
        in
          List.map (fn interval => (interval, member, th)) intervals
        end
      val cases =
        Lib.sort (fn (i, _, _) => fn (j, _, _) =>
                    interval_compare (i, j) <> GREATER)
          (List.concat (List.map class_theorem successors))
      (* discharge the memberships for a character of one interval *)
      fun in_interval ((lo, hi), member, th) =
        let
          val inside = char_in (lo, hi)
          fun fact (tag, bounds) prove =
            memo (#facts s) (tag :: lo :: hi :: bounds, []) prove
          val valid =
            fact (0, []) (fn () =>
              mp
                (mp reglan_char_in_valid
                   (ground_prove
                      (numSyntax.mk_leq (code_tm hi, max_code_tm))))
                (ASSUME inside))
          (* |- c is in the set, or |- it is not *)
          fun membership set =
            fact (1, List.concat (List.map (fn (a, b) => [a, b]) set))
              (fn () =>
                 if member set then
                   let
                     val (a, b) = valOf (List.find (covers lo) set)
                     val within =
                       mp
                         (mp reglan_char_in_within
                            (ground_prove
                               (mk_conj
                                  (numSyntax.mk_leq (code_tm a, code_tm lo),
                                   numSyntax.mk_leq (code_tm hi,
                                                     code_tm b)))))
                         (ASSUME inside)
                   in
                     one_of (char_in (hd set), List.map char_in (tl set))
                       within
                   end
                 else
                   let
                     fun outside (a, b) =
                       mp
                         (mp reglan_char_in_outside
                            (ground_prove
                               (mk_disj
                                  (numSyntax.mk_less (code_tm hi, code_tm a),
                                   numSyntax.mk_less (code_tm b,
                                                      code_tm lo)))))
                         (ASSUME inside)
                     fun none_of (interval, []) = outside interval
                       | none_of (interval, next :: rest) =
                           EQ_MP
                             (SYM (CONJUNCT2
                                (SPECL [char_in interval,
                                        char_set (next :: rest)]
                                   boolTheory.DE_MORGAN_THM)))
                             (CONJ (outside interval) (none_of (next, rest)))
                   in
                     none_of (hd set, tl set)
                   end)
        in
          List.foldl (fn (r, th) => PROVE_HYP (membership r) th)
            (PROVE_HYP valid th) ranges
        end
      val beyond =
        let
          val outside = ASSUME (numSyntax.mk_less (max_code_tm, char_var))
          val empty = node s Empty
          fun step z =
            MP (PART_MATCH (equiv_lhs o snd o dest_imp) reglan_deriv_beyond
                  (list_mk_comb (deriv_tm, [char_var, term_of z])))
               outside
        in
          witness s relation goal (empty, step x) (empty, step y)
        end
      fun split _ [] = raise ERR "step_theorem" "no interval"
        | split above [last as ((lo, _), _, _)] =
            DISJ_CASES (mp reglan_char_in_split_last above)
              (in_interval last) beyond
        | split above ((first as ((lo, hi), _, _)) :: rest) =
            let
              val next = code_tm (hi + 1)
              val cut =
                mp
                  (mp reglan_char_in_split
                     (ground_prove
                        (mk_eq (numSyntax.mk_plus
                                  (code_tm hi, numSyntax.term_of_int 1),
                                next))))
                  above
              val later = ASSUME (numSyntax.mk_leq (next, char_var))
            in
              DISJ_CASES cut (in_interval first) (split later rest)
            end
    in
      GEN char_var
        (split (SPEC char_var arithmeticTheory.ZERO_LESS_EQ) cases)
    end

  (* |- left_var and right_var name the pair ==> the obligation, assuming the
     relation on successors *)
  fun pair_case s relation (explored as {pair = (x, y), ...} : explored) =
    let
      val {property, goal} = obligation relation
      val at_pair = [left_var |-> term_of x, right_var |-> term_of y]
      val (empty_word, _) = dest_conj (subst at_pair property)
      val x_th = nullable_thm x
      val y_th = nullable_thm y
      val first =
        case relation of
          Equivalence => TRANS x_th (SYM y_th)
        | Inclusion =>
            let val (p, q) = dest_imp empty_word
            in
              if nullable x then DISCH p (EQT_ELIM y_th)
              else DISCH p (CONTR q (EQ_MP x_th (ASSUME p)))
            end
      val th =
        CONJ first
          (step_theorem s relation (subst at_pair goal) explored)
      val condition =
        mk_conj (mk_eq (left_var, name_of s x),
                 mk_eq (right_var, name_of s y))
      val (a_eq, b_eq) = CONJ_PAIR (ASSUME condition)
      val a = genvar reglan_ty
      val b = genvar reglan_ty
      val th =
        SUBST [a |-> SYM (TRANS a_eq (naming s x)),
               b |-> SYM (TRANS b_eq (naming s y))]
          (subst [left_var |-> a, right_var |-> b] property) th
    in
      (pair_key (x, y), DISCH condition th)
    end

  (* The relation is a disjunction of conditions on (a, b). *)
  datatype cases =
      Case of thm                      (* |- condition ==> property a b *)
    | Cases of cases * cases

  fun cases_theorem (Case th) = th
    | cases_theorem (Cases (l, r)) =
        let
          val left = cases_theorem l
          val right = cases_theorem r
          val condition =
            mk_disj (fst (dest_imp (concl left)), fst (dest_imp (concl right)))
        in
          DISCH condition
            (DISJ_CASES (ASSUME condition) (UNDISCH left) (UNDISCH right))
        end

  (* A balanced tree, so that reaching a case takes logarithmically many
     steps.  Each case comes with the path to it: true is the left side. *)
  fun balance [(key, th)] = (Case th, [(key, [])])
    | balance items =
        let
          val half = length items div 2
          val (l, left) = balance (List.take (items, half))
          val (r, right) = balance (List.drop (items, half))
          fun under side = List.map (fn (key, path) => (key, side :: path))
        in
          (Cases (l, r), under true left @ under false right)
        end

  fun inject condition [] th = th
    | inject condition (side :: path) th =
        let val (l, r) = dest_disj condition
        in
          if side then DISJ1 (inject l path th) r
          else DISJ2 l (inject r path th)
        end

  (* The relation made of the explored pairs: |- condition ==> obligation,
     with the path to the case of each pair in the condition. *)
  fun relation_cases s relation explored =
    let
      (* a relation without pairs *)
      fun none () =
        [(([], []),
          DISCH F (CONTR (#property (obligation relation)) (ASSUME F)))]
      val cases =
        case explored of
          [] => none ()
        | _ => List.map (pair_case s relation) explored
      val (tree, paths) = balance cases
    in
      (cases_theorem tree,
       List.foldl (fn ((key, path), table) =>
         Redblackmap.insert (table, key, path))
         (Redblackmap.mkDict key_compare) paths)
    end

  (* The names in the conclusion and in the hypotheses are defined by
     hypotheses: replace all of them at once.  A name in the conclusion may
     not occur in any pair. *)
  fun expand_names s used th =
    let
      val th =
        List.foldl (fn (r, th) =>
          if is_empty r then th else ADD_ASSUM (concl (naming s r)) th)
          th used
      val definitions = List.map dest_eq (hyp th)
      val th = INST (List.map (op |->) definitions) th
    in
      List.foldl (fn ((_, tm), th) => PROVE_HYP (REFL tm) th) th definitions
    end

  (* Explore the pairs reachable from the start pair, then apply the closure
     theorem to the relation made of them: the theorem of the decision, in
     the normal forms of the start pair. *)
  fun relate s relation (start as (x0, y0)) =
    let
      val explored = explore s relation start
      val (closed, paths) = relation_cases s relation explored
      val condition = fst (dest_imp (concl closed))
      val relation_tm = list_mk_abs ([left_var, right_var], condition)
      (* The relation stays a variable, so that the assumptions about it stay
         small; only this assumption mentions its value. *)
      val defined = ASSUME (mk_eq (relation_var, relation_tm))
      (* |- R a b = the condition at a and b *)
      fun unfold (a, b) =
        CONV_RULE (RHS_CONV LIST_BETA_CONV) (AP_THM (AP_THM defined a) b)
      (* discharge the assumption that the pair is in the relation *)
      fun discharge ({pair = (x, y), ...} : explored, th) =
        let
          val (a, b) = (name_of s x, name_of s y)
          val unfolded = unfold (a, b)
          val member =
            inject (rhs (concl unfolded))
              (Redblackmap.find (paths, pair_key (x, y)))
              (CONJ (REFL a) (REFL b))
        in
          PROVE_HYP (EQ_MP (SYM unfolded) member) th
        end
      val premise =
        let
          val applied =
            list_mk_comb (relation_var, [left_var, right_var])
          val th =
            MP closed (EQ_MP (unfold (left_var, right_var)) (ASSUME applied))
        in
          GENL [left_var, right_var] (DISCH applied th)
        end
      val conclusion =
        SPECL [name_of s x0, name_of s y0]
          (MP (closure_theorem relation) premise)
      val result = MP conclusion (successor_related s relation start)
      val result = List.foldl discharge result explored
      val result =
        PROVE_HYP (REFL relation_tm)
          (INST [relation_var |-> relation_tm] result)
    in
      expand_names s [x0, y0] result
    end

  (* -------------------------------------------------------------------- *)
  (* Entry points                                                         *)
  (* -------------------------------------------------------------------- *)

  fun normal_conv tm = proof_of (convert (new_session ()) tm)

  fun equiv_prove (r, t) =
    let
      val s = new_session ()
      val x = convert s r
      val y = convert s t
      val th = relate s Equivalence (#1 x, #1 y)
    in
      trans (proof_of x)
        (trans th (mp reglan_equiv_sym (proof_of y)))
    end

  fun subset_prove (r, t) =
    let
      val s = new_session ()
      val x = convert s r
      val y = convert s t
      val th = relate s Inclusion (#1 x, #1 y)
      val u =
        variant (free_varsl [r, t])
          (mk_var ("u", listSyntax.mk_list_type numSyntax.num))
      fun semantics p =
        SPEC u (PURE_ONCE_REWRITE_RULE [reglan_equiv_def] (proof_of p))
      val x_th = semantics x
      val assumption = lhs (concl x_th)
      val step = MP (SPEC u th) (EQ_MP x_th (ASSUME assumption))
    in
      GEN u (DISCH assumption (EQ_MP (SYM (semantics y)) step))
    end

  fun member_conv tm =
    let
      val (head, args) = strip_comb tm
      val (string, regex) =
        case args of
          [string, regex] =>
            if same_const head in_re_tm then (string, regex)
            else raise ERR "member_conv" "not a membership"
        | _ => raise ERR "member_conv" "not a membership"
      val s = new_session ()
      val start = convert s regex
      val (codes, rep) = literal string
      (* |- smt_in_re string regex = re_lang x codes *)
      val opening =
        CONV_RULE (RHS_CONV (RAND_CONV (REWR_CONV rep)))
          (PART_MATCH lhs smt_in_re_rep tm)
      val opening =
        TRANS opening
          (PART_MATCH lhs
             (SPEC_ALL (PURE_ONCE_REWRITE_RULE [reglan_equiv_def]
                          (proof_of start)))
             (rhs (concl opening)))
      (* |- the derivative of x by the character code is d *)
      fun concrete x code =
        let
          val member = List.exists (covers code)
          val d = deriv s member x
          val instance =
            INST [char_var |-> code_tm code] (proof_of d)
          fun discharge (hypothesis, th) =
            PROVE_HYP
              (EQT_ELIM
                 ((PURE_REWRITE_CONV [reglan_char_in_def] THENC
                   reduceLib.REDUCE_CONV) hypothesis)) th
        in
          (#1 d, List.foldl discharge instance (hyp instance))
        end
      fun run (x, [], th) =
            TRANS th
              (TRANS (SYM (INST [expression_var |-> term_of x]
                             re_nullable_lang))
                 (nullable_thm x))
        | run (x, code :: rest, th) =
            let
              val (y, step) = concrete x code
              val move = mp reglan_lang_step step
            in
              run (y, rest,
                   TRANS th (PART_MATCH lhs move (rhs (concl th))))
            end
    in
      run (#1 start, codes, opening)
    end

end
