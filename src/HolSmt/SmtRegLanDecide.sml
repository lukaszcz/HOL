(* Copyright (c) 2026 The HOL4 contributors. *)

(* Regular expressions are mirrored in a private datatype of hash-consed normal
   forms.  Its constructors apply the laws that identify derivatives:
   concatenations nest to the right and never have a union on their left,
   unions and intersections are sorted and without duplicates.  Modulo those
   laws an expression has only finitely many derivatives (Brzozowski), so
   exploring derivatives ends without any bound on their number.

   Exploration builds no theorems: each normal form carries a suspended proof,
   which is forced only for results that a theorem needs. *)

structure SmtRegLanDecide :> SmtRegLanDecide =
struct

  open HolKernel boolLib
  open smtstringTheory

  val ERR = Feedback.mk_HOL_ERR "SmtRegLanDecide"

  (* The largest SMT-LIB code point. *)
  val max_code = 196607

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

  val char_var = mk_var ("c", numSyntax.num)

  val code_tm = numSyntax.term_of_int
  val max_code_tm = code_tm max_code

  fun mk_string codes =
    mk_comb (string_tm, listSyntax.mk_list (codes, numSyntax.num))

  fun mk_range_tm (a, b) =
    list_mk_comb (range_tm, [mk_string [code_tm a], mk_string [code_tm b]])

  (* A ground formula over numerals. *)
  fun ground_prove tm = EQT_ELIM (reduceLib.REDUCE_CONV tm)

  (* -------------------------------------------------------------------- *)
  (* Equivalence steps                                                    *)
  (* -------------------------------------------------------------------- *)

  fun equiv_lhs tm = rand (rator tm)

  fun refl tm = INST [``r : reglan`` |-> tm] reglan_equiv_refl

  fun trans th1 th2 = MATCH_MP reglan_equiv_trans (CONJ th1 th2)

  (* A law |- reglan_equiv l r, or one with a single antecedent, instantiated
     so that l is the given term. *)
  fun rewr law tm = PART_MATCH equiv_lhs law tm

  fun apply law tm premises =
    MATCH_MP (PART_MATCH (equiv_lhs o snd o dest_imp) law tm)
      (LIST_CONJ premises)

  fun cong2 law th1 th2 = MATCH_MP law (CONJ th1 th2)

  (* -------------------------------------------------------------------- *)
  (* Normal forms                                                         *)
  (* -------------------------------------------------------------------- *)

  type interval = int * int

  datatype re =
    Re of {id : int, shape : shape, term : term, nullable : bool,
           (* the character sets that a derivative depends on *)
           ranges : interval list,
           nullable_thm : thm Susp.susp}
  and shape =
      Empty
    | Universal
    | Nil                              (* the empty word only *)
    | Range of int * int               (* one character *)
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
  fun ranges_of (Re {ranges, ...}) = ranges
  fun nullable_thm (Re {nullable_thm, ...}) = Susp.force nullable_thm

  fun same r s = id_of r = id_of s
  fun is_empty r = case shape_of r of Empty => true | _ => false

  (* A normal form together with the proof that it is equivalent to the
     expression it was built from. *)
  type normal = re * thm Susp.susp

  fun proved (r, p) = (r, Susp.delay p)
  fun proof_of ((_, p) : normal) = Susp.force p
  fun unchanged r = proved (r, fn () => refl (term_of r))
  fun by_law (r, law, tm) = proved (r, fn () => rewr law tm)

  fun is_number m n = Arbnum.compare (m, n) = EQUAL

  val interval_compare = Lib.pair_compare (Int.compare, Int.compare)

  fun merge_ranges ([], rs) = rs
    | merge_ranges (rs, []) = rs
    | merge_ranges (all_r as r :: rs, all_s as s :: ss) =
        case interval_compare (r, s) of
          LESS => r :: merge_ranges (rs, all_s)
        | GREATER => s :: merge_ranges (all_r, ss)
        | EQUAL => r :: merge_ranges (rs, ss)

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
     (* concatenations, unions and intersections of two normal forms *)
     pairs : (key, normal) Redblackmap.dict ref,
     (* derivatives, keyed by membership in the character sets *)
     derivs : (key, normal) Redblackmap.dict ref,
     converted : (term, normal) Redblackmap.dict ref}

  fun new_session () : session =
    {nodes = ref (Redblackmap.mkDict key_compare),
     pairs = ref (Redblackmap.mkDict key_compare),
     derivs = ref (Redblackmap.mkDict key_compare),
     converted = ref (Redblackmap.mkDict Term.compare)}

  fun memo table key compute =
    case Redblackmap.peek (!table, key) of
      SOME value => value
    | NONE =>
        let val value = compute ()
        in table := Redblackmap.insert (!table, key, value); value end

  fun nullability tm children () =
    (PURE_ONCE_REWRITE_CONV [re_nullable_def] THENC
     PURE_REWRITE_CONV (REFL_CLAUSE :: List.map nullable_thm children) THENC
     reduceLib.REDUCE_CONV) (mk_comb (nullable_tm, tm))

  fun node (s : session) shape =
    memo (#nodes s) (key_of shape) (fn () =>
      let
        fun app1 c r = mk_comb (c, term_of r)
        fun app2 c (r, t) = list_mk_comb (c, [term_of r, term_of t])
        val (tm, empty_word, ranges, children) =
          case shape of
            Empty => (none_tm, false, [], [])
          | Universal => (all_tm, true, [], [])
          | Nil => (mk_comb (to_re_tm, mk_string []), true, [], [])
          | Range (a, b) =>
              (if a = 0 andalso b = max_code then allchar_tm
               else mk_range_tm (a, b), false, [(a, b)], [])
          | Concat (r, t) =>
              (app2 concat_tm (r, t), nullable r andalso nullable t,
               if nullable r then merge_ranges (ranges_of r, ranges_of t)
               else ranges_of r, [r, t])
          | Union (r, t) =>
              (app2 union_tm (r, t), nullable r orelse nullable t,
               merge_ranges (ranges_of r, ranges_of t), [r, t])
          | Inter (r, t) =>
              (app2 inter_tm (r, t), nullable r andalso nullable t,
               merge_ranges (ranges_of r, ranges_of t), [r, t])
          | Comp r =>
              (app1 comp_tm r, not (nullable r), ranges_of r, [r])
          | Star r => (app1 star_tm r, true, ranges_of r, [r])
          | Loop (r, i, n) =>
              (list_mk_comb (loop_tm,
                 [term_of r, numSyntax.mk_numeral i, numSyntax.mk_numeral n]),
               is_number Arbnum.zero i orelse nullable r, ranges_of r, [r])
      in
        Re {id = Redblackmap.numItems (!(#nodes s)), shape = shape, term = tm,
            nullable = empty_word, ranges = ranges,
            nullable_thm = Susp.delay (nullability tm children)}
      end)

  (* -------------------------------------------------------------------- *)
  (* Constructors                                                         *)
  (* -------------------------------------------------------------------- *)

  (* Union and intersection are the two instances of one semilattice. *)
  type semilattice =
    {tag : int, operator : term, join : re * re -> shape,
     split : re -> re * re option, unit : shape, zero : shape,
     cong : thm, assoc : thm, comm : thm, left_comm : thm, idem : thm,
     absorb_left : thm, absorb_right : thm, merge : thm,
     unit_left : thm, unit_right : thm, zero_left : thm, zero_right : thm}

  val union_lattice : semilattice =
    {tag = 0, operator = union_tm, join = Union,
     split = fn r =>
       case shape_of r of Union (h, t) => (h, SOME t) | _ => (r, NONE),
     unit = Empty, zero = Universal,
     cong = reglan_union_equiv, assoc = reglan_equiv_union_assoc,
     comm = reglan_equiv_union_comm,
     left_comm = reglan_equiv_union_left_comm,
     idem = reglan_equiv_union_idem,
     absorb_left = reglan_equiv_union_absorb_left,
     absorb_right = reglan_equiv_union_absorb_right,
     merge = reglan_equiv_union_merge,
     unit_left = reglan_equiv_union_none_left,
     unit_right = reglan_equiv_union_none_right,
     zero_left = reglan_equiv_union_universal_left,
     zero_right = reglan_equiv_union_universal_right}

  val inter_lattice : semilattice =
    {tag = 1, operator = inter_tm, join = Inter,
     split = fn r =>
       case shape_of r of Inter (h, t) => (h, SOME t) | _ => (r, NONE),
     unit = Universal, zero = Empty,
     cong = reglan_inter_equiv, assoc = reglan_equiv_inter_assoc,
     comm = reglan_equiv_inter_comm,
     left_comm = reglan_equiv_inter_left_comm,
     idem = reglan_equiv_inter_idem,
     absorb_left = reglan_equiv_inter_absorb_left,
     absorb_right = reglan_equiv_inter_absorb_right,
     merge = reglan_equiv_inter_merge,
     unit_left = reglan_equiv_inter_universal_left,
     unit_right = reglan_equiv_inter_universal_right,
     zero_left = reglan_equiv_inter_none_left,
     zero_right = reglan_equiv_inter_none_right}

  (* The union or intersection of two normal forms: a merge of their sorted
     member lists. *)
  fun combine s (lattice : semilattice) (x, y) : normal =
    memo (#pairs s) ([#tag lattice, id_of x, id_of y], []) (fn () =>
      let
        fun mk (a, b) = list_mk_comb (#operator lattice, [a, b])
        val raw = mk (term_of x, term_of y)
        val unit = node s (#unit lattice)
        val zero = node s (#zero lattice)
        fun law (r, th) = by_law (r, th, raw)
        (* h joined to the result of merging the rest, after the step *)
        fun below step h (rest, rest') =
          let val tail as (m, _) = combine s lattice (rest, rest')
          in
            proved (node s (#join lattice (h, m)), fn () =>
              trans (rewr step raw)
                (cong2 (#cong lattice) (refl (term_of h)) (proof_of tail)))
          end
      in
        if same x unit then law (y, #unit_left lattice)
        else if same y unit then law (x, #unit_right lattice)
        else if same x zero then law (zero, #zero_left lattice)
        else if same y zero then law (zero, #zero_right lattice)
        else
          let
            val (hx, tx) = #split lattice x
            val (hy, ty) = #split lattice y
          in
            case Int.compare (id_of hx, id_of hy) of
              LESS =>
                (case tx of
                   NONE => unchanged (node s (#join lattice (x, y)))
                 | SOME tx => below (#assoc lattice) hx (tx, y))
            | GREATER =>
                (case ty of
                   NONE => law (node s (#join lattice (y, x)), #comm lattice)
                 | SOME ty => below (#left_comm lattice) hy (x, ty))
            | EQUAL =>
                (case (tx, ty) of
                   (NONE, NONE) => law (x, #idem lattice)
                 | (NONE, SOME _) => law (y, #absorb_left lattice)
                 | (SOME _, NONE) => law (x, #absorb_right lattice)
                 | (SOME tx, SOME ty) => below (#merge lattice) hx (tx, ty))
          end
      end)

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

  fun range s (a, b) : normal =
    let
      val raw = mk_range_tm (a, b)
      fun bound c = numSyntax.mk_leq (code_tm c, max_code_tm)
    in
      if b < a then
        proved (node s Empty, fn () =>
          MATCH_MP reglan_equiv_range_reversed
            (ground_prove
               (list_mk_conj
                  [numSyntax.mk_less (code_tm b, code_tm a), bound a,
                   bound b])))
      else if a = 0 andalso b = max_code then
        by_law (node s (Range (a, b)), reglan_equiv_range_full, raw)
      else unchanged (node s (Range (a, b)))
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
        proved (node s Nil, fn () => MATCH_MP reglan_equiv_to_re_nil rep)
    | c :: rest =>
        let
          val cons = MATCH_MP reglan_equiv_to_re_cons rep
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
                (CONJUNCT1 (MATCH_MP reglan_equiv_range_literal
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
    in
      case shape_of x of
        Empty => law (x, reglan_deriv_none)
      | Universal =>
          proved (x, fn () => apply reglan_deriv_universal raw
                                [ASSUME valid_char])
      | Nil => law (node s Empty, reglan_deriv_to_re_nil)
      | Range (a, b) =>
          let
            val full = a = 0 andalso b = max_code
            val inside = member (a, b)
            fun bound c =
              ground_prove (numSyntax.mk_leq (code_tm c, max_code_tm))
          in
            proved (node s (if inside then Nil else Empty), fn () =>
              if full andalso inside then
                apply reglan_deriv_allchar raw [ASSUME valid_char]
              else if inside then
                apply reglan_deriv_range_in raw
                  [bound a, bound b, ASSUME valid_char,
                   ASSUME (char_in (a, b))]
              else
                apply reglan_deriv_range_out raw
                  [bound a, bound b, ASSUME (mk_neg (char_in (a, b)))])
          end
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
                         (numSyntax.mk_minus (num i, numSyntax.term_of_int 1),
                          num k)),
                    proof_of p])
                (cong2 reglan_concat_equiv (refl (term_of (#1 p)))
                   (proof_of rest)))
          end
    end

  (* -------------------------------------------------------------------- *)
  (* Entry points                                                         *)
  (* -------------------------------------------------------------------- *)

  fun normal_conv tm = proof_of (convert (new_session ()) tm)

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
          fun member (a, b) = a <= code andalso code <= b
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
              (TRANS (SYM (INST [``r : reglan`` |-> term_of x]
                             re_nullable_lang))
                 (nullable_thm x))
        | run (x, code :: rest, th) =
            let
              val (y, step) = concrete x code
              val move = MATCH_MP reglan_lang_step step
            in
              run (y, rest,
                   TRANS th (PART_MATCH lhs move (rhs (concl th))))
            end
    in
      run (#1 start, codes, opening)
    end

end
