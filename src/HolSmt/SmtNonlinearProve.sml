(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtNonlinearProve :> SmtNonlinearProve =
struct

  open boolLib

  val ERR = Feedback.mk_HOL_ERR "SmtNonlinearProve"

  (* ---------------------------------------------------------------------- *)
  (* Polynomials over atoms, with rational coefficients                     *)
  (* ---------------------------------------------------------------------- *)

  (* A monomial is the sorted list of its atoms, with multiplicity; a
     polynomial has no zero coefficient.  An atom is a term of type real;
     an integer term [a] is the atom [real_of_int a]. *)
  type monomial = int list
  type poly = (monomial, Arbrat.rat) Redblackmap.dict

  val compare_monomial = List.collate Int.compare
  val zero_poly : poly = Redblackmap.mkDict compare_monomial

  fun compare_term (m, c) (n, d) =
    case compare_monomial (m, n) of
      EQUAL => Arbrat.compare (c, d)
    | order => order

  (* a total order on polynomials *)
  fun compare_poly (p : poly, q : poly) =
    List.collate (fn (s, t) => compare_term s t)
      (Redblackmap.listItems p, Redblackmap.listItems q)

  fun same (p, q) = compare_poly (p, q) = EQUAL

  fun is_zero q = Arbrat.compare (q, Arbrat.zero) = EQUAL
  fun is_negative q = Arbrat.< (q, Arbrat.zero)

  fun add_monomial (p : poly, m, c) =
    case Redblackmap.peek (p, m) of
      NONE => if is_zero c then p else Redblackmap.insert (p, m, c)
    | SOME c' =>
        let val s = Arbrat.+ (c, c')
        in
          if is_zero s then #1 (Redblackmap.remove (p, m))
          else Redblackmap.insert (p, m, s)
        end

  fun padd (p : poly, q) =
    Redblackmap.foldl (fn (m, c, r) => add_monomial (r, m, c)) p q

  fun pscale k (p : poly) : poly =
    if is_zero k then zero_poly
    else Redblackmap.transform (fn c => Arbrat.* (k, c)) p

  val pneg = pscale (Arbrat.negate Arbrat.one)
  fun psub (p, q) = padd (p, pneg q)
  fun pconst c = add_monomial (zero_poly, [], c)

  fun merge ([], n) = n
    | merge (m, []) = m
    | merge (m as x :: m', n as y :: n') =
        if x <= (y:int) then x :: merge (m', n) else y :: merge (m, n')

  fun pmul (p : poly, q : poly) =
    Redblackmap.foldl (fn (m, c, r) =>
      Redblackmap.foldl (fn (m', c', r') =>
        add_monomial (r', merge (m, m'), Arbrat.* (c, c'))) r q) zero_poly p

  fun ppow (p, n) =
    let
      fun square (p, exponent, result) =
        let
          val (half, parity) = Arbnum.divmod (exponent, Arbnum.two)
          val result = if parity = Arbnum.zero then result
                       else pmul (result, p)
        in
          if half = Arbnum.zero then result
          else square (pmul (p, p), half, result)
        end
    in square (p, n, pconst Arbrat.one) end

  (* [SOME c] if [p] is the constant [c] *)
  fun constant (p : poly) =
    case Redblackmap.listItems p of
      [] => SOME Arbrat.zero
    | [([], c)] => SOME c
    | _ => NONE

  fun coefficient (p : poly, m) =
    Option.getOpt (Redblackmap.peek (p, m), Arbrat.zero)

  (* ---------------------------------------------------------------------- *)
  (* The atoms of one proof                                                 *)
  (* ---------------------------------------------------------------------- *)

  type instance = (Term.term, Term.term) Redblackmap.dict
  type int_normal_form = Thm.thm * Term.term * instance

  val push_injection = Rewrite.GEN_REWRITE_CONV Lib.I Rewrite.empty_rewrites
    [intrealTheory.real_of_int_add, intrealTheory.real_of_int_sub,
     intrealTheory.real_of_int_neg, intrealTheory.real_of_int_mul,
     intrealTheory.real_of_int_num, HolSmtTheory.real_of_int_pow]

  fun new_cast_normalizer () =
    let
      val operands = SmtReplayCanon.new_pointer_table ()
      fun node visit t =
        if intrealSyntax.is_real_of_int t then
          SmtPointerTable.memo operands (Term.rand t) (fn () =>
            case Lib.total push_injection t of
              NONE => NONE
            | SOME equation =>
                SOME (case visit (boolSyntax.rhs (Thm.concl equation)) of
                    NONE => equation
                  | SOME next => Thm.TRANS equation next))
        else NONE
      val rewrite = SmtReplayCanon.new_shared_rewriter_with_binders
        SmtReplayCanon.shared_binder SmtReplayTermBridge.exact_left
        {whole = fn _ => fn _ => NONE, node = node}
    in fn tm =>
      case rewrite tm of SOME equation => equation | NONE => Thm.REFL tm
    end

  type atoms =
    {order : Term.term * Term.term -> order,
     ids : (Term.term, int) Redblackmap.dict ref,
     terms : (int, Term.term) Redblackmap.dict ref,
     int_polys : (Term.term, poly) Redblackmap.dict ref,
     real_polys : (Term.term, poly) Redblackmap.dict ref,
     (* the variables of [int_poly_conv] *)
     leaves : (Term.term, Term.term) Redblackmap.dict ref,
     int_normal_forms : int_normal_form SmtPointerTable.table,
     push_casts : Conv.conv,
     mixed : bool}

  fun new_atoms mixed : atoms =
    let val order = SmtSkeletonProve.new_semantic_order () in
      {order = order,
       ids = ref (Redblackmap.mkDict order),
       terms = ref (Redblackmap.mkDict Int.compare),
       int_polys = ref (Redblackmap.mkDict order),
       real_polys = ref (Redblackmap.mkDict order),
       leaves = ref (Redblackmap.mkDict order),
       int_normal_forms = SmtReplayCanon.new_pointer_table (),
       push_casts = new_cast_normalizer (), mixed = mixed}
    end

  fun atom ({ids, terms, ...} : atoms) tm =
    let
      val id =
        case Redblackmap.peek (!ids, tm) of
          SOME id => id
        | NONE =>
            let val id = Redblackmap.numItems (!ids)
            in
              ids := Redblackmap.insert (!ids, tm, id);
              terms := Redblackmap.insert (!terms, id, tm);
              id
            end
    in
      Redblackmap.insert (zero_poly, [id], Arbrat.one)
    end

  fun atom_term ({terms, ...} : atoms) id = Redblackmap.find (!terms, id)

  fun binary dest tm = SOME (dest tm) handle Feedback.HOL_ERR _ => NONE

  fun memo table compute tm =
    case Redblackmap.peek (!table, tm) of
      SOME p => p
    | NONE =>
        let val p = compute tm
        in table := Redblackmap.insert (!table, tm, p); p end

  val literal_exponent = Lib.total numSyntax.dest_numeral

  (* The polynomial of an integer term, over [real_of_int] atoms. *)
  fun int_poly (atoms : atoms) tm =
    let
      val recur = int_poly atoms
      fun opaque () = atom atoms (intrealSyntax.mk_real_of_int tm)
      fun compute _ =
        if intSyntax.is_int_literal tm then
          pconst (Arbrat.fromAInt (intSyntax.int_of_term tm))
        else case binary intSyntax.dest_plus tm of
          SOME (a, b) => padd (recur a, recur b)
        | NONE => case binary intSyntax.dest_minus tm of
          SOME (a, b) => psub (recur a, recur b)
        | NONE => case binary intSyntax.dest_mult tm of
          SOME (a, b) => pmul (recur a, recur b)
        | NONE =>
          if intSyntax.is_negated tm then
            pneg (recur (intSyntax.dest_negated tm))
          else case binary intSyntax.dest_exp tm of
            SOME (a, n) =>
              (case literal_exponent n of
                 SOME n => ppow (recur a, n)
               | NONE => opaque ())
          | NONE => opaque ()
    in
      memo (#int_polys atoms) compute tm
    end

  (* The polynomial of a real term. *)
  fun real_poly (atoms : atoms) tm =
    let
      val recur = real_poly atoms
      fun opaque () = atom atoms tm
      fun by_constant a k =
        case constant (recur k) of
          SOME c =>
            if is_zero c then opaque ()
            else pscale (Arbrat.inv c) (recur a)
        | NONE => opaque ()
      fun compute _ =
        if realSyntax.is_real_literal tm then
          pconst (Arbrat.fromAInt (realSyntax.int_of_term tm))
        else case binary realSyntax.dest_plus tm of
          SOME (a, b) => padd (recur a, recur b)
        | NONE => case binary realSyntax.dest_minus tm of
          SOME (a, b) => psub (recur a, recur b)
        | NONE => case binary realSyntax.dest_mult tm of
          SOME (a, b) => pmul (recur a, recur b)
        | NONE => case binary realSyntax.dest_div tm of
          SOME (a, b) => by_constant a b
        | NONE =>
          if realSyntax.is_negated tm then
            pneg (recur (realSyntax.dest_negated tm))
          else if realSyntax.is_inv tm then
            (case constant (recur (realSyntax.dest_inv tm)) of
               SOME c =>
                 if is_zero c then opaque () else pconst (Arbrat.inv c)
             | NONE => opaque ())
          else if intrealSyntax.is_real_of_int tm then
            int_poly atoms (intrealSyntax.dest_real_of_int tm)
          else case binary realSyntax.dest_pow tm of
            SOME (a, n) =>
              (case literal_exponent n of
                 SOME n => ppow (recur a, n)
               | NONE => opaque ())
          | NONE => opaque ()
    in
      memo (#real_polys atoms) compute tm
    end

  (* A real term for [p]; [rename] replaces one atom. *)
  fun poly_term atoms rename (p : poly) =
    let
      fun monomial (m, c) =
        let
          val factors = List.map (fn a => rename a (atom_term atoms a)) m
          val c = RealArith.term_of_rat c
        in
          List.foldl (fn (u, v) => realSyntax.mk_mult (v, u)) c factors
        end
    in
      case List.map monomial (Redblackmap.listItems p) of
        [] => RealArith.term_of_rat Arbrat.zero
      | t :: ts => List.foldl (fn (u, v) => realSyntax.mk_plus (v, u)) t ts
    end

  (* ---------------------------------------------------------------------- *)
  (* Facts [0 <= p] and [0 < p]                                             *)
  (* ---------------------------------------------------------------------- *)

  (* [proof ()] is |- 0 <= e or |- 0 < e, where [e] normalises to [poly].
     Only the facts of a certificate are ever proved. *)
  type fact = {poly : poly, strict : bool, proof : unit -> Thm.thm}

  (* All variables of these closed rules are fixed by their premise.
     Match the conclusion of the premise theorem without opening its
     hypotheses, which may contain a shared formula for the whole branch. *)
  fun apply_rule lemma theorem =
    let val rule = Drule.PART_MATCH (#1 o boolSyntax.dest_imp)
      lemma (Thm.concl theorem)
    in Thm.MP rule theorem end

  fun conj_mp lemma a b = apply_rule lemma (Thm.CONJ a b)

  val poly_conv = SmtReplayCanon.real_poly_conv

  (* |- s = t, for terms with the same polynomial normal form *)
  fun same_poly (s, t) =
    Thm.TRANS (poly_conv s) (Thm.SYM (poly_conv t))

  (* replace the right-hand side [e] of |- 0 <= e *)
  fun replace_bound theorem equation =
    Thm.EQ_MP (Thm.AP_TERM (Term.rator (Thm.concl theorem)) equation) theorem

  fun bound theorem = Term.rand (Thm.concl theorem)

  fun rand_rand conv = Conv.CONV_RULE (Conv.RAND_CONV conv)

  val real_sub_le = Library.specialised_law realTheory.REAL_SUB_LE
  val real_sub_lt = Library.specialised_law realTheory.REAL_SUB_LT
  val int_le_real = Library.specialised_law HolSmtTheory.smt_int_le_real
  val int_lt_real = Library.specialised_law HolSmtTheory.smt_int_lt_real
  val int_eq_le = Library.specialised_law HolSmtTheory.smt_int_eq_le
  val real_le_antisym = Library.specialised_law realTheory.REAL_LE_ANTISYM
  val real_not_le = Library.specialised_law realTheory.REAL_NOT_LE
  val real_not_lt = Library.specialised_law realTheory.REAL_NOT_LT
  val int_not_le = Library.specialised_law integerTheory.INT_NOT_LE
  val int_not_lt = Library.specialised_law integerTheory.INT_NOT_LT

  (* The facts of one arithmetic literal |- l: [NONE] if [l] is no
     comparison of numbers. *)
  fun literal_facts (atoms : atoms) theorem : fact list option =
    let
      val concl = Thm.concl theorem
      fun real_fact strict (small, large) proof =
        {poly = psub (real_poly atoms large, real_poly atoms small),
         strict = strict, proof = if #mixed atoms then
           fn () => rand_rand (#push_casts atoms) (proof ()) else proof}
      fun int_fact strict (small, large) proof =
        {poly = psub (psub (int_poly atoms large, int_poly atoms small),
                      pconst (if strict then Arbrat.one else Arbrat.zero)),
         strict = false, proof = proof}
      (* |- small <= large or |- small < large *)
      fun comparison theorem =
        let val concl = Thm.concl theorem in
          if realSyntax.is_leq concl then
            let val (a, b) = realSyntax.dest_leq concl in
              SOME [real_fact false (a, b) (fn () =>
                Thm.EQ_MP (Thm.SYM (Library.law_specl real_sub_le [b, a]))
                  theorem)]
            end
          else if realSyntax.is_less concl then
            let val (a, b) = realSyntax.dest_less concl in
              SOME [real_fact true (a, b) (fn () =>
                Thm.EQ_MP (Thm.SYM (Library.law_specl real_sub_lt [b, a]))
                  theorem)]
            end
          else if intSyntax.is_leq concl then
            let val operands as (a, b) = intSyntax.dest_leq concl in
              SOME [int_fact false operands (fn () =>
                rand_rand (#push_casts atoms) (SmtReplayTermBridge.match_mp
                  (Library.law_specl int_le_real [a, b]) theorem))]
            end
          else if intSyntax.is_less concl then
            let val operands as (a, b) = intSyntax.dest_less concl in
              SOME [int_fact true operands (fn () =>
                rand_rand (#push_casts atoms) (SmtReplayTermBridge.match_mp
                  (Library.law_specl int_lt_real [a, b]) theorem))]
            end
          else NONE
        end
      fun both (l, r) = SOME (Option.valOf l @ Option.valOf r)
      fun equation (a, b) =
        if Term.type_of a = intSyntax.int_ty then
          let
            val (l, r) = Drule.CONJ_PAIR
              (SmtReplayTermBridge.match_mp
                (Library.law_specl int_eq_le [a, b]) theorem)
          in both (comparison l, comparison r) end
        else if Term.type_of a = realSyntax.real_ty then
          let
            val (l, r) = Drule.CONJ_PAIR (Thm.EQ_MP
              (Thm.SYM (Library.law_specl real_le_antisym [a, b]))
              theorem)
          in both (comparison l, comparison r) end
        else NONE
      fun negation atom =
        let
          fun flip lemma (a, b) =
            comparison (Thm.EQ_MP (Library.law_specl lemma [a, b]) theorem)
        in
          if realSyntax.is_leq atom then
            flip real_not_le (realSyntax.dest_leq atom)
          else if realSyntax.is_less atom then
            flip real_not_lt (realSyntax.dest_less atom)
          else if intSyntax.is_leq atom then
            flip int_not_le (intSyntax.dest_leq atom)
          else if intSyntax.is_less atom then
            flip int_not_lt (intSyntax.dest_less atom)
          else NONE
        end
    in
      if boolSyntax.is_neg concl then negation (boolSyntax.dest_neg concl)
      else if boolSyntax.is_eq concl then
        equation (boolSyntax.dest_eq concl)
      else comparison theorem
    end

  fun weak_bound (theorem, strict) =
    if strict then apply_rule realTheory.REAL_LT_IMP_LE theorem else theorem

  fun multiply_bounds ((a, sa), (b, sb)) =
    if sa andalso sb then (conj_mp realTheory.REAL_LT_MUL a b, true)
    else (conj_mp realTheory.REAL_LE_MUL
      (weak_bound (a, sa)) (weak_bound (b, sb)), false)

  fun add_bounds ((b, sb), (a, sa)) =
    let val rule = case (sa, sb) of
        (true, true) => realTheory.REAL_LT_ADD
      | (true, false) => realTheory.REAL_LTE_ADD
      | (false, true) => realTheory.REAL_LET_ADD
      | (false, false) => realTheory.REAL_LE_ADD
    in (conj_mp rule a b, sa orelse sb) end

  fun prove_bound ({strict, proof, ...} : fact) = (proof (), strict)

  fun positive_constant q =
    (Drule.EQT_ELIM (RealField.REAL_RAT_LT_CONV
      (realSyntax.mk_less (realSyntax.zero_tm, RealArith.term_of_rat q))),
     true)

  fun scale_bound (q, b) =
    if q = Arbrat.one then b else multiply_bounds (positive_constant q, b)

  fun ground_contradiction (theorem, strict) =
    let
      val total = replace_bound theorem (poly_conv (bound theorem))
      val compare_conv =
        if strict then RealField.REAL_RAT_LT_CONV
        else RealField.REAL_RAT_LE_CONV
    in
      Thm.EQ_MP (compare_conv (Thm.concl total)) total
    end

  (* |- F from nonnegative multiples of facts whose sum is a negative
     constant, or zero with a strict fact among them *)
  fun certificate (used : (fact * Arbrat.rat) list) =
    case List.map (fn (f, q) => scale_bound (q, prove_bound f)) used of
      [] => raise ERR "certificate" "no facts"
    | first :: rest =>
        ground_contradiction (List.foldl add_bounds first rest)

  (* ---------------------------------------------------------------------- *)
  (* Linear arithmetic over monomials                                       *)
  (* ---------------------------------------------------------------------- *)

  (* Multipliers [l >= 0] with sum(l * poly) = -d, d >= 0, and
     d + sum of the strict facts' multipliers = 1: a phase-1 simplex with
     Bland's rule over exact rationals. *)
  local
    type row = (int, Arbrat.rat) Redblackmap.dict
    val empty_row : row = Redblackmap.mkDict Int.compare

    fun row_add (row : row, j, c) =
      case Redblackmap.peek (row, j) of
        NONE => if is_zero c then row else Redblackmap.insert (row, j, c)
      | SOME c' =>
          let val s = Arbrat.+ (c, c')
          in
            if is_zero s then #1 (Redblackmap.remove (row, j))
            else Redblackmap.insert (row, j, s)
          end

    (* row - factor * pivot *)
    fun eliminate (row : row) factor (pivot : row) =
      Redblackmap.foldl (fn (j, c, r) =>
        row_add (r, j, Arbrat.negate (Arbrat.* (factor, c)))) row pivot
  in
    fun feasible (rows : row array) (rhs : Arbrat.rat array) columns =
      let
        val height = Array.length rows
        val basis = Array.tabulate (height, fn r => columns + r)
        (* reduced costs of the sum of the artificial variables *)
        val cost = ref (Array.foldl (fn (row, sum) =>
          eliminate sum Arbrat.one row) empty_row rows)
        val value = ref (Array.foldl Arbrat.+ Arbrat.zero rhs)
        fun entering () =
          Option.map #1 (List.find (fn (_, c) => is_negative c)
            (Redblackmap.listItems (!cost)))
        fun leaving j =
          Array.foldli (fn (r, row, best) =>
            case Redblackmap.peek (row, j) of
              NONE => best
            | SOME a =>
                if is_negative a then best
                else
                  let
                    val ratio = Arbrat./ (Array.sub (rhs, r), a)
                    val better =
                      case best of
                        NONE => true
                      | SOME (s, ratio') =>
                          (case Arbrat.compare (ratio, ratio') of
                             LESS => true
                           | EQUAL =>
                               Array.sub (basis, r) < Array.sub (basis, s)
                           | GREATER => false)
                  in
                    if better then SOME (r, ratio) else best
                  end) NONE rows
        fun pivot j r =
          let
            val a = Redblackmap.find (Array.sub (rows, r), j)
            val row = Redblackmap.transform (fn c => Arbrat./ (c, a))
              (Array.sub (rows, r))
            val b = Arbrat./ (Array.sub (rhs, r), a)
            val () = Array.update (rows, r, row)
            val () = Array.update (rhs, r, b)
            val () = Array.update (basis, r, j)
            val () = Array.appi (fn (s, other) =>
              if s = r then ()
              else case Redblackmap.peek (other, j) of
                NONE => ()
              | SOME c =>
                  (Array.update (rows, s, eliminate other c row);
                   Array.update (rhs, s,
                     Arbrat.- (Array.sub (rhs, s), Arbrat.* (c, b))))) rows
            val c = Redblackmap.find (!cost, j)
          in
            cost := eliminate (!cost) c row;
            value := Arbrat.+ (!value, Arbrat.* (c, b))
          end
        fun iterate () =
          if is_zero (!value) then true
          else case entering () of
            NONE => false
          | SOME j =>
              (case leaving j of
                 NONE => false
               | SOME (r, _) => (pivot j r; iterate ()))
      in
        if iterate () then
          SOME (Array.foldli (fn (r, j, solution) =>
            if j < columns andalso not (is_zero (Array.sub (rhs, r))) then
              (j, Array.sub (rhs, r)) :: solution
            else solution) [] basis)
        else NONE
      end

    fun nonconstant (p : poly) =
      List.filter (fn (m, _) => not (null m)) (Redblackmap.listItems p)

    (* Facts with a monomial that no other fact cancels cannot take part. *)
    fun presolve (facts : fact list) =
      let
        val signs = List.foldl (fn ({poly, ...} : fact, signs) =>
          List.foldl (fn ((m, c), signs) =>
            let
              val (pos, neg) =
                Option.getOpt (Redblackmap.peek (signs, m), (false, false))
            in
              Redblackmap.insert (signs, m,
                if is_negative c then (pos, true) else (true, neg))
            end) signs (nonconstant poly))
          (Redblackmap.mkDict compare_monomial) facts
        fun cancels (m, _) =
          case Redblackmap.find (signs, m) of
            (true, true) => true
          | _ => false
        val kept = List.filter (fn {poly, ...} : fact =>
          List.all cancels (nonconstant poly)) facts
      in
        if length kept = length facts then kept else presolve kept
      end

    (* [SOME] |- F if the facts have no solution with the monomials as
       independent unknowns *)
    fun linear (facts : fact list) =
      let
        fun contradictory ({poly, strict, ...} : fact) =
          case constant poly of
            SOME c =>
              is_negative c orelse (strict andalso is_zero c)
          | NONE => false
      in
        case List.find contradictory facts of
          SOME fact => SOME (certificate [(fact, Arbrat.one)])
        | NONE =>
            let val facts = Vector.fromList (presolve facts) in
              if not (Vector.exists (fn {poly, strict, ...} : fact =>
                        strict orelse is_negative (coefficient (poly, [])))
                        facts) then NONE
              else
                let
                  val columns = Vector.length facts + 1
                  val d = columns - 1
                  val (constant_row, norm_row, table) =
                    Vector.foldli (fn (j, {poly, strict, ...} : fact,
                                       (k, n, table)) =>
                      let
                        val (k, table) =
                          Redblackmap.foldl (fn (m, c, (k, table)) =>
                            if null m then (row_add (k, j, c), table)
                            else (k, Redblackmap.insert (table, m,
                              row_add (Option.getOpt
                                (Redblackmap.peek (table, m), empty_row),
                                j, c)))) (k, table) poly
                      in
                        (k, if strict then row_add (n, j, Arbrat.one) else n,
                         table)
                      end)
                      (row_add (empty_row, d, Arbrat.one),
                       row_add (empty_row, d, Arbrat.one),
                       Redblackmap.mkDict compare_monomial) facts
                  val equations =
                    List.map #2 (Redblackmap.listItems table) @
                    [constant_row]
                  val rows = Array.fromList (equations @ [norm_row])
                  val rhs = Array.tabulate (Array.length rows, fn r =>
                    if r = Array.length rows - 1 then Arbrat.one
                    else Arbrat.zero)
                in
                  Option.map (fn solution =>
                    certificate (List.mapPartial (fn (j, factor) =>
                      if j = d then NONE
                      else SOME (Vector.sub (facts, j), factor)) solution))
                    (feasible rows rhs columns)
                end
            end
      end
  end

  (* ---------------------------------------------------------------------- *)
  (* Products and substitutions                                             *)
  (* ---------------------------------------------------------------------- *)

  fun product (a : fact, b : fact) : fact =
    {poly = pmul (#poly a, #poly b), strict = #strict a andalso #strict b,
     proof = fn () => #1 (multiply_bounds (prove_bound a, prove_bound b))}

  fun is_nonlinear_monomial (_ :: _ :: _) = true
    | is_nonlinear_monomial _ = false

  fun nonlinear_monomials (facts : fact list) =
    List.foldl (fn ({poly, ...}, set) =>
      Redblackmap.foldl (fn (m, _, set) =>
        if is_nonlinear_monomial m then HOLset.add (set, m) else set) set poly)
      (HOLset.empty compare_monomial) facts

  (* Partition the pair products by whether they introduce any nonlinear
     monomial that does not occur in the facts. *)
  fun products (facts : fact list) =
    let
      val known = nonlinear_monomials facts
      fun relevant ({poly, ...} : fact) =
        Redblackmap.foldl (fn (m, _, ok) => ok andalso
          (not (is_nonlinear_monomial m) orelse HOLset.member (known, m)))
          true poly
      val useful = List.filter (fn {poly, ...} : fact =>
        not (Option.isSome (constant poly))) facts
      fun pairs add [] acc = acc
        | pairs add (f :: rest) acc =
            pairs add rest (List.foldl (add f) acc (f :: rest))
      fun partition f (g, (early, late)) =
        let val h = product (f, g) in
          if relevant h then (h :: early, late) else (early, h :: late)
        end
    in
      if not (HOLset.isEmpty known) then
        let val (early, late) = pairs partition useful ([], []) in
          (early, Susp.delay (fn () => late))
        end
      else
        (* A product of nonconstant linear polynomials has a nonlinear term. *)
        ([], Susp.delay (fn () =>
           pairs (fn f => fn (g, acc) => product (f, g) :: acc) useful []))
    end

  (* one fact per polynomial, the strict one if there is one *)
  fun distinct_facts (facts : fact list) =
    let
      val table = List.foldl (fn (fact as {poly, strict, ...}, table) =>
        case Redblackmap.peek (table, poly) of
          SOME ({strict = old, ...} : fact) =>
            if strict andalso not old then
              Redblackmap.insert (table, poly, fact)
            else table
        | NONE => Redblackmap.insert (table, poly, fact))
        (Redblackmap.mkDict compare_poly) facts
    in
      List.map #2 (Redblackmap.listItems table)
    end

  (* the equations [p = 0] that the facts contain as two opposite facts *)
  fun equations (facts : fact list) =
    let
      fun find [] = []
        | find ((f : fact) :: rest) =
            let val opposite = pneg (#poly f) in
              case List.find (fn g : fact => same (#poly g, opposite)) rest of
                SOME g => (f, g) :: find rest
              | NONE => find rest
            end
    in
      find (List.filter (not o #strict) facts)
    end

  (* An atom that occurs in a product somewhere, and only linearly in the
     equation [p = 0]: the equation then defines it. *)
  fun solvable nonlinear (p : poly) =
    Redblackmap.foldl (fn (m, c, found) =>
      case (found, m) of
        (NONE, [a]) =>
          if HOLset.member (nonlinear, a) andalso
             Redblackmap.foldl (fn (n, _, alone) => alone andalso
               (n = m orelse not (List.exists (fn b => b = a) n))) true p
          then SOME (a, c)
          else NONE
      | _ => found) NONE p

  fun substitute_poly (a, s) (p : poly) =
    Redblackmap.foldl (fn (m, c, sum) =>
      let
        val (here, others) = List.partition (fn b => b = a) m
        val rest = Redblackmap.insert (zero_poly, others, c)
      in
        padd (sum, pmul (rest, ppow (s, Arbnum.fromInt (length here))))
      end) zero_poly p

  (* Replace every atom that an equation defines, in turn. *)
  fun substitute atoms (facts : fact list) =
    let
      val nonlinear = List.foldl (fn ({poly, ...} : fact, set) =>
        Redblackmap.foldl (fn (m, _, set) =>
          if is_nonlinear_monomial m then HOLset.addList (set, m) else set)
          set poly) (HOLset.empty Int.compare) facts
      fun choose [] = NONE
        | choose ((f, g) :: rest) =
            (case solvable nonlinear (#poly (f : fact)) of
               SOME (a, c) => SOME (f, g, a, c)
             | NONE => choose rest)
    in
      if HOLset.isEmpty nonlinear then NONE
      else case choose (equations facts) of
        NONE => NONE
      | SOME (f, g, a, c) =>
          let
            val u = atom_term atoms a
            val linear = Redblackmap.insert (zero_poly, [a], Arbrat.one)
            val s = psub (linear, pscale (Arbrat.inv c) (#poly f))
            fun keep _ t = t
            val equation = Portable.HOLSusp.delay (fn () =>
              let
                val s_term = poly_term atoms keep s
                val product = realSyntax.mk_mult
                  (RealArith.term_of_rat c, realSyntax.mk_minus (u, s_term))
                val e = #proof f ()
                val e' = #proof (g : fact) ()
                val e = replace_bound e (same_poly (bound e, product))
                val e' = replace_bound e'
                  (same_poly (bound e', realSyntax.mk_negated product))
                val nonzero = Drule.EQF_ELIM (RealField.REAL_RAT_EQ_CONV
                  (boolSyntax.mk_eq (RealArith.term_of_rat c,
                     RealArith.term_of_rat Arbrat.zero)))
              in
                Thm.MP (Thm.MP (Thm.MP
                  (Drule.SPECL [RealArith.term_of_rat c, u, s_term]
                    HolSmtTheory.smt_real_eq_by_bounds) nonzero) e) e'
              end)
            fun replace (fact as {poly, strict, proof} : fact) =
              if not (Redblackmap.foldl (fn (m, _, found) =>
                        found orelse List.exists (fn b => b = a) m)
                        false poly)
              then fact
              else
                {poly = substitute_poly (a, s) poly, strict = strict,
                 proof = fn () =>
                   let
                     val theorem = proof ()
                     val v = Term.genvar realSyntax.real_ty
                     val template = poly_term atoms
                       (fn b => fn t => if b = a then v else t) poly
                     val shape = poly_term atoms keep poly
                     val theorem = replace_bound theorem
                       (same_poly (bound theorem, shape))
                   in
                     Thm.SUBST
                       [{redex = v, residue = Portable.HOLSusp.force equation}]
                       (Term.mk_comb (Term.rator (Thm.concl theorem), template))
                       theorem
                   end}
            val defining = [#poly f, #poly (g : fact)]
            val rest = List.filter (fn h : fact =>
              not (List.exists (fn p => same (p, #poly h)) defining)) facts
          in
            let val replaced = List.map replace rest in
              SOME (Option.getOpt (substitute atoms replaced, replaced))
            end
          end
    end

  (* ---------------------------------------------------------------------- *)
  (* Common factors and bounded real polynomials                            *)
  (* ---------------------------------------------------------------------- *)

  fun erase_factor x (y :: ys) = if x = (y : int) then ys
                                else y :: erase_factor x ys
    | erase_factor _ [] = []

  fun factor_prove atoms facts =
    let
      fun collect (f : fact, candidates) =
        case Redblackmap.listItems (#poly f) of
          [] => candidates
        | (m, _) :: rest =>
            let
              val first = HOLset.fromList Int.compare m
              fun narrow ((n, _), common) =
                HOLset.filter (fn x => List.exists (fn y => x = y) n) common
              val common = List.foldl narrow first rest
              fun add (x, candidates) =
                let val previous =
                  Option.getOpt (Redblackmap.peek (candidates, x), [])
                in Redblackmap.insert (candidates, x, f :: previous) end
            in
              if not (is_nonlinear_monomial m orelse
                      List.exists (is_nonlinear_monomial o #1) rest)
              then candidates else HOLset.foldl add candidates common
            end
      fun split (id, divisible) =
        let
          val x = atom_term atoms id
          val order = Thm.SPEC x HolSmtTheory.smt_real_sign_split
          val (negative, other) = boolSyntax.dest_disj (Thm.concl order)
          val (equal, positive) = boolSyntax.dest_disj other
          fun quotient (f : fact) = Redblackmap.foldl (fn (m, c, q) =>
            Redblackmap.insert (q, erase_factor id m, c)) zero_poly (#poly f)
          val quotients = List.map (fn f => (f, quotient f)) divisible
          val unrelated = List.filter (fn f : fact =>
            not (List.exists (fn (g : fact) => same (#poly f, #poly g))
              divisible)) facts
          fun side t extend =
            let
              val assumption = Thm.ASSUME t
              val signs = Option.valOf (literal_facts atoms assumption)
              val known = signs @ facts
            in
              case linear known of
                SOME theorem => theorem
              | NONE =>
                  (case extend (assumption, signs, known) of
                     SOME theorem => theorem
                   | NONE => raise ERR "factor_prove" "branch remains open")
            end
          fun cancel (negative, lemma) (sign, signs, _) =
            let
              val (weak, strict) = Drule.CONJ_PAIR (Thm.MP (Thm.SPEC x lemma)
                sign)
              fun replace (f : fact, q) : fact =
                {poly = if negative then pneg q else q, strict = #strict f,
                 proof = fn () =>
                   let
                     val rhs = poly_term atoms (Lib.K Lib.I) q
                     val theorem = #proof f ()
                     val equation = same_poly
                       (bound theorem, realSyntax.mk_mult (x, rhs))
                   in Thm.EQ_MP (Thm.SPEC rhs
                        (if #strict f then strict else weak))
                        (replace_bound theorem equation)
                   end}
            in linear (signs @ List.map replace quotients @ unrelated) end
          val zero = side equal (fn (_, _, known) =>
            Option.mapPartial linear (substitute atoms known))
          val pos = side positive (cancel (false, HolSmtTheory.smt_factor_pos))
          val neg = side negative (cancel (true, HolSmtTheory.smt_factor_neg))
        in
          Thm.DISJ_CASES order neg (Thm.DISJ_CASES (Thm.ASSUME other) zero pos)
        end
      val candidates =
        List.foldl collect (Redblackmap.mkDict Int.compare) facts
    in
      Lib.total (Lib.tryfind split) (Redblackmap.listItems candidates)
    end

  type endpoint = {value : Arbrat.rat, scale : Arbrat.rat, fact : fact}
  type coefficients = Arbrat.rat list
  datatype bounds =
    TwoBounds of endpoint * endpoint
  | OneBound of bool * endpoint * (fact * coefficients) option

  (* A negative leading contribution in the missing direction guarantees
     that some shifted expansion refutes the constraint on that tail. *)
  fun excludes_tail upper cs =
    let val leading = List.last cs in
      if not upper andalso length cs mod 2 = 0 then not (is_negative leading)
      else is_negative leading
    end

  fun tail_witness upper = List.find (excludes_tail upper o #2)

  fun has_interval (TwoBounds _) = true
    | has_interval (OneBound (_, _, tail)) = Option.isSome tail

  exception OutsideUnivariate

  (* Read all polynomials over the same real atom. It can also be the
     name of a shared subterm in a replay step. *)
  fun univariate_coefficients atoms =
    let
      val variable = ref NONE
      fun with_atom a =
        case !variable of
          NONE =>
            if intrealSyntax.is_real_of_int (atom_term atoms a) then
              raise OutsideUnivariate
            else variable := SOME a
        | SOME x => if x = a then () else raise OutsideUnivariate
      fun dense (f : fact) =
        let
          fun append (m, q, (size, cs)) =
            let
              val degree =
                case m of
                  [] => 0
                | a :: rest =>
                    (with_atom a;
                     if List.all (fn b => a = b) rest then length m
                     else raise OutsideUnivariate)
              val gaps = List.tabulate (degree - size, Lib.K Arbrat.zero)
            in (degree + 1, q :: gaps @ cs) end
        in List.rev (#2 (Redblackmap.foldl append (0, []) (#poly f))) end
    in (variable, dense) end

  (* Keep the tightest affine bounds for the polynomial refutation. *)
  fun bounded_polynomials atoms facts =
    let
      val (variable, dense) = univariate_coefficients atoms
      fun better order (new as {value, fact, ...} : endpoint, old) =
        case old of
          NONE => SOME new
        | SOME {value = previous, fact = former, ...} =>
            if Arbrat.compare (value, previous) = order orelse
               (value = previous andalso #strict fact andalso
                not (#strict former))
            then SOME new else old
      fun collect (f, (low, high, nonlinear)) =
        case dense f of
          [c, a] =>
            let
              val b = {value = Arbrat./ (Arbrat.negate c, a), fact = f,
                       scale = Arbrat.inv (Arbrat.abs a)}
            in
              if is_negative a then (low, better LESS (b, high), nonlinear)
              else (better GREATER (b, low), high, nonlinear)
            end
        | cs as _ :: _ :: _ :: _ => (low, high, (f, cs) :: nonlinear)
        | _ => (low, high, nonlinear)
    in
      case List.foldl collect (NONE, NONE, []) facts of
        (NONE, NONE, _) => NONE
      | (_, _, []) => NONE
      | (SOME l, SOME u, nonlinear) =>
          SOME (Option.valOf (!variable), TwoBounds (l, u), nonlinear)
      | (SOME l, NONE, nonlinear) =>
          SOME (Option.valOf (!variable),
                OneBound (true, l, tail_witness true nonlinear), nonlinear)
      | (NONE, SOME u, nonlinear) =>
          SOME (Option.valOf (!variable),
                OneBound (false, u, tail_witness false nonlinear), nonlinear)
    end handle OutsideUnivariate => NONE

  fun at_point x = List.foldr
    (fn (c, y) => Arbrat.+ (c, Arbrat.* (x, y))) Arbrat.zero

  (* Coefficients after substituting x = origin + scale * t. *)
  fun affine_coefficients origin scale (cs : coefficients) =
    let
      fun shift (c, []) = [c]
        | shift (c, a :: rest) =
            let
              fun adjacent (previous, []) = [Arbrat.* (scale, previous)]
                | adjacent (previous, k :: ks) =
                    Arbrat.+ (Arbrat.* (scale, previous),
                              Arbrat.* (origin, k)) :: adjacent (k, ks)
            in Arbrat.+ (c, Arbrat.* (origin, a)) :: adjacent (a, rest) end
    in List.foldr shift [] cs end

  (* In the normalized Bernstein basis of degree n, the coefficient i
     of the monomial t^j is C(i,j)/C(n,j). *)
  fun bernstein power =
    let
      val degree = length power - 1
      fun coeff i =
        let
          fun sum (_, _, total, []) = total
            | sum (j, weight, total, a :: rest) =
                let val next = Arbrat.+ (total, Arbrat.* (weight, a)) in
                  if j = i then next
                  else sum (j + 1, Arbrat.* (weight, Arbrat./
                    (Arbrat.fromInt (i - j), Arbrat.fromInt (degree - j))),
                    next, rest)
                end
        in sum (0, Arbrat.one, Arbrat.zero, power) end
    in List.tabulate (degree + 1, coeff) end

  fun bound_at x lower ({value, fact, scale} : endpoint) =
    let
      val endpoint = RealArith.term_of_rat value
      val (small, large) = if lower then (endpoint, x) else (x, endpoint)
      val e = realSyntax.mk_minus (large, small)
      val (theorem, strict) = scale_bound (scale, prove_bound fact)
    in
      (replace_bound theorem (same_poly (bound theorem, e)), strict)
    end

  fun univariate_prove atoms (id, bounds, polynomials) =
    let
      val x = atom_term atoms id
      fun holds r (f : fact, cs) =
        let val y = at_point r cs in
          not (is_negative y orelse (#strict f andalso is_zero y))
        end
      fun point lower upper =
        let val value = #value (lower : endpoint) in
          case List.find (not o holds value) polynomials of
            NONE => NONE
          | SOME (f, _) =>
              let
                fun as_order lower endpoint =
                  let
                    val (th, _) = bound_at x lower endpoint
                    val (a, b) = realSyntax.dest_minus (bound th)
                  in Thm.EQ_MP (Drule.SPECL [a, b] realTheory.REAL_SUB_LE)
                       th
                  end
                val equality = Thm.EQ_MP
                  (Drule.SPECL [RealArith.term_of_rat value, x]
                    realTheory.REAL_LE_ANTISYM)
                  (Thm.CONJ (as_order true lower) (as_order false upper))
                val v = Term.genvar realSyntax.real_ty
                val source = #proof f ()
                val shape = poly_term atoms (Lib.K Lib.I) (#poly f)
                val template = poly_term atoms
                  (fn a => fn t => if id = a then v else t) (#poly f)
                val rewritten = Thm.SUBST
                  [{redex = v, residue = Thm.SYM equality}]
                  (Term.mk_comb (Term.rator (Thm.concl source), template))
                  (replace_bound source (same_poly (bound source, shape)))
              in SOME (ground_contradiction (rewritten, #strict f)) end
        end
      fun power (th, strict) exponent =
        if exponent = 1 then (th, strict)
        else
          let val n = numSyntax.term_of_int exponent in
            if strict then
              (Thm.MP (Drule.SPECL [bound th, n]
                HolSmtTheory.smt_strict_power) th, true)
            else (Thm.SPEC n (apply_rule realTheory.POW_POS th), false)
          end
      fun certify lower upper (f : fact, cs) =
        let
          val width = Arbrat.- (#value upper, #value lower)
          val bs = bernstein (affine_coefficients (#value lower) width
            (List.map Arbrat.negate cs))
          val minimum = List.foldl Arbrat.min (hd bs) (tl bs)
          val n = length bs - 1
          val lower_strict = #strict (#fact lower)
          val upper_strict = #strict (#fact upper)
          fun residual ((i, b), (binomial, terms)) =
            let
              val c = Arbrat.* (Arbrat.- (b, minimum), binomial)
              val next = Arbrat.* (binomial, Arbrat./
                (Arbrat.fromInt (n - i), Arbrat.fromInt (i + 1)))
            in (next, if is_zero c then terms else (i, c) :: terms) end
        in
          if is_negative minimum then NONE
          else
            let
              val strict_minimum = not (is_zero minimum)
              val terms = #2 (List.foldl residual (Arbrat.one, [])
                (Lib.enumerate 0 bs))
              fun strictly_positive (i, _) =
                (i = 0 orelse lower_strict) andalso
                (i = n orelse upper_strict)
              val strict = #strict f orelse strict_minimum orelse
                List.exists strictly_positive terms
            in
              if not strict then NONE
              else
                let
                  val scale = Arbrat.inv width
                  val a = Susp.delay (fn () =>
                    scale_bound (scale, bound_at x true lower))
                  val b = Susp.delay (fn () =>
                    scale_bound (scale, bound_at x false upper))
                  fun basis i =
                    if i = 0 then power (Susp.force b) n
                    else if i = n then power (Susp.force a) n
                    else multiply_bounds (power (Susp.force a) i,
                      power (Susp.force b) (n - i))
                  val first = prove_bound f
                  val first = if strict_minimum then
                    add_bounds (positive_constant minimum, first)
                    else first
                in
                  SOME (ground_contradiction (List.foldl
                    (fn ((i, c), total) =>
                      add_bounds (scale_bound (c, basis i), total))
                    first terms))
                end
            end
        end
      fun first_certificate certify =
        let
          fun search [] = NONE
            | search (p :: ps) =
                case certify p of
                  NONE => search ps
                | result => result
        in search polynomials end

      fun shifted_negation lower origin cs =
        let
          val scale =
            if lower then Arbrat.one else Arbrat.negate Arbrat.one
        in affine_coefficients origin scale (List.map Arbrat.negate cs) end

      (* On a half-line, powers of the single bound suffice whenever the
         shifted polynomial has nonnegative coefficients. *)
      fun one_bound lower endpoint (f : fact, coefficients) =
        let
          val side = Susp.delay (fn () => bound_at x lower endpoint)
          fun add ((i, c), total) =
            if is_zero c then total
            else
              let
                val term = if i = 0 then positive_constant c
                           else scale_bound (c, power (Susp.force side) i)
              in add_bounds (term, total) end
        in ground_contradiction (List.foldl add (prove_bound f)
             (Lib.enumerate 0 coefficients)) end

      fun half_line lower endpoint (f, cs) =
        let
          val bs = shifted_negation lower (#value endpoint) cs
          val strict = #strict (f : fact) orelse not (is_zero (hd bs))
            orelse #strict (#fact endpoint)
        in
          if not strict orelse List.exists is_negative bs then NONE
          else SOME (one_bound lower endpoint (f, bs))
        end

      fun cut_endpoint m t =
        let val f = hd (Option.valOf
          (literal_facts atoms (Thm.ASSUME t)))
        in {value = m, scale = Arbrat.one, fact = f} end

      (* Split the interval into two closed subintervals. *)
      fun cut m =
        let
          val order = Drule.SPECL [x, RealArith.term_of_rat m]
            realTheory.REAL_LE_TOTAL
          val (a, b) = boolSyntax.dest_disj (Thm.concl order)
        in (order, cut_endpoint m a, cut_endpoint m b) end

      val nonlinear_facts = List.map #1 polynomials
      fun refute lower upper try_linear =
        if #value lower = #value upper then point lower upper
        else
          let
            fun bisect () =
              let
                val m = Arbrat./ (Arbrat.+ (#value lower, #value upper),
                                  Arbrat.two)
              in
                if List.all (holds m) polynomials then NONE
                else
                  let
                    val (order, left, right) = cut m
                  in
                    case refute lower left true of
                      NONE => NONE
                    | SOME l => Option.map (Thm.DISJ_CASES order l)
                        (refute right upper true)
                  end
              end
          in
            case first_certificate (certify lower upper) of
              NONE =>
                (* The tightest bounds imply all the other affine facts.
                   The initial branch already tried linear arithmetic. *)
                (case if try_linear then
                   linear (#fact lower :: #fact upper :: nonlinear_facts)
                 else NONE of
                   NONE => bisect ()
                 | result => result)
            | result => result
          end
      (* Start at the adjacent integer beyond the known endpoint, and
         double the outward steps until the shifted negation is
         nonnegative. At least its leading coefficient is positive,
         so it is strictly positive in the open exterior. *)
      fun fill_endpoint have_lower known (f, cs) =
        let
          val start =
            if have_lower then Arbrat.+ (Arbrat.one,
              Arbrat.fromAInt (Arbrat.floor (#value known)))
            else Arbrat.- (Arbrat.fromAInt (Arbrat.ceil (#value known)),
                           Arbrat.one)
          val move = if have_lower then Arbrat.+ else Arbrat.-
          fun search candidate distance =
            let val bs = shifted_negation have_lower candidate cs in
              if List.exists is_negative bs then
                search (move (candidate, distance))
                  (Arbrat.* (distance, Arbrat.two))
              else (candidate, bs)
            end
          val (m, bs) = search start Arbrat.one
          val value = RealArith.term_of_rat m
          val inner = realSyntax.mk_leq
            (if have_lower then (x, value) else (value, x))
          val side = cut_endpoint m inner
          val proof = if have_lower then refute known side true
                      else refute side known true
        in
          Option.map (fn inside =>
            let val exterior = cut_endpoint m (boolSyntax.mk_neg inner)
            in Thm.DISJ_CASES (Thm.SPEC inner boolTheory.EXCLUDED_MIDDLE)
                 inside (one_bound have_lower exterior (f, bs))
            end) proof
        end
    in
      case bounds of
        TwoBounds (l, u) => refute l u false
      | OneBound (lower, endpoint, tail) =>
          (case first_certificate (half_line lower endpoint) of
             NONE => Option.mapPartial (fill_endpoint lower endpoint) tail
           | result => result)
    end

  (* ---------------------------------------------------------------------- *)
  (* Normal forms                                                           *)
  (* ---------------------------------------------------------------------- *)

  val at_top =
    Rewrite.GEN_REWRITE_CONV Lib.I Rewrite.empty_rewrites

  val comparison_conv = at_top
    [integerTheory.int_ge, integerTheory.int_gt, realTheory.real_ge,
     realTheory.real_gt, integerTheory.INT_MIN, integerTheory.INT_MAX,
     realTheory.min_def, realTheory.max_def, realTheory.abs,
     HolSmtTheory.smt_ediv_total_def, HolSmtTheory.smt_emod_total_def]

  val abs_conv = at_top
    [HolSmtTheory.smt_int_abs_spellings, integerTheory.INT_ABS_ABS,
     integerTheory.INT_ABS_NEG, integerTheory.INT_ABS_NUM]

  val boolean_conv = at_top
    [boolTheory.AND_CLAUSES, boolTheory.OR_CLAUSES, boolTheory.IMP_CLAUSES,
     boolTheory.NOT_CLAUSES, boolTheory.EQ_CLAUSES, boolTheory.REFL_CLAUSE,
     boolTheory.COND_CLAUSES, boolTheory.COND_ID]

  val abs_tm = intSyntax.absval_tm
  val dest_division = SmtReplayCanon.dest_raw_euclidean

  fun dest_unary c tm =
    let val (f, x) = Term.dest_comb tm
    in if Term.same_const f c then SOME x else NONE end
    handle Feedback.HOL_ERR _ => NONE

  fun is_negative_literal tm =
    intSyntax.is_int_literal tm andalso
    Arbint.< (intSyntax.int_of_term tm, Arbint.zero)

  (* [emod a b] and [ediv a b] with a negative literal [b] *)
  fun positive_literal_divisor tm =
    case dest_division tm of
      SOME (f, a, b) =>
        if is_negative_literal b then
          let
            val law =
              if f = SmtReplayCanon.Remainder then
                Drule.SPECL [a, b] HolSmtTheory.smt_emod_neg
              else
                Thm.MP (Drule.SPECL [a, b] HolSmtTheory.smt_ediv_neg)
                  (Drule.EQF_ELIM (intLib.REDUCE_CONV
                     (boolSyntax.mk_eq (b, intSyntax.zero_tm))))
          in
            Conv.CONV_RULE
              (Conv.RHS_CONV (Conv.QCONV intLib.REDUCE_CONV)) law
          end
        else raise Conv.UNCHANGED
    | NONE => raise Conv.UNCHANGED

  val ring_operators =
    [intSyntax.plus_tm, intSyntax.minus_tm, intSyntax.mult_tm,
     intSyntax.negate_tm, intSyntax.exp_tm]

  (* Normalize a ring node over its children's normal forms.  Non-ring
     leaves have stable variable names.  Each local conversion restores
     each of its leaves once, before composing with the children's proofs. *)
  fun int_poly_conv ({leaves, int_normal_forms, ...} : atoms) tm =
    let
      val empty = Redblackmap.mkDict Term.compare
      fun leaf t =
        let
          val v =
            case Redblackmap.peek (!leaves, t) of
              SOME v => v
            | NONE =>
                let val v = Term.genvar (Term.type_of t)
                in leaves := Redblackmap.insert (!leaves, t, v); v end
        in
          (Thm.REFL t, v, Redblackmap.insert (empty, v, t))
        end
      fun normalize t =
        case SmtPointerTable.probe int_normal_forms t of
          SmtPointerTable.Bound result => result
        | SmtPointerTable.Unbound place =>
            let val result = compute t in
              SmtPointerTable.settle int_normal_forms place t result;
              result
            end
      and compute t =
        if intSyntax.is_int_literal t orelse numSyntax.is_numeral t then
          (Thm.REFL t, t, empty)
        else
          let val (f, args) = boolSyntax.strip_comb t in
            if List.exists (Term.same_const f) ring_operators then
              let
                fun combine (arg, (congruence, skeleton, instance)) =
                  let val (equation, normal, names) = normalize arg in
                    (Thm.MK_COMB (congruence, equation),
                     Term.mk_comb (skeleton, normal),
                     Redblackmap.foldl (fn (v, t, named) =>
                       Redblackmap.insert (named, v, t)) instance names)
                  end
                val (congruence, skeleton, instance) =
                  List.foldl combine (Thm.REFL f, f, empty) args
                val local_proof = Conv.QCONV intLib.INT_POLY_CONV skeleton
                val substitutions = Redblackmap.foldl (fn (v, t, rest) =>
                  {redex = v, residue = t} :: rest) [] instance
              in
                (SmtReplayTermBridge.anchor_left t
                   (Thm.TRANS congruence (Thm.INST substitutions local_proof)),
                 boolSyntax.rhs (Thm.concl local_proof), instance)
              end
            else leaf t
          end
    in
      #1 (normalize tm)
    end

  val floor_aliases = at_top
    [HolSmtTheory.int_ceiling_floor,
     HolSmtTheory.smt_num_floor, HolSmtTheory.smt_num_ceiling,
     real_of_ratTheory.INT_FLOOR_REAL_OF_INT]

  val floor_operators =
    [intrealSyntax.INT_FLOOR_tm, intrealSyntax.INT_CEILING_tm,
     realSyntax.NUM_FLOOR_tm, realSyntax.NUM_CEILING_tm]

  fun floor_application t =
    Term.is_comb t andalso List.exists (Term.same_const (Term.rator t))
      floor_operators

  fun real_division tm =
    realSyntax.is_div tm orelse SmtReplayCanon.is_smt_rdiv tm

  fun symbolic_real_division tm =
    (real_division tm orelse realSyntax.is_inv tm) andalso
    not (RealArith.is_ratconst (Term.rand tm))

  fun smt_division_at_zero tm =
    SmtReplayCanon.is_smt_rdiv tm andalso
    (case Lib.total RealArith.rat_of_term (Term.rand tm) of
       SOME denominator => is_zero denominator
     | NONE => false)

  fun real_operand (atoms : atoms) tm =
    let
      val cast = #push_casts atoms tm
      val rhs = boolSyntax.rhs (Thm.concl cast)
    in Thm.TRANS cast (SmtReplayTermBridge.exact_left rhs (poly_conv rhs)) end

  (* Normalize the operands used as keys for arithmetic operator facts. *)
  fun operand_conv atoms tm =
    if Option.isSome (dest_division tm) then
      Conv.BINOP_CONV (int_poly_conv atoms) tm
    else if Option.isSome (dest_unary abs_tm tm) then
      Conv.RAND_CONV (int_poly_conv atoms) tm
    else if real_division tm andalso
      (symbolic_real_division tm orelse smt_division_at_zero tm) then
      Conv.BINOP_CONV (real_operand atoms) tm
    else if #mixed atoms andalso
      (intrealSyntax.is_INT_FLOOR tm orelse symbolic_real_division tm) then
      Conv.RAND_CONV (real_operand atoms) tm
    else raise Conv.UNCHANGED

  val inv_conv = Conv.REWR_CONV realTheory.REAL_INV_1OVER

  val real_div_zero = Library.specialised_law
    (Drule.GEN_ALL SmtReplayCanon.real_div_zero_law)

  fun native_division_at_zero tm =
    realSyntax.is_div tm andalso Term.aconv (Term.rand tm) realSyntax.zero_tm

  fun real_div_literal_conv tm =
    if SmtReplayCanon.is_smt_rdiv tm then
      SmtReplayCanon.smt_rdiv_literal_conv tm
    else if native_division_at_zero tm then
      Library.law_specl real_div_zero [Term.rand (Term.rator tm)]
    else raise Conv.UNCHANGED

  fun apply_each convs tm =
    List.foldl (fn (conv, theorem) =>
      (let val next = boolSyntax.rhs (Thm.concl theorem) in
         Thm.TRANS theorem (SmtReplayTermBridge.exact_left next (conv next))
       end
       handle Conv.UNCHANGED => theorem
            | Feedback.HOL_ERR _ => theorem)) (Thm.REFL tm) convs

  val cast_comparison_conv = at_top SmtReplayCanon.cast_comparisons

  (* |- tm = tm' with [extra] and the normalisations applied to every shared
     node once; [NONE] if nothing changes *)
  fun normalise (atoms : atoms) extra tm =
    let
      (* [extra] sees operands and absolute values in normal form *)
      val order = #order atoms
      val convs =
        [comparison_conv] @
        (if #mixed atoms then [cast_comparison_conv] else []) @
        [operand_conv atoms, real_div_literal_conv, abs_conv] @ extra @
        [positive_literal_divisor, boolean_conv]
      fun node visit tm =
        case ((if #mixed atoms andalso floor_application tm then
                 Lib.total floor_aliases tm
               else if #mixed atoms andalso realSyntax.is_inv tm then
                 SOME (inv_conv tm)
               else NONE) handle Conv.UNCHANGED => NONE) of
          SOME equation =>
            SOME (case visit (boolSyntax.rhs (Thm.concl equation)) of
                SOME next => Thm.TRANS equation next
              | NONE => equation)
        | NONE =>
            let val theorem = apply_each convs tm
            in
              if order (tm, boolSyntax.rhs (Thm.concl theorem)) = EQUAL
              then NONE
              else SOME theorem
            end
    in
      SmtReplayCanon.new_shared_rewriter_with_binders
        SmtReplayCanon.shared_binder SmtReplayTermBridge.exact_left
        {whole = fn _ => fn _ => NONE, node = node} tm
    end

  fun normalise_rule atoms extra theorem =
    case normalise atoms extra (Thm.concl theorem) of
      NONE => theorem
    | SOME equation => Thm.EQ_MP equation theorem

  (* A conjunction can provide a bounded polynomial contradiction even
     when other premises mention additional real values. Group the facts
     that constrain one real atom and certify any inconsistent group. *)
  fun refute_bounded premises =
    let
      val atoms = new_atoms false
      val aliases = Conv.TRY_CONV
        (at_top [realTheory.real_ge, realTheory.real_gt])
      fun read theorem =
        let val normalize =
          if boolSyntax.is_neg (Thm.concl theorem)
          then Conv.RAND_CONV aliases else aliases
        in literal_facts atoms (Conv.CONV_RULE normalize theorem) end
      fun insert (fact : fact, groups) =
        case List.find (not o null o #1) (Redblackmap.listItems (#poly fact)) of
          SOME (variable :: _, _) =>
            if intrealSyntax.is_real_of_int (atom_term atoms variable) orelse
               not (Redblackmap.foldl (fn (powers, _, valid) =>
                 valid andalso List.all (fn atom => atom = variable) powers)
                 true (#poly fact))
            then groups
            else Redblackmap.insertWith
              (fn (previous, added) => List.revAppend (added, previous))
              (groups, variable, [fact])
        | _ => groups
      val groups = List.foldl insert (Redblackmap.mkDict Int.compare)
        (List.concat (List.mapPartial read premises))
      fun refute (_, facts) =
        Option.mapPartial (univariate_prove atoms)
          (bounded_polynomials atoms facts)
      (* A consistent group with no rational witness can keep subdividing.
         Try the other groups before replay can increase the allowance. *)
      fun trial group =
        SmtResource.try_within_cpu_time SmtResource.max_split_query_time
          refute group
        handle Feedback.HOL_ERR error =>
          if SmtResource.is_limit error then NONE else SOME NONE
      fun search [] limited =
            if limited then SmtResource.raise_limit "refute_bounded"
              "bounded polynomial group exceeded its trial"
            else raise ERR "refute_bounded" "no bounded contradiction"
        | search (group :: rest) limited =
            case trial group of
              SOME (SOME proof) => proof
            | SOME NONE => search rest limited
            | NONE => search rest true
    in search (Redblackmap.listItems groups) false end

  (* ---------------------------------------------------------------------- *)
  (* The refutation                                                         *)
  (* ---------------------------------------------------------------------- *)

  (* A branch: the facts, and the theorems they come from. *)
  type branch =
    {facts : fact list,
     literals : Thm.thm list,  (* comparisons of numbers *)
     units : Thm.thm list,     (* other literals *)
     guards : Thm.thm list,    (* literals with a conditional inside *)
     cases : Thm.thm list}     (* disjunctions *)

  val empty_branch : branch =
    {facts = [], literals = [], units = [], guards = [], cases = []}

  fun set_cases cases ({facts, literals, units, guards, ...} : branch) =
    {facts = facts, literals = literals, units = units, guards = guards,
     cases = cases}

  (* |- F, from the hypotheses of the theorems of a branch *)
  exception Closed of Thm.thm

  val connective_conv = at_top
    (boolTheory.NOT_CLAUSES ::
     List.map tautLib.TAUT_PROVE
       [``(a <=> b) <=> a /\ b \/ ~a /\ ~b``,
        ``~(a <=> b) <=> a /\ ~b \/ ~a /\ b``,
        ``(a ==> b) <=> ~a \/ b``,
        ``~(a ==> b) <=> a /\ ~b``,
        ``~(a /\ b) <=> ~a \/ ~b``,
        ``~(a \/ b) <=> ~a /\ ~b``,
        ``(if c then x else y) <=> c /\ x \/ ~c /\ y``,
        ``~(if c then x else y) <=> c /\ ~x \/ ~c /\ ~y``])

  val disequation_conv =
    at_top [HolSmtTheory.smt_int_neq, HolSmtTheory.smt_real_neq]

  val is_conditional = SmtResource.exists_dag boolSyntax.is_cond

  (* Keep one checked projection of each conjunct of the shared formula. *)
  fun junction_folder unpolar pair seen on_repeat visit =
    let
      fun fold state theorem =
        let val t = unpolar (Thm.concl theorem) in
          if not (SmtPointerTable.mark seen t) then (on_repeat (); state)
          else case pair t theorem of
            SOME (left, right) => fold (fold state left) right
          | NONE => visit state t theorem
        end
    in fold end

  fun conjunct_pair t theorem =
    if boolSyntax.is_conj t then SOME (Drule.CONJ_PAIR theorem) else NONE

  fun conjunct_folder seen on_repeat visit =
    junction_folder Lib.I conjunct_pair seen on_repeat (Lib.K o visit)

  val curry_implication = Drule.PART_MATCH boolSyntax.lhs
    HolSmtTheory.AND_IMP_INTRO_SYM

  (* Project the premises under one hypothesis so that applying and
     discharging the projections does not compare the premises as trees. *)
  fun implication_premises target =
    let
      val (premises, _) = boolSyntax.strip_imp_only target
      fun anchor theorem =
        let val result = Thm.concl theorem in
          if Portable.pointer_eq (result, target) then theorem
          else Thm.EQ_MP (SmtReplayTermBridge.nodewise_equality result target)
            theorem
        end
    in
      case premises of
        [] => ([], anchor)
      | first :: rest =>
          let
            val bundle = List.foldl (fn (p, acc) => boolSyntax.mk_conj (acc, p))
              first rest
            fun project [] theorem tail = theorem :: tail
              | project (_ :: pending) theorem tail =
                  let val (left, right) = Drule.CONJ_PAIR theorem in
                    project pending left (right :: tail)
                  end
            fun curry (_, theorem) =
              let
                val source = Thm.concl theorem
                val equation = curry_implication source
              in
                Thm.EQ_MP (SmtReplayTermBridge.exact_left source equation)
                  theorem
              end
            (* Curry only the newly introduced conjunctions at the root. *)
            fun close theorem =
              anchor (List.foldl curry (Thm.DISCH bundle theorem) rest)
          in (project rest (Thm.ASSUME bundle) [], close) end
    end

  (* Present shared conjunctions as ordered distinct premises to a native
     proof method, then recover the original implications by projection. *)
  fun project_implications target =
    let val (premises, conclusion) = boolSyntax.strip_imp_only target in
      if not (List.exists boolSyntax.is_conj premises) then
        NONE
      else
        let
          val seen = SmtReplayCanon.new_pointer_table ()
          val repeated = ref false
          val collect = conjunct_folder seen (fn () => repeated := true)
            (fn acc => fn th => th :: acc)
          val (projections, close) = implication_premises target
          val facts = List.foldl (fn (premise, facts) => collect facts premise)
            [] projections
        in
          if !repeated then
            let
              val facts = List.rev facts
              val compact = boolSyntax.list_mk_imp (List.map Thm.concl facts,
                conclusion)
              fun restore theorem = close (Drule.LIST_MP facts theorem)
            in SOME (compact, restore) end
          else NONE
        end
    end

  local
    val demorgan =
      let val (variables, law) =
        Library.specialised_law boolTheory.DE_MORGAN_THM
      in (variables, Thm.CONJUNCT2 law) end
    val double_negation = Library.specialised_law
      (Thm.CONJUNCT1 boolTheory.NOT_CLAUSES)
    val implication_antisymmetry =
      Library.specialised_law boolTheory.IMP_ANTISYM_AX

    fun disjunct_pair t theorem =
      if boolSyntax.is_disj t then
        let val (a, b) = boolSyntax.dest_disj t in
          SOME (Drule.CONJ_PAIR (Thm.EQ_MP
            (Library.law_specl demorgan [a, b]) theorem))
        end
      else NONE

    fun negate_conjunction left right =
      let val operands = List.map (boolSyntax.dest_neg o Thm.concl)
        [left, right]
      in Thm.EQ_MP (Thm.SYM (Library.law_specl demorgan operands))
           (Thm.CONJ left right)
      end

    fun unnegate original compact equality =
      Thm.TRANS (Thm.SYM (Library.law_specl double_negation [original]))
        (Thm.TRANS (Thm.AP_TERM boolSyntax.negation equality)
          (Library.law_specl double_negation [compact]))
  in
  (* Project one maximal junction at a time. Both directions use one common
     hypothesis and visit each shared constructor only once. Disjunctions
     use the same proof through the conjunction of negated leaves. *)
  fun new_junction_projection () =
    let
      val order = Susp.delay SmtSkeletonProve.new_semantic_order
      fun region {polar, unpolar, lift, dest, pair, combine, finish} visit tm =
        let
          val leaves = ref (Redblackmap.mkDict (Susp.force order))
          val replacements = SmtReplayCanon.new_pointer_table ()
          val changed = ref false
          fun note () = changed := true
          fun keep facts _ theorem =
            let val leaf = Thm.concl theorem in
              if Redblackmap.inDomain (!leaves, leaf) then (note (); facts)
              else (leaves := Redblackmap.insert (!leaves, leaf, ());
                theorem :: facts)
            end
          (* A rewritten operand can expose more of this connective. Walk
             its already normalized nodes under the same hypothesis, with
             a separate table from the raw operands that still need visit. *)
          val normalized = junction_folder unpolar pair
            (SmtReplayCanon.new_pointer_table ()) note keep
          fun collect facts original theorem =
            case visit original of
              NONE => keep facts original theorem
            | SOME equation =>
                let
                  val lifted = lift equation
                  val proof = Thm.EQ_MP lifted theorem
                  val () = note ()
                  val () = SmtPointerTable.insert replacements original
                    (unpolar (Thm.concl proof), lifted)
                in normalized facts proof end
          val original = polar tm
          val facts = junction_folder unpolar pair
            (SmtReplayCanon.new_pointer_table ()) note collect []
            (Thm.ASSUME original)
        in
          if not (!changed) then NONE
          else
            let
              val size = List.length facts
              fun join n pending =
                if n = 1 then (hd pending, tl pending)
                else
                  let
                    val half = n div 2
                    val (left, rest) = join half pending
                    val (right, rest) = join (n - half) rest
                  in (combine left right, rest) end
              val (forward, _) = join size (List.rev facts)
              val compact = Thm.concl forward
              (* The normalized frontier consists of distinct leaves.
                 Project it from the balanced conjunction or disjunction. *)
              fun split n theorem map =
                if n = 1 then
                  Redblackmap.insert (map, Thm.concl theorem, theorem)
                else
                  let
                    val half = n div 2
                    val (left, right) = Option.valOf
                      (pair (unpolar (Thm.concl theorem)) theorem)
                  in split (n - half) right (split half left map) end
              val projections = split size (Thm.ASSUME compact)
                (Redblackmap.mkDict (Susp.force order))
              fun leaf t =
                let val goal = polar t in
                  SmtSkeletonProve.exact_conclusion goal
                    (Redblackmap.find (projections, goal))
                end
              fun rebuild_from leaf_proof =
                let
                  val memo = SmtReplayCanon.new_pointer_table ()
                  fun rebuild t = SmtPointerTable.memo memo t (fn () =>
                    case Lib.total dest t of
                      SOME (left, right) => SmtSkeletonProve.exact_conclusion
                        (polar t) (combine (rebuild left) (rebuild right))
                    | NONE => leaf_proof t)
                in rebuild end
              val rebuild_normalized = rebuild_from leaf
              val rebuild = rebuild_from (fn t =>
                case SmtPointerTable.lookup replacements t of
                  NONE => leaf t
                | SOME (residue, equation) => Thm.EQ_MP (Thm.SYM equation)
                    (rebuild_normalized residue))
              val antisymmetry = Library.law_specl implication_antisymmetry
                [original, compact]
              val equality = Thm.MP
                (Thm.MP antisymmetry (Thm.DISCH original forward))
                (Thm.DISCH compact (rebuild tm))
            in SOME (finish tm (unpolar compact) equality) end
        end
      fun whole visit tm =
        if boolSyntax.is_conj tm then SOME (region
          {polar = Lib.I, unpolar = Lib.I, lift = Lib.I,
           dest = boolSyntax.dest_conj, pair = conjunct_pair,
           combine = Thm.CONJ, finish = Lib.K (Lib.K Lib.I)} visit tm)
        else if boolSyntax.is_disj tm then SOME (region
          {polar = boolSyntax.mk_neg, unpolar = boolSyntax.dest_neg,
           lift = Thm.AP_TERM boolSyntax.negation,
           dest = boolSyntax.dest_disj, pair = disjunct_pair,
           combine = negate_conjunction, finish = unnegate} visit tm)
        else NONE
      val finish = SmtReplayTermBridge.exact_left
      val rewrite = SmtReplayCanon.shared_rewriter_using finish
        {whole = whole, node = Lib.K (Lib.K NONE)}
      (* Remove identical children on the original DAG before opening any
         regions. An opposite idempotent gate can otherwise trigger a full
         projection of a growing shared region at every exposure. *)
      fun collapse dest law t =
        let val (left, right) = dest t in
          if Susp.force order (left, right) = EQUAL then
            SOME (Thm.INST
              [{redex = SmtSkeletonProve.idempotent_variable, residue = left}]
              law)
          else NONE
        end
      fun idempotent_node t =
        if boolSyntax.is_conj t then collapse boolSyntax.dest_conj
          SmtSkeletonProve.conj_idempotent t
        else if boolSyntax.is_disj t then collapse boolSyntax.dest_disj
          SmtSkeletonProve.disj_idempotent t
        else NONE
      val idempotents = SmtReplayCanon.new_shared_rewriter finish
        {whole = Lib.K NONE, node = idempotent_node}
      fun normalize target =
        case idempotents target of
          NONE => rewrite target
        | SOME first =>
            case rewrite (boolSyntax.rhs (Thm.concl first)) of
              NONE => SOME first
            | SOME next => SOME (Thm.TRANS first next)
    in
      fn target => Option.map (fn equation =>
        (boolSyntax.rhs (Thm.concl equation), Thm.EQ_MP (Thm.SYM equation)))
        (normalize target)
    end
  end

  fun add atoms branch theorem =
    let
      val seen = Susp.delay SmtReplayCanon.new_pointer_table
      fun formula branch theorem =
        if boolSyntax.is_conj (Thm.concl theorem) then
          conjunct_folder (Susp.force seen) (fn () => ()) literal branch
            theorem
        else literal branch theorem
      and literal (branch as {facts, literals, units, guards, cases} : branch)
                  theorem =
        let
          val concl = Thm.concl theorem
          fun rewritten equation = formula branch (Thm.EQ_MP equation theorem)
        in
          if Term.aconv concl boolSyntax.T then branch
          else if Term.aconv concl boolSyntax.F then raise Closed theorem
          else if boolSyntax.is_disj concl then
            {facts = facts, literals = literals, units = units, guards = guards,
             cases = theorem :: cases}
          else case Lib.total connective_conv concl of
            SOME equation => rewritten equation
          | NONE =>
            if is_conditional concl then
              {facts = facts, literals = literals, units = units,
               guards = theorem :: guards, cases = cases}
            else case Lib.total disequation_conv concl of
              SOME equation => rewritten equation
            | NONE => case literal_facts atoms theorem of
                SOME new =>
                  {facts = new @ facts, literals = theorem :: literals,
                   units = units, guards = guards, cases = cases}
              | NONE =>
                let
                  fun contradiction (negation, positive) =
                    raise Closed (Thm.MP (Thm.NOT_ELIM negation) positive)
                  fun complement unit =
                    let val other = Thm.concl unit in
                      if boolSyntax.is_neg concl andalso
                         #order atoms (other, boolSyntax.dest_neg concl) = EQUAL
                      then contradiction (theorem, unit)
                      else if boolSyntax.is_neg other andalso
                              #order atoms (concl, boolSyntax.dest_neg other) = EQUAL
                      then contradiction (unit, theorem)
                      else ()
                    end
                  val () = List.app complement units
                in
                  {facts = facts, literals = literals, units = theorem :: units,
                   guards = guards, cases = cases}
                end
        end
    in
      formula branch theorem
    end

  (* Admission through propositional cases. An interval needs an affine
     bound, a lower bound and an upper bound. A tail can supply either
     orientation once an affine bound is present. For each requirement
     track whether a branch can lack it, and whether such a branch can
     contain a nonlinear fact. The summary combines alternatives without
     distributing conjunction over disjunction. *)
  fun bounded_alternatives atoms root =
    let
      val (_, dense) = univariate_coefficients atoms
      val seen = SmtReplayCanon.new_pointer_table ()
      val nonlinear = ref false

      fun for_bounds combine ((a, l, u), (a', l', u')) =
        (combine (a, a'), combine (l, l'), combine (u, u'))
      fun together ((missing, hard), (missing', hard')) =
        (missing andalso missing',
         (hard andalso missing') orelse (missing andalso hard'))
      fun either ((missing, hard), (missing', hard')) =
        (missing orelse missing', hard orelse hard')
      fun summary (nonlinear, affine, lower, upper) =
        let fun missing bound = (not bound, not bound andalso nonlinear)
        in (missing affine, missing lower, missing upper) end
      fun fact f =
        case dense f of
          [_, slope] =>
            let val upper = is_negative slope
            in summary (false, true, not upper, upper) end
        | cs as _ :: _ :: _ :: _ =>
            (nonlinear := true;
             summary (true, false, excludes_tail false cs,
                      excludes_tail true cs))
        | _ => summary (false, false, false, false)

      fun branch ({facts, units, guards, cases, ...} : branch) =
        let
          fun propositional th =
            let val t = Thm.concl th
            in Term.is_var (if boolSyntax.is_neg t then boolSyntax.dest_neg t
                            else t) end
          val () = if null guards andalso List.all propositional units then ()
                   else raise OutsideUnivariate
          val base = List.foldl (fn (f, acc) =>
            for_bounds together (fact f, acc))
            (summary (false, false, false, false)) facts
        in
          List.foldl (fn (th, acc) =>
            for_bounds together (inspect (Thm.concl th), acc)) base cases
        end
      and inspect t =
        SmtPointerTable.memo seen t (fn () =>
          if boolSyntax.is_disj t then
            let val (l, r) = boolSyntax.dest_disj t
            in for_bounds either (inspect l, inspect r) end
          else branch (add atoms empty_branch (Thm.ASSUME t))
          handle Closed _ => ((false, false), (false, false), (false, false)))
      val (affine, lower, upper) = branch root
    in
      !nonlinear andalso
      not (#2 affine orelse #2 lower orelse #2 upper)
    end handle OutsideUnivariate => false

  (* What holds of the whole proof, above the branches. *)
  type context =
    {atoms : atoms,
     (* terms whose sign is still to be split on *)
     signs : Term.term list Susp.susp,
     (* the rewrites that the splits of this branch justify *)
     rewrites : (Term.term -> Thm.thm) list,
     instantiated : Term.term HOLset.set,
     cofactors : poly list,       (* the cofactors split on *)
     depth : int}

  val cofactor_depth = 2

  (* The facts of a branch, and that absolute values are not negative. *)
  fun branch_facts atoms ({facts, ...} : branch) =
    let
      fun nonnegative (id, known) =
        let val tm = atom_term atoms id in
          case Option.mapPartial (dest_unary abs_tm)
                 (Lib.total intrealSyntax.dest_real_of_int tm) of
            SOME d =>
              Option.valOf (literal_facts atoms
                (Thm.SPEC d integerTheory.INT_ABS_POS)) @ known
          | NONE => known
        end
      val used = List.foldl (fn ({poly, ...} : fact, used) =>
        Redblackmap.foldl (fn (m, _, used) => HOLset.addList (used, m))
          used poly) (HOLset.empty Int.compare) facts
    in
      HOLset.foldl nonnegative facts used
    end

  (* |- F if [theorem] closes the branch by linear arithmetic alone *)
  fun refuted_quickly atoms branch theorem =
    linear (branch_facts atoms (add atoms branch theorem))
    handle Closed contradiction => SOME contradiction

  fun all_formulas ({literals, units, guards, cases, ...} : branch) =
    literals @ units @ guards @ cases

  local
    val floor_bounds = Library.specialised_law
      HolSmtTheory.smt_int_floor_bounds
    val division = Library.specialised_law
      HolSmtTheory.smt_ediv_emod_division
    val smt_division = Library.specialised_law
      (Thm.GENL [``x:real``, ``y:real``] HolSmtTheory.SMT_RDIV_CANCEL_CLAUSE)
    val native_division = List.map Library.specialised_law
      [HolSmtTheory.real_div_cancel_clause, HolSmtTheory.real_div_zero_clause]
    fun floor_facts tm =
      Drule.CONJUNCTS (Library.law_specl floor_bounds [Term.rand tm])
    fun real_div_facts laws tm =
      let val operands = [Term.rand (Term.rator tm), Term.rand tm] in
        List.map (fn law => Library.law_specl law operands) laws
      end
  in
    fun euclidean_facts tm =
      [Library.law_specl division [Term.rand (Term.rator tm), Term.rand tm]]

    val operator_facts =
      [(intrealSyntax.INT_FLOOR_tm, floor_facts),
       (SmtReplayCanon.ediv_tm, euclidean_facts),
       (realSyntax.div_tm, real_div_facts native_division),
       (SmtReplayCanon.smt_rdiv_tm, real_div_facts [smt_division])]
  end

  val operator_arities = List.map (fn (operator, facts) =>
    (operator, List.length (#1 (boolSyntax.strip_fun (Term.type_of operator))),
     facts)) operator_facts

  fun operator_instance tm =
    let val (head, operands) = boolSyntax.strip_comb tm in
      Option.map #3 (List.find (fn (operator, arity, _) =>
        Term.same_const head operator andalso List.length operands = arity)
        operator_arities)
    end

  (* Collect distinct operator applications from the active polynomial
     atoms. The quotient and remainder share one division law. *)
  fun applications atoms (branch : branch) emitted =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      fun instance tm =
        case dest_division tm of
          SOME (SmtReplayCanon.Quotient, _, _) => SOME (tm, euclidean_facts)
        | SOME (SmtReplayCanon.Remainder, a, b) => SOME
            (Term.list_mk_comb (SmtReplayCanon.ediv_tm, [a, b]),
             euclidean_facts)
        | NONE =>
            if #mixed atoms andalso Term.is_comb tm then
              Option.map (fn facts => (tm, facts)) (operator_instance tm)
            else NONE
      fun add_instance tm (fresh, emitted) =
        case instance tm of
          NONE => (fresh, emitted)
        | SOME (key, facts) =>
            if HOLset.member (emitted, key) then (fresh, emitted)
            else ((key, facts) :: fresh, HOLset.add (emitted, key))
      fun walk tm state =
        if SmtPointerTable.mark seen tm then
          add_instance tm (List.foldl (fn (child, acc) => walk child acc) state
            (SmtResource.term_children tm))
        else state
      fun collect ({poly, ...} : fact, state) =
        Redblackmap.foldl (fn (m, _, state) =>
          List.foldl (fn (id, acc) => walk (atom_term atoms id) acc) state m)
          state poly
    in List.foldl collect ([], emitted) (#facts branch) end

  (* The first theorem that a method finds. *)
  fun first_of methods =
    case methods of
      [] => raise ERR "prove" "no method refutes the branch"
    | method :: rest =>
        (case method () of
           SOME theorem => theorem
         | NONE => first_of rest)

  (* Integer terms [q] such that some integer fact reads [u * q + rest]
     for an atom [u] of one of its nonlinear monomials, equations first. *)
  fun cofactors atoms (facts : fact list) =
    let
      val integer = intrealSyntax.is_real_of_int
      fun of_fact ({poly, ...} : fact) =
        if not (Redblackmap.foldl (fn (m, c, ok) => ok andalso
                  Arbrat.denominator c = Arbnum.one andalso
                  List.all (integer o atom_term atoms) m) true poly)
        then []
        else
          let
            val candidates = Redblackmap.foldl (fn (m, _, set) =>
              if is_nonlinear_monomial m then HOLset.addList (set, m)
              else set) (HOLset.empty Int.compare) poly
            fun cofactor u =
              Redblackmap.foldl (fn (m, c, sum) =>
                if List.exists (fn b => b = u) m then
                  add_monomial (sum, erase_factor u m, c)
                else sum) zero_poly poly
          in
            List.filter (not o Option.isSome o constant)
              (List.map cofactor (HOLset.listItems candidates))
          end
      fun positive (p : poly) =
        case Redblackmap.listItems p of
          [] => p
        | (_, c) :: _ => if is_negative c then pneg p else p
      val ordered = List.map #1 (equations facts) @ facts
      val all =
        List.map positive (List.concat (List.map of_fact ordered))
      fun unique [] = []
        | unique (p :: rest) =
            p :: unique (List.filter (fn q => not (same (p, q))) rest)
    in
      unique all
    end

  fun integer_term atoms (p : poly) =
    let
      fun monomial (m, c) =
        List.foldl (fn (a, t) => intSyntax.mk_mult
          (t, intrealSyntax.dest_real_of_int (atom_term atoms a)))
          (intSyntax.term_of_int (Arbrat.toAInt c)) m
    in
      case List.map monomial (Redblackmap.listItems p) of
        [] => intSyntax.zero_tm
      | t :: ts => List.foldl (fn (u, v) => intSyntax.mk_plus (v, u)) t ts
    end

  (* Open the dividend binder on the small schema. Substituting a symbolic
     divisor under that binder can reopen and copy every path to it. *)
  val negative_divisor =
    let
      val ty = intSyntax.int_ty
      val a = Term.genvar ty
      val d = Term.genvar ty
      val rule = Thm.SPEC d HolSmtTheory.smt_int_negative_divisor
      val (premise, _) = boolSyntax.dest_imp (Thm.concl rule)
      val laws = Drule.CONJUNCTS (Thm.MP rule (Thm.ASSUME premise))
      fun schema index = Thm.DISCH premise (Thm.SPEC a (List.nth (laws, index)))
      val remainder = schema 1
      val quotient = schema 2
      fun instantiate operation dividend divisor fact =
        Thm.MP (Thm.INST [{redex = a, residue = dividend},
                          {redex = d, residue = divisor}]
          (case operation of SmtReplayCanon.Remainder => remainder
                           | SmtReplayCanon.Quotient => quotient)) fact
    in instantiate end

  (* Rewrites the left side of [equation] only: the variables of a fact that
     a split justifies are not to be instantiated. *)
  fun exactly order equation tm =
    if order (tm, boolSyntax.lhs (Thm.concl equation)) = EQUAL then
      SmtReplayTermBridge.exact_left tm equation
    else raise Conv.UNCHANGED

  (* |- F from the hypotheses of the theorems of the branch and the
     rewrites of the context *)
  fun refute context branch = refute_branch (Lib.K ()) context branch

  and refute_branch observe (context : context) (branch : branch) : Thm.thm =
    let val facts = branch_facts (#atoms context) branch in
      case linear facts of
        SOME theorem => theorem
      | NONE => close observe context branch facts
    end

  (* [add], then [refute] *)
  and refute_with (context : context) branch theorem =
    refute context (add (#atoms context) branch theorem)
    handle Closed contradiction => contradiction

  (* The branch with [fact] added and everything rewritten by [extra], which
     [fact] justifies.  Earlier rewrites have been applied already, and would
     erase the facts that justify them. *)
  and split_on (context : context) branch fact signs extra =
    let
      val {atoms, rewrites, instantiated, cofactors, depth, ...} = context
      val context =
        {atoms = atoms, signs = signs, rewrites = extra @ rewrites,
         instantiated = instantiated, cofactors = cofactors, depth = depth}
    in
      refute context
        (List.foldl (fn (theorem, branch) =>
           add atoms branch (normalise_rule atoms extra theorem))
           (add atoms empty_branch fact) (all_formulas branch))
      handle Closed contradiction => contradiction
    end

  and split_sign context branch d rest =
    let
      val atoms = #atoms context
      val order = #order atoms
      val nonnegative = intSyntax.mk_leq (intSyntax.zero_tm, d)
      val negative = intSyntax.mk_less (d, intSyntax.zero_tm)
      val total = Thm.SPEC d HolSmtTheory.smt_int_sign
      val remaining = Susp.delay (fn () => rest)
      fun case_nonnegative fact =
        split_on context branch fact remaining
          [exactly order (apply_rule (Thm.CONJUNCT1
             HolSmtTheory.smt_int_abs_sign) fact)]
      fun case_negative fact =
        let
          val absolute = exactly order (apply_rule (Thm.CONJUNCT2
             HolSmtTheory.smt_int_abs_sign) fact)
          (* The rewritten divisor is under a negation in the quotient. *)
          val operand = Conv.RAND_CONV (int_poly_conv atoms)
          fun division tm =
            case dest_division tm of
              SOME (operation, a, b) =>
                if order (b, d) = EQUAL then
                  let
                    val equation = exactly order
                      (negative_divisor operation a d fact) tm
                    val rhs = boolSyntax.rhs (Thm.concl equation)
                    val normalize = case operation of
                        SmtReplayCanon.Remainder => operand
                      | SmtReplayCanon.Quotient => Conv.RAND_CONV operand
                  in Thm.TRANS equation
                       (SmtReplayTermBridge.exact_left rhs (normalize rhs)) end
                else raise Conv.UNCHANGED
            | NONE => raise Conv.UNCHANGED
        in split_on context branch fact remaining [absolute, division] end
    in
      case refuted_quickly atoms branch (Thm.ASSUME negative) of
        SOME contradiction =>
          case_nonnegative (Thm.DISJ_CASES total
            (Thm.ASSUME nonnegative)
            (Drule.CONTR nonnegative contradiction))
      | NONE =>
        case refuted_quickly atoms branch (Thm.ASSUME nonnegative) of
          SOME contradiction =>
            case_negative (Thm.DISJ_CASES total
              (Drule.CONTR negative contradiction) (Thm.ASSUME negative))
        | NONE =>
            Thm.DISJ_CASES total
              (case_nonnegative (Thm.ASSUME nonnegative))
              (case_negative (Thm.ASSUME negative))
    end

  and split_real_sign (context : context) branch divisor rest =
    let
      val {atoms, rewrites, instantiated, cofactors, depth, ...} = context
      val context =
        {atoms = atoms, signs = Susp.delay (fn () => rest),
         rewrites = rewrites, instantiated = instantiated,
         cofactors = cofactors, depth = depth}
    in refute_with context branch
         (Thm.SPEC divisor HolSmtTheory.smt_real_sign_split)
    end

  and split_guard (context : context) (branch : branch) guard =
    let
      val atoms = #atoms context
      fun innermost tm =
        let
          val found = ref tm
          val _ = SmtResource.exists_dag (fn t =>
            boolSyntax.is_cond t andalso (found := t; true)) tm
          val (condition, _, _) = boolSyntax.dest_cond (!found)
        in
          if is_conditional condition then innermost condition
          else condition
        end
      val condition = innermost (Thm.concl guard)
      val condition =
        if boolSyntax.is_neg condition then boolSyntax.dest_neg condition
        else condition
      val negation = boolSyntax.mk_neg condition
      fun with_rewrite fact equation =
        split_on context branch fact (#signs context)
          [exactly (#order atoms) equation]
      fun holds fact = with_rewrite fact (Drule.EQT_INTRO fact)
      fun fails fact = with_rewrite fact (Drule.EQF_INTRO fact)
    in
      case refuted_quickly atoms branch (Thm.ASSUME negation) of
        SOME contradiction =>
          holds (Thm.CCONTR condition contradiction)
      | NONE =>
        case refuted_quickly atoms branch (Thm.ASSUME condition) of
          SOME contradiction =>
            fails (Thm.NOT_INTRO (Thm.DISCH condition contradiction))
        | NONE =>
            Thm.DISJ_CASES (Thm.SPEC condition boolTheory.EXCLUDED_MIDDLE)
              (holds (Thm.ASSUME condition))
              (fails (Thm.ASSUME negation))
    end

  (* Split the disjunction with the fewest disjuncts left open. *)
  and split_case (context : context)
                 (branch as {cases, ...} : branch) =
    let
      val atoms = #atoms context
      fun has_two_open_disjuncts theorem =
        let
          val seen = SmtReplayCanon.new_pointer_table ()
          val base = set_cases [] branch
          fun count tm open_count =
            if open_count = 2 orelse not (SmtPointerTable.mark seen tm) then
              open_count
            else if boolSyntax.is_disj tm then
              let val (l, r) = boolSyntax.dest_disj tm in
                count r (count l open_count)
              end
            else if Option.isSome (refuted_quickly atoms base (Thm.ASSUME tm))
            then open_count
            else open_count + 1
        in count (Thm.concl theorem) 0 = 2 end
      fun choose [theorem] skipped = (theorem, skipped)
        | choose (theorem :: rest) skipped =
            if not (has_two_open_disjuncts theorem) then
              (theorem, skipped @ rest)
            else choose rest (theorem :: skipped)
        | choose [] _ = raise ERR "split_case" "no disjunction"
      val (chosen, remaining) = choose cases []
      val rest = set_cases remaining branch
      val proved = ref (Redblackmap.mkDict (#order atoms))
      (* Each subdisjunction is proved under the same remaining facts. *)
      fun split tm = memo proved (fn _ =>
        if boolSyntax.is_disj tm then
          let val (l, r) = boolSyntax.dest_disj tm in
            Thm.DISJ_CASES (Thm.ASSUME tm) (split l) (split r)
          end
        else refute_with context rest (Thm.ASSUME tm)) tm
    in
      Drule.PROVE_HYP chosen (split (Thm.concl chosen))
    end

  (* Try products on the current facts before normalizing divisor signs or
     adding the division equations and bounds. *)
  and close observe (context : context) (branch : branch) facts =
    let
      val {atoms, signs, rewrites, instantiated, cofactors = used, depth} =
        context
      val substituted = substitute atoms facts
      val linear_result = Option.mapPartial linear substituted
      fun generate () =
        let
          val current = distinct_facts (Option.getOpt (substituted, facts))
          val univariate = Susp.delay (fn () =>
            bounded_polynomials atoms current)
          val () =
            if null (#units branch) andalso null (#cases branch) andalso
               null (#guards branch)
            then observe (fn () =>
              case Susp.force univariate of
                SOME (_, bounds, _) => has_interval bounds
              | NONE => false)
            else ()
          val pairs = Susp.delay (fn () => products current)
          fun linear_with [] = NONE
            | linear_with extra = linear (distinct_facts (current @ extra))
          fun with_operator_facts otherwise =
            let
              val (fresh, seen) = applications atoms branch instantiated
              fun add_application ((tm, facts), branch) =
                List.foldl (fn (th, branch) =>
                  add atoms branch (normalise_rule atoms rewrites th))
                  branch (facts tm)
            in
              if null fresh then otherwise ()
              else
                (let
                   val augmented =
                     List.foldl add_application branch (List.rev fresh)
                   (* Keep the innermost division clauses first when choosing
                      a case to split. *)
                   val ordered = set_cases (List.rev (#cases augmented))
                     augmented
                 in refute
                   {atoms = atoms, signs = signs, rewrites = rewrites,
                    instantiated = seen, cofactors = used, depth = depth}
                   ordered
                 end handle Closed contradiction => contradiction)
            end
          fun remaining_methods () =
            let
              fun by_cofactor () =
                if depth = 0 then NONE
                else
                  let
                    fun split q =
                      let
                        val _ = not (List.exists (fn p => same (p, q)) used)
                          orelse raise ERR "cofactor" "used on this branch"
                        val context =
                          {atoms = atoms, signs = signs, rewrites = rewrites,
                           instantiated = instantiated, cofactors = q :: used,
                           depth = depth - 1}
                      in
                        refute_with context branch
                          (Thm.SPEC (integer_term atoms q)
                             HolSmtTheory.smt_int_cofactor_split)
                      end
                  in
                    Lib.total (Lib.tryfind split) (cofactors atoms facts)
                  end
            in
              first_of [fn () => Option.mapPartial
                (Library.arith_profile "univariate" (univariate_prove atoms))
                (Susp.force univariate), by_cofactor, fn () =>
                if depth < cofactor_depth then NONE
                else
                  let val (related, deferred) = Susp.force pairs in
                    case Susp.force deferred of
                      [] => NONE
                    | other => linear_with (related @ other)
                  end]
            end
        in
          case factor_prove atoms current of
            SOME theorem => theorem
          | NONE =>
            (case linear_with (#1 (Susp.force pairs)) of
               SOME theorem => theorem
             | NONE => case #guards branch of
                guard :: _ => split_guard context branch guard
              | [] =>
                  if not (null (#cases branch)) then split_case context branch
                  else case Susp.force signs of
                    d :: rest =>
                      if Term.type_of d = intSyntax.int_ty then
                        split_sign context branch d rest
                      else with_operator_facts
                        (fn () => split_real_sign context branch d rest)
                  | [] => with_operator_facts remaining_methods)
        end
    in
      case linear_result of SOME theorem => theorem | NONE => generate ()
    end

  (* The terms to split on: the divisors, and the arguments of absolute
     values that also occur outside them. *)
  fun sign_terms order tm =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val seen_inside = SmtReplayCanon.new_pointer_table ()
      val absolutes = ref (HOLset.empty order, [])
      val divisors = ref (HOLset.empty order, [])
      val real_divisors = ref (HOLset.empty order, [])
      val outside = ref (HOLset.empty order)
      fun note terms t =
        let val (set, ordered) = !terms in
          if HOLset.member (set, t) then ()
          else terms := (HOLset.add (set, t), t :: ordered)
        end
      fun note_divisor t =
        case dest_division t of
          SOME (_, _, b) => note divisors b
        | NONE =>
            if symbolic_real_division t then note real_divisors (Term.rand t)
            else ()
      fun walk t =
        if SmtPointerTable.mark seen t then
          (case dest_unary abs_tm t of
             SOME _ => note absolutes t
           | NONE =>
               (note_divisor t;
                if Term.is_var t then outside := HOLset.add (!outside, t)
                else ();
                List.app walk (SmtResource.term_children t)))
        else ()
      (* what is inside an absolute value: its divisions only *)
      fun inside t =
        if SmtPointerTable.mark seen_inside t then
          (note_divisor t; List.app inside (SmtResource.term_children t))
        else ()
      val () = walk tm
      val () = List.app (inside o Term.rand) (#2 (!absolutes))
      val literal = intSyntax.is_int_literal
      fun absolute d = Option.isSome (dest_unary abs_tm d)
      val (_, divisors) = !divisors
      val divisors =
        List.filter (fn d => not (literal d) andalso not (absolute d)) divisors
      val divided = HOLset.fromList order divisors
      val occurs_outside = SmtResource.exists_dag (fn t =>
        Term.is_var t andalso HOLset.member (!outside, t))
      val arguments =
        List.filter (fn d => not (literal d) andalso
          not (HOLset.member (divided, d)) andalso occurs_outside d)
          (List.map Term.rand (#2 (!absolutes)))
    in
      List.rev divisors @ arguments @ List.rev (#2 (!real_divisors))
    end

  (* An equation that follows from equations by the ring axioms, which say
     nothing about division and on which its search may not terminate. *)
  fun ring_prove has_division tm =
    let
      val (antecedents, conclusion) = boolSyntax.strip_imp_only tm
      val ty = Term.type_of (#1 (boolSyntax.dest_eq conclusion))
      val ring =
        if ty = intSyntax.int_ty then intLib.INT_RING
        else if ty = realSyntax.real_ty then RealField.REAL_RING
        else raise ERR "ring_prove" "not an equation between numbers"
      val _ = if has_division () then raise ERR "ring_prove" "division" else ()
      fun check t =
        if Term.type_of (#1 (boolSyntax.dest_eq t)) = ty then ()
        else raise ERR "ring_prove" "antecedent is not a ring equation"
    in
      if List.exists boolSyntax.is_conj antecedents then
        let
          val seen = SmtReplayCanon.new_pointer_table ()
          fun collect equations th = (check (Thm.concl th); th :: equations)
          val project = conjunct_folder seen (fn () => ()) collect
          val (projections, close) = implication_premises tm
          val equations = List.rev (List.foldl (fn (p, acc) =>
            project acc p) [] projections)
          val goal = boolSyntax.list_mk_imp (List.map Thm.concl equations,
            conclusion)
        in
          close (Drule.LIST_MP equations (ring goal))
        end
      else (List.app check antecedents; ring tm)
    end

  fun refutation observe mixed tm =
    let
      val atoms = new_atoms mixed
      val prepared =
        case normalise atoms [] tm of
          NONE => Thm.REFL tm
        | SOME equation => equation
      val goal = boolSyntax.rhs (Thm.concl prepared)
      val context =
        {atoms = atoms,
         signs = Susp.delay (fn () => sign_terms (#order atoms) goal),
         rewrites = [], instantiated = HOLset.empty (#order atoms),
         cofactors = [], depth = cofactor_depth}
      (* Work from the projected premises to preserve shared operands in the
         implication. *)
      val (_, conclusion) = boolSyntax.strip_imp_only goal
      val (premises, close) = implication_premises goal
      val theorem =
        if Term.aconv goal boolSyntax.T then boolTheory.TRUTH
        else close (Thm.CCONTR conclusion
          (let
             val branch = List.foldl
               (fn (fact, branch) => add atoms branch fact)
               empty_branch premises
             val branch = add atoms branch
               (Thm.ASSUME (boolSyntax.mk_neg conclusion))
             val coverage = Susp.delay (fn () =>
               bounded_alternatives atoms branch)
             val () = observe (fn () => Susp.force coverage)
           in refute_branch observe context branch end
           handle Closed contradiction => contradiction))
    in
      Thm.EQ_MP (Thm.SYM prepared) theorem
    end

  (* Schedule the compact proof when either operand contains a division.
     Dividend abstraction itself only applies to the Euclidean laws. *)
  val other_divisions =
    [numSyntax.div_tm, numSyntax.mod_tm, intSyntax.div_tm, intSyntax.mod_tm,
     intSyntax.quot_tm, intSyntax.rem_tm, realSyntax.div_tm,
     SmtReplayCanon.smt_rdiv_tm]

  fun is_division t =
    if Term.is_comb t andalso Term.is_comb (Term.rator t) then
      let val head = Term.rator (Term.rator t) in
        SmtReplayCanon.is_euclidean_application t orelse
        List.exists (Term.same_const head) other_divisions
      end
    else false

  type plan =
    {euclidean : unit -> bool, nested : unit -> bool, mixed : unit -> bool,
     bounded : unit -> bool,
     project : unit -> Term.term * (Thm.thm -> Thm.thm),
     prove : unit -> Thm.thm}

  fun plan tm : plan =
    let
      val bounded = ref (fn () => false)
      val contains = Susp.delay SmtReplayCanon.new_pointer_table
      fun contains_division t =
        let val seen = Susp.force contains in
          case SmtPointerTable.probe seen t of
            SmtPointerTable.Bound result => result
          | SmtPointerTable.Unbound place =>
              let
                val result = is_division t orelse
                  List.exists contains_division (SmtResource.term_children t)
                val () = SmtPointerTable.settle seen place t result
              in result end
        end
      fun nested t =
        contains_division (Term.rand (Term.rator t)) orelse
        contains_division (Term.rand t)
      fun mixed_operator t =
        (intrealSyntax.is_real_of_int t andalso
         not (intSyntax.is_int_literal (Term.rand t))) orelse
        floor_application t orelse symbolic_real_division t orelse
        native_division_at_zero t
      val sites = Susp.delay (fn () =>
        if Library.exists_shared_subterm
             (fn t => is_division t orelse mixed_operator t) tm then
          let
            val found = ref []
            val mixed = ref false
            val opaque = ref []
            fun visit t =
              (if is_division t then
                 (found := t :: !found;
                  if smt_division_at_zero t then opaque := t :: !opaque
                  else ())
               else ();
               if not (!mixed) andalso mixed_operator t then mixed := true
               else ())
            val () = SmtResource.app_dag visit tm
          in {divisions = List.rev (!found), mixed = !mixed, opaque = !opaque}
          end
        else {divisions = [], mixed = false, opaque = []})
      fun mixed () =
        let val sites = Susp.force sites in
          #mixed sites orelse not (List.null (#opaque sites))
        end
      fun compact method target =
        case if SmtReplayCanon.shared target then
               Lib.total SmtReplayCanon.shared_polynomial_form target
             else NONE of
          SOME (goal, restore) => restore (method goal)
        | NONE => method target
      val junctions = Susp.delay new_junction_projection
      fun compose transform (target, restore) =
        case transform target of
          SOME (small, transport) => (small, restore o transport)
        | NONE => (target, restore)
      fun compact_formula target =
        compose (Susp.force junctions)
          (compose project_implications (target, Lib.I))
      val shared = Susp.delay (fn () => mixed () andalso
        SmtReplayCanon.shared_skeleton Term.is_comb tm)
      val boolean_goal = Susp.delay (fn () =>
        if Susp.force shared then compact_formula tm else (tm, Lib.I))
      fun formula target =
        if Portable.pointer_eq (target, tm) then Susp.force boolean_goal
        else if Susp.force shared then compact_formula target
        else (target, Lib.I)
      (* Share the compact residual and restoration across native rungs.
         Keep cast and floor boundaries while compacting their operands. *)
      val native_goal = Susp.delay (fn () =>
        let
          val shared = Susp.force shared
          val zero_divisions = #opaque (Susp.force sites)
        in
          if not shared andalso List.null zero_divisions then (tm, Lib.I)
          else
            let
              val order = SmtSkeletonProve.new_semantic_order ()
              val opaque = ref (HOLset.fromList order zero_divisions)
              fun interpreted t =
                SmtReplayCanon.proposition t
                orelse SmtReplayCanon.real_polynomial t
                orelse boolSyntax.is_cond t orelse floor_application t
                orelse intrealSyntax.is_real_of_int t
                orelse intSyntax.is_absval t orelse intSyntax.is_exp t
                orelse SmtReplayCanon.is_euclidean_application t
                orelse SmtReplayCanon.is_smt_rdiv t
              val seen = SmtReplayCanon.new_pointer_table ()
              fun visit t =
                if Term.is_comb t andalso SmtPointerTable.mark seen t then
                  if not (interpreted t) andalso
                     SmtReplayCanon.shared_skeleton Term.is_comb t then
                    opaque := HOLset.add (!opaque, t)
                  else List.app visit (#2 (boolSyntax.strip_comb t))
                else ()
              val () = if shared then visit tm else ()
              val (goal, restore) =
                case HOLset.listItems (!opaque) of
                  [] => (tm, Lib.I)
                | leaves => Library.prepare_arithmetic_abstraction leaves tm
            in
              let
                val (compact_goal, transport) = formula goal
                val compacted = (compact_goal, restore o transport)
              in
                if shared then
                  compose (Lib.total
                    (SmtReplayCanon.shared_polynomial_form_under Term.is_comb))
                    compacted
                else if SmtReplayCanon.shared goal andalso
                        not (Portable.pointer_eq (goal, tm)) then
                  compose (Lib.total SmtReplayCanon.shared_polynomial_form)
                    compacted
                else compacted
              end
            end
        end)
      fun project () = Susp.force native_goal
      val euclidean = Susp.delay (fn () => List.filter
        SmtReplayCanon.is_euclidean_application
          (#divisions (Susp.force sites)))
      val has_nested = Susp.delay (fn () =>
        List.exists nested (#divisions (Susp.force sites)))
      fun has_real_division () =
        List.exists real_division (#divisions (Susp.force sites))
      fun refute target =
        let
          val (goal, restore) = formula target
          val prove =
            refutation (fn classify => bounded := classify) (mixed ())
        in
          restore (case #opaque (Susp.force sites) of
            [] => prove goal
          | _ => compact prove goal)
        end
      fun has_euclidean () = not (null (Susp.force euclidean))
      fun abstractions () =
        let
          val seen = Susp.delay SmtReplayCanon.new_pointer_table
          val found = ref (HOLset.empty (SmtSkeletonProve.new_semantic_order ()))
          fun add t = found := HOLset.add (!found, t)
          fun shares_application t =
            let
              val nodes = SmtReplayCanon.new_pointer_table ()
              fun visit u = Term.is_comb u andalso
                (not (SmtPointerTable.mark nodes u) orelse
                 visit (Term.rator u) orelse visit (Term.rand u))
            in visit t end
          (* Keep the operators the integer refuter interprets. An opaque
             divisor atom can stand for any value, including one expressed
             by a large shared application. *)
          val transparent = abs_tm :: intSyntax.min_tm :: intSyntax.max_tm ::
            ring_operators
          fun collect t =
            if Term.is_comb t andalso Term.type_of t = intSyntax.int_ty andalso
               SmtPointerTable.mark (Susp.force seen) t andalso
               not (intSyntax.is_int_literal t) then
              let val (head, args) = boolSyntax.strip_comb t in
                if is_division t orelse boolSyntax.is_cond t orelse
                   List.exists (Term.same_const head) transparent then
                  List.app collect args
                else if shares_application t then add t else ()
              end
            else ()
          fun note t =
            (case dest_division t of
               SOME (_, a, _) => if contains_division a then add a else ()
             | NONE => ();
             collect (Term.rand t))
        in
          List.app note (Susp.force euclidean);
          HOLset.listItems (!found)
        end
      fun prove () =
        if Library.has_quantifier tm then
          raise ERR "prove" "quantified arithmetic goal"
        else (ring_prove (fn () =>
          has_euclidean () orelse mixed () orelse has_real_division ()) tm
        handle Feedback.HOL_ERR _ =>
          case abstractions () of
            [] => refute tm
          | atoms =>
              (Library.prove_abstracting_atoms_with {native_fallback = false}
                 refute atoms tm
               handle Feedback.HOL_ERR _ => refute tm))
    in
      {euclidean = has_euclidean, nested = fn () => Susp.force has_nested,
       mixed = mixed, bounded = fn () => (!bounded) (), project = project,
       prove = prove}
    end

  fun prove tm = #prove (plan tm) ()

end
