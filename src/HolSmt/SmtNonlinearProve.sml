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
    if n = 0 then pconst Arbrat.one else pmul (p, ppow (p, n - 1))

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

  type atoms =
    {ids : (Term.term, int) Redblackmap.dict ref,
     terms : (int, Term.term) Redblackmap.dict ref,
     int_polys : (Term.term, poly) Redblackmap.dict ref,
     real_polys : (Term.term, poly) Redblackmap.dict ref,
     (* the variables of [int_poly_conv] *)
     leaves : (Term.term, Term.term) Redblackmap.dict ref}

  fun new_atoms () : atoms =
    {ids = ref (Redblackmap.mkDict Term.compare),
     terms = ref (Redblackmap.mkDict Int.compare),
     int_polys = ref (Redblackmap.mkDict Term.compare),
     real_polys = ref (Redblackmap.mkDict Term.compare),
     leaves = ref (Redblackmap.mkDict Term.compare)}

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

  fun literal_exponent tm =
    Option.map Arbnum.toInt (Lib.total numSyntax.dest_numeral tm)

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

  fun conj_mp lemma a b = Drule.MATCH_MP lemma (Thm.CONJ a b)

  val poly_conv = Conv.QCONV RealField.REAL_POLY_CONV

  (* |- s = t, for terms with the same polynomial normal form *)
  fun same_poly (s, t) =
    Thm.TRANS (poly_conv s) (Thm.SYM (poly_conv t))

  (* replace the right-hand side [e] of |- 0 <= e *)
  fun replace_bound theorem equation =
    Thm.EQ_MP (Thm.AP_TERM (Term.rator (Thm.concl theorem)) equation) theorem

  fun bound theorem = Term.rand (Thm.concl theorem)

  val push_real_of_int = Conv.QCONV (Rewrite.PURE_REWRITE_CONV
    [intrealTheory.real_of_int_add, intrealTheory.real_of_int_sub,
     intrealTheory.real_of_int_neg, intrealTheory.real_of_int_mul,
     intrealTheory.real_of_int_num, HolSmtTheory.real_of_int_pow])

  fun rand_rand conv = Conv.CONV_RULE (Conv.RAND_CONV conv)

  (* The facts of one arithmetic literal |- l: [NONE] if [l] is no
     comparison of numbers. *)
  fun literal_facts atoms theorem : fact list option =
    let
      val concl = Thm.concl theorem
      fun real_fact strict (small, large) proof =
        {poly = psub (real_poly atoms large, real_poly atoms small),
         strict = strict, proof = proof}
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
                Thm.EQ_MP (Thm.SYM (Drule.SPECL [b, a] realTheory.REAL_SUB_LE))
                  theorem)]
            end
          else if realSyntax.is_less concl then
            let val (a, b) = realSyntax.dest_less concl in
              SOME [real_fact true (a, b) (fn () =>
                Thm.EQ_MP (Thm.SYM (Drule.SPECL [b, a] realTheory.REAL_SUB_LT))
                  theorem)]
            end
          else if intSyntax.is_leq concl then
            SOME [int_fact false (intSyntax.dest_leq concl) (fn () =>
              rand_rand push_real_of_int
                (Drule.MATCH_MP HolSmtTheory.smt_int_le_real theorem))]
          else if intSyntax.is_less concl then
            SOME [int_fact true (intSyntax.dest_less concl) (fn () =>
              rand_rand push_real_of_int
                (Drule.MATCH_MP HolSmtTheory.smt_int_lt_real theorem))]
          else NONE
        end
      fun both (l, r) = SOME (Option.valOf l @ Option.valOf r)
      fun equation (a, b) =
        if Term.type_of a = intSyntax.int_ty then
          let
            val (l, r) = Drule.CONJ_PAIR
              (Drule.MATCH_MP HolSmtTheory.smt_int_eq_le theorem)
          in both (comparison l, comparison r) end
        else if Term.type_of a = realSyntax.real_ty then
          let
            val (l, r) = Drule.CONJ_PAIR (Thm.EQ_MP
              (Thm.SYM (Drule.SPECL [a, b] realTheory.REAL_LE_ANTISYM))
              theorem)
          in both (comparison l, comparison r) end
        else NONE
      fun negation atom =
        let
          fun flip lemma (a, b) =
            comparison (Thm.EQ_MP (Drule.SPECL [a, b] lemma) theorem)
        in
          if realSyntax.is_leq atom then
            flip realTheory.REAL_NOT_LE (realSyntax.dest_leq atom)
          else if realSyntax.is_less atom then
            flip realTheory.REAL_NOT_LT (realSyntax.dest_less atom)
          else if intSyntax.is_leq atom then
            flip integerTheory.INT_NOT_LE (intSyntax.dest_leq atom)
          else if intSyntax.is_less atom then
            flip integerTheory.INT_NOT_LT (intSyntax.dest_less atom)
          else NONE
        end
    in
      if boolSyntax.is_neg concl then negation (boolSyntax.dest_neg concl)
      else if boolSyntax.is_eq concl then
        equation (boolSyntax.dest_eq concl)
      else comparison theorem
    end

  (* |- F from nonnegative multiples of facts whose sum is a negative
     constant, or zero with a strict fact among them *)
  fun certificate (used : (fact * Arbrat.rat) list) =
    let
      fun scaled ({proof, strict, ...} : fact, factor) =
        let val theorem = proof () in
          if Arbrat.compare (factor, Arbrat.one) = EQUAL then (theorem, strict)
          else
            let
              val positive = Drule.EQT_ELIM (RealField.REAL_RAT_LT_CONV
                (realSyntax.mk_less (RealArith.term_of_rat Arbrat.zero,
                                     RealArith.term_of_rat factor)))
            in
              if strict then
                (conj_mp realTheory.REAL_LT_MUL positive theorem, true)
              else
                (conj_mp realTheory.REAL_LE_MUL
                   (Drule.MATCH_MP realTheory.REAL_LT_IMP_LE positive)
                   theorem, false)
            end
        end
      fun add ((b, bs), (a, sa)) =
        case (sa, bs) of
          (true, true) => (conj_mp realTheory.REAL_LT_ADD a b, true)
        | (true, false) => (conj_mp realTheory.REAL_LTE_ADD a b, true)
        | (false, true) => (conj_mp realTheory.REAL_LET_ADD a b, true)
        | (false, false) => (conj_mp realTheory.REAL_LE_ADD a b, false)
      val (sum, strict) =
        case List.map scaled used of
          [] => raise ERR "certificate" "no facts"
        | first :: rest => List.foldl add first rest
      val total = replace_bound sum (poly_conv (bound sum))
      val compare_conv =
        if strict then RealField.REAL_RAT_LT_CONV
        else RealField.REAL_RAT_LE_CONV
    in
      Thm.EQ_MP (compare_conv (Thm.concl total)) total
    end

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

  fun product ({poly = p, strict = s, proof = f} : fact,
               {poly = q, strict = t, proof = g} : fact) : fact =
    {poly = pmul (p, q), strict = s andalso t,
     proof = fn () =>
       if s andalso t then conj_mp realTheory.REAL_LT_MUL (f ()) (g ())
       else
         let
           fun weak strict theorem =
             if strict then
               Drule.MATCH_MP realTheory.REAL_LT_IMP_LE theorem
             else theorem
         in
           conj_mp realTheory.REAL_LE_MUL (weak s (f ())) (weak t (g ()))
         end}

  fun is_nonlinear_monomial (_ :: _ :: _) = true
    | is_nonlinear_monomial _ = false

  fun monomials (facts : fact list) =
    List.foldl (fn ({poly, ...}, set) =>
      Redblackmap.foldl (fn (m, _, set) => HOLset.add (set, m)) set poly)
      (HOLset.empty compare_monomial) facts

  (* The products of pairs of facts: with [all] false, only those whose
     nonlinear monomials all occur in some fact. *)
  fun products all (facts : fact list) =
    let
      val known = monomials facts
      fun relevant ({poly, ...} : fact) =
        all orelse
        Redblackmap.foldl (fn (m, _, ok) => ok andalso
          (not (is_nonlinear_monomial m) orelse HOLset.member (known, m)))
          true poly
      val useful = List.filter (fn {poly, ...} : fact =>
        not (Option.isSome (constant poly))) facts
      fun pairs [] acc = acc
        | pairs (f :: rest) acc =
            pairs rest (List.foldl (fn (g, acc) =>
              let val h = product (f, g)
              in if relevant h then h :: acc else acc end) acc (f :: rest))
    in
      pairs useful []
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
        padd (sum, pmul (rest, ppow (s, length here)))
      end) zero_poly p

  (* Replace every atom that an equation defines. *)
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
      if HOLset.isEmpty nonlinear then facts
      else case choose (equations facts) of
        NONE => facts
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
                Drule.MATCH_MP (Drule.MATCH_MP (Drule.MATCH_MP
                  HolSmtTheory.smt_real_eq_by_bounds nonzero) e) e'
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
            substitute atoms (List.map replace rest)
          end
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
  val ediv_tm = Term.prim_mk_const {Thy = "integer", Name = "ediv"}
  val emod_tm = Term.prim_mk_const {Thy = "integer", Name = "emod"}

  fun dest_unary c tm =
    let val (f, x) = Term.dest_comb tm
    in if Term.same_const f c then SOME x else NONE end
    handle Feedback.HOL_ERR _ => NONE

  fun dest_division tm =
    case boolSyntax.strip_comb tm of
      (f, [a, b]) =>
        if Term.same_const f ediv_tm orelse Term.same_const f emod_tm then
          SOME (f, a, b)
        else NONE
    | _ => NONE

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
              if Term.same_const f emod_tm then
                Drule.SPECL [a, b] HolSmtTheory.smt_emod_neg
              else
                Drule.MATCH_MP (Drule.SPECL [a, b] HolSmtTheory.smt_ediv_neg)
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

  (* The polynomial normal form of an integer term.  INT_POLY_CONV walks a
     term as a tree, so it sees the arithmetic only: every other subterm,
     which may be large and shared, is a variable there, the same one for
     equal subterms. *)
  fun int_poly_conv ({leaves, ...} : atoms) tm =
    let
      val instance = ref []
      fun leaf t =
        let
          val v =
            case Redblackmap.peek (!leaves, t) of
              SOME v => v
            | NONE =>
                let val v = Term.genvar (Term.type_of t)
                in leaves := Redblackmap.insert (!leaves, t, v); v end
        in
          instance := {redex = v, residue = t} :: !instance; v
        end
      fun skeleton t =
        if intSyntax.is_int_literal t orelse numSyntax.is_numeral t then t
        else
          let val (f, args) = boolSyntax.strip_comb t in
            if List.exists (Term.same_const f) ring_operators then
              Term.list_mk_comb (f, List.map skeleton args)
            else leaf t
          end
      val equation = Conv.QCONV intLib.INT_POLY_CONV (skeleton tm)
    in
      Thm.INST (!instance) equation
    end

  (* polynomial normal form of the operands of [ediv], [emod] and [ABS] *)
  fun operand_conv atoms tm =
    if Option.isSome (dest_division tm) then
      Conv.BINOP_CONV (int_poly_conv atoms) tm
    else if Option.isSome (dest_unary abs_tm tm) then
      Conv.RAND_CONV (int_poly_conv atoms) tm
    else raise Conv.UNCHANGED

  fun apply_each convs tm =
    List.foldl (fn (conv, theorem) =>
      Thm.TRANS theorem (conv (boolSyntax.rhs (Thm.concl theorem)))
      handle Conv.UNCHANGED => theorem
           | Feedback.HOL_ERR _ => theorem) (Thm.REFL tm) convs

  (* |- tm = tm' with [extra] and the normalisations applied to every shared
     node once; [NONE] if nothing changes *)
  fun normalise atoms extra tm =
    let
      (* [extra] sees operands and absolute values in normal form *)
      val convs =
        [comparison_conv, operand_conv atoms, abs_conv] @ extra @
        [positive_literal_divisor, boolean_conv]
      fun node tm =
        let val theorem = apply_each convs tm
        in
          if Term.aconv tm (boolSyntax.rhs (Thm.concl theorem)) then NONE
          else SOME theorem
        end
    in
      SmtReplayCanon.rewrite_shared {whole = fn _ => NONE, node = node} tm
    end

  fun normalise_rule atoms extra theorem =
    case normalise atoms extra (Thm.concl theorem) of
      NONE => theorem
    | SOME equation => Thm.EQ_MP equation theorem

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

  fun add atoms (branch as {facts, literals, units, guards, cases} : branch)
          theorem : branch =
    let
      val concl = Thm.concl theorem
      fun rewritten equation =
        add atoms branch (Thm.EQ_MP equation theorem)
    in
      if Term.aconv concl boolSyntax.T then branch
      else if Term.aconv concl boolSyntax.F then raise Closed theorem
      else if boolSyntax.is_conj concl then
        let val (l, r) = Drule.CONJ_PAIR theorem
        in add atoms (add atoms branch l) r end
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
                     Term.aconv other (boolSyntax.dest_neg concl)
                  then contradiction (theorem, unit)
                  else if boolSyntax.is_neg other andalso
                          Term.aconv concl (boolSyntax.dest_neg other)
                  then contradiction (unit, theorem)
                  else ()
                end
              val () = List.app complement units
            in
              {facts = facts, literals = literals, units = theorem :: units,
               guards = guards, cases = cases}
            end
    end

  (* What holds of the whole proof, above the branches. *)
  type context =
    {atoms : atoms,
     (* terms whose sign is still to be split on *)
     signs : Term.term list,
     (* the rewrites that the splits of this branch justify *)
     rewrites : (Term.term -> Thm.thm) list,
     divided : Term.term list,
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

  (* the [ediv] and [emod] applications in the atoms of a branch *)
  fun divisions atoms (branch : branch) =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val found = ref []
      fun walk tm =
        if SmtPointerTable.mark seen tm then
          (if Option.isSome (dest_division tm) then found := tm :: !found
           else ();
           List.app walk (SmtResource.term_children tm))
        else ()
      val () = List.app (fn {poly, ...} : fact =>
        Redblackmap.app (fn (m, _) => List.app (walk o atom_term atoms) m)
          poly) (#facts branch)
    in
      !found
    end

  (* |- b <> 0 ==> a = q * b + r and the bounds of r, for [q = ediv a b] *)
  fun division_fact application =
    let val (_, a, b) = Option.valOf (dest_division application)
    in Drule.SPECL [a, b] HolSmtTheory.smt_ediv_emod_division end

  fun same_division s t =
    let
      val (_, a, b) = Option.valOf (dest_division s)
      val (_, c, d) = Option.valOf (dest_division t)
    in
      Term.aconv a c andalso Term.aconv b d
    end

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
      fun remove x (y :: ys) = if x = (y:int) then ys else y :: remove x ys
        | remove _ [] = []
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
                  add_monomial (sum, remove u m, c)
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

  (* Rewrites the left side of [equation] only: the variables of a fact that
     a split justifies are not to be instantiated. *)
  fun exactly equation tm =
    if Term.aconv tm (boolSyntax.lhs (Thm.concl equation)) then equation
    else raise Conv.UNCHANGED

  (* |- F from the hypotheses of the theorems of the branch and the
     rewrites of the context *)
  fun refute (context : context) (branch : branch) : Thm.thm =
    case linear (branch_facts (#atoms context) branch) of
      SOME theorem => theorem
    | NONE =>
      case #signs context of
        d :: rest => split_sign context branch d rest
      | [] =>
        case #guards branch of
          guard :: _ => split_guard context branch guard
        | [] =>
          if null (#cases branch) then close context branch
          else split_case context branch

  (* [add], then [refute] *)
  and refute_with (context : context) branch theorem =
    refute context (add (#atoms context) branch theorem)
    handle Closed contradiction => contradiction

  (* The branch with [fact] added and everything rewritten by [extra], which
     [fact] justifies.  Earlier rewrites have been applied already, and would
     erase the facts that justify them. *)
  and split_on (context : context) branch fact signs extra =
    let
      val {atoms, rewrites, divided, cofactors, depth, ...} = context
      val context =
        {atoms = atoms, signs = signs, rewrites = extra @ rewrites,
         divided = divided, cofactors = cofactors, depth = depth}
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
      val nonnegative = intSyntax.mk_leq (intSyntax.zero_tm, d)
      val negative = intSyntax.mk_less (d, intSyntax.zero_tm)
      val total = Thm.SPEC d HolSmtTheory.smt_int_sign
      fun case_nonnegative fact =
        split_on context branch fact rest
          [exactly (Drule.MATCH_MP (Thm.CONJUNCT1
             HolSmtTheory.smt_int_abs_sign) fact)]
      fun case_negative fact =
        let
          val laws = Drule.CONJUNCTS
            (Drule.MATCH_MP HolSmtTheory.smt_int_negative_divisor fact)
          val absolute = exactly (List.nth (laws, 0))
          (* The divisor is a subterm of the new term, so the law is applied
             once; [divisor] normalises the new divisor inside it. *)
          fun division law divisor tm =
            case dest_division tm of
              SOME (_, a, b) =>
                if Term.aconv b d then
                  Conv.THENC (exactly (Thm.SPEC a law), divisor) tm
                else raise Conv.UNCHANGED
            | NONE => raise Conv.UNCHANGED
          val operand = Conv.RAND_CONV (int_poly_conv atoms)
        in
          split_on context branch fact rest
            [absolute, division (List.nth (laws, 1)) operand,
             division (List.nth (laws, 2)) (Conv.RAND_CONV operand)]
        end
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
          [exactly equation]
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
                 ({facts, literals, units, guards, cases} : branch) =
    let
      val atoms = #atoms context
      fun with_cases cases =
        {facts = facts, literals = literals, units = units, guards = guards,
         cases = cases}
      fun open_disjuncts theorem =
        List.length (List.filter (fn d => not (Option.isSome
          (refuted_quickly atoms (with_cases []) (Thm.ASSUME d))))
          (boolSyntax.strip_disj (Thm.concl theorem)))
      fun choose [theorem] skipped = (theorem, skipped)
        | choose (theorem :: rest) skipped =
            if open_disjuncts theorem <= 1 then (theorem, skipped @ rest)
            else choose rest (theorem :: skipped)
        | choose [] _ = raise ERR "split_case" "no disjunction"
      val (chosen, remaining) = choose cases []
      val rest = with_cases remaining
      fun split theorem =
        let val concl = Thm.concl theorem in
          if boolSyntax.is_disj concl then
            let val (l, r) = boolSyntax.dest_disj concl
            in
              Thm.DISJ_CASES theorem (split (Thm.ASSUME l))
                (split (Thm.ASSUME r))
            end
          else refute_with context rest theorem
        end
    in
      split chosen
    end

  (* Nothing left to split: divisions, then products, then cofactors. *)
  and close (context : context) (branch : branch) =
    let
      val {atoms, signs, rewrites, divided, cofactors = used, depth} =
        context
      val fresh =
        List.foldl (fn (application, fresh) =>
          if List.exists (same_division application) (divided @ fresh)
          then fresh
          else application :: fresh) [] (divisions atoms branch)
    in
      if not (null fresh) then
        (refute
           {atoms = atoms, signs = signs, rewrites = rewrites,
            divided = fresh @ divided, cofactors = used, depth = depth}
           (List.foldl (fn (application, branch) =>
              add atoms branch
                (normalise_rule atoms rewrites (division_fact application)))
              branch fresh)
         handle Closed contradiction => contradiction)
      else
        let
          val facts = branch_facts atoms branch
          val substituted = distinct_facts (substitute atoms facts)
          fun by_cofactor () =
            if depth = 0 then NONE
            else
              let
                fun split q =
                  let
                    val _ = not (List.exists (fn p => same (p, q)) used) orelse
                      raise ERR "cofactor" "used on this branch"
                    val context =
                      {atoms = atoms, signs = signs, rewrites = rewrites,
                       divided = divided, cofactors = q :: used,
                       depth = depth - 1}
                  in
                    refute_with context branch
                      (Thm.SPEC (integer_term atoms q)
                         HolSmtTheory.smt_int_cofactor_split)
                  end
              in
                Lib.total (Lib.tryfind split) (cofactors atoms facts)
              end
          fun by_all_products () =
            if depth < cofactor_depth then NONE
            else linear (distinct_facts
                   (substituted @ products true substituted))
        in
          first_of
            [fn () => linear substituted,
             fn () => linear (distinct_facts
               (substituted @ products false substituted)),
             by_cofactor, by_all_products]
        end
    end

  (* The terms to split on: the divisors, and the arguments of absolute
     values that also occur outside them. *)
  fun sign_terms tm =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val seen_inside = SmtReplayCanon.new_pointer_table ()
      val absolutes = ref []
      val divisors = ref []
      val outside = ref (HOLset.empty Term.compare)
      fun note list tm =
        if List.exists (Term.aconv tm) (!list) then ()
        else list := tm :: !list
      fun walk tm =
        if SmtPointerTable.mark seen tm then
          (case dest_unary abs_tm tm of
             SOME _ => note absolutes tm
           | NONE =>
               (case dest_division tm of
                  SOME (_, _, b) => note divisors b
                | NONE => ());
               if Term.is_var tm then outside := HOLset.add (!outside, tm)
               else ();
               List.app walk (SmtResource.term_children tm))
        else ()
      (* what is inside an absolute value: its divisions only *)
      fun inside tm =
        if SmtPointerTable.mark seen_inside tm then
          ((case dest_division tm of
              SOME (_, _, b) => note divisors b
            | NONE => ());
           List.app inside (SmtResource.term_children tm))
        else ()
      val () = walk tm
      val () = List.app (inside o Term.rand) (!absolutes)
      val literal = intSyntax.is_int_literal
      fun absolute d = Option.isSome (dest_unary abs_tm d)
      val divisors =
        List.filter (fn d => not (literal d) andalso not (absolute d))
          (!divisors)
      val occurs_outside = SmtResource.exists_dag (fn t =>
        Term.is_var t andalso HOLset.member (!outside, t))
      val arguments =
        List.filter (fn d =>
          not (literal d) andalso
          not (List.exists (Term.aconv d) divisors) andalso
          occurs_outside d)
          (List.map Term.rand (!absolutes))
    in
      List.rev divisors @ arguments
    end

  val has_division = SmtResource.exists_dag (Option.isSome o dest_division)

  (* An equation that follows from equations by the ring axioms, which say
     nothing about division and on which its search may not terminate. *)
  fun ring_prove tm =
    let
      val _ = not (has_division tm) orelse raise ERR "ring_prove" "division"
      val (antecedents, conclusion) = boolSyntax.strip_imp_only tm
      val sides = List.map (Term.type_of o boolSyntax.lhs)
        (conclusion :: List.concat
           (List.map boolSyntax.strip_conj antecedents))
      fun all ty = List.all (fn t => t = ty) sides
    in
      if all intSyntax.int_ty then intLib.INT_RING tm
      else if all realSyntax.real_ty then RealField.REAL_RING tm
      else raise ERR "ring_prove" "not equations between numbers"
    end

  fun refutation tm =
    let
      val atoms = new_atoms ()
      val prepared =
        case normalise atoms [] tm of
          NONE => Thm.REFL tm
        | SOME equation => equation
      val goal = boolSyntax.rhs (Thm.concl prepared)
      val context =
        {atoms = atoms, signs = sign_terms goal, rewrites = [],
         divided = [], cofactors = [], depth = cofactor_depth}
      val theorem =
        if Term.aconv goal boolSyntax.T then boolTheory.TRUTH
        else Thm.CCONTR goal (refute_with context empty_branch
               (Thm.ASSUME (boolSyntax.mk_neg goal)))
    in
      Thm.EQ_MP (Thm.SYM prepared) theorem
    end

  (* [tm] with every dividend that contains a division itself replaced by a
     variable, and the instantiation that restores [tm].  Division facts
     hold for every dividend, and solvers state them about large ones. *)
  fun generalise tm =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      val dividends = ref []
      fun walk tm =
        if SmtPointerTable.mark seen tm then
          ((case dest_division tm of
              SOME (_, a, _) =>
                if has_division a andalso
                   not (List.exists (Term.aconv a o #residue) (!dividends))
                then
                  dividends :=
                    {redex = Term.genvar intSyntax.int_ty, residue = a}
                    :: !dividends
                else ()
            | NONE => ());
           List.app walk (SmtResource.term_children tm))
        else ()
      val () = walk tm
      fun variable tm =
        Option.map (fn {redex, residue} =>
            SOME (Thm.ASSUME (boolSyntax.mk_eq (residue, redex))))
          (List.find (Term.aconv tm o #residue) (!dividends))
    in
      Option.map (fn equation => (!dividends, boolSyntax.rhs
                    (Thm.concl equation)))
        (SmtReplayCanon.rewrite_shared
           {whole = variable, node = fn _ => NONE} tm)
    end

  fun prove tm =
    ring_prove tm
    handle Feedback.HOL_ERR _ =>
      case generalise tm of
        NONE => refutation tm
      | SOME (instance, general) =>
          (Thm.INST instance (refutation general)
           handle Feedback.HOL_ERR _ => refutation tm)

end
