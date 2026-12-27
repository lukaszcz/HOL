(* Ordered occurrences stay opaque, even when a literal is a disjunction.
   Hashes index terms; only typed alpha-equality and kernel rules prove
   facts. *)
structure SmtClause :> SmtClause =
struct
  val ERR = Feedback.mk_HOL_ERR "SmtClause"
  val bucket_count = 4093
  val same = Library.same_term
  val hash = Library.term_hash bucket_count

  type pivot = {positive : bool, atom : Term.term}
  datatype clause = Clause of
    {literals : Term.term list, thm : Thm.thm,
     index : (int, (Term.term * int) list) Redblackmap.dict}
  fun term [] = boolSyntax.F
    | term [literal] = literal
    | term (literal :: rest) = boolSyntax.mk_disj (literal, term rest)
  fun literals (Clause {literals, ...}) = literals
  fun theorem (Clause {thm, ...}) = thm
  fun pivot_literals ({positive, atom} : pivot) =
    let val negated = boolSyntax.mk_neg atom in
      if positive then (atom, negated) else (negated, atom)
    end

  fun check_endpoint endpoint thm =
    (if same endpoint (Thm.concl thm) then ()
     else raise ERR "from_literals" "clause/theorem endpoint mismatch";
     Library.check_oracle_tags "SmtClause" "clause" thm)
  fun from_literals literals thm =
    let
      val _ = List.all (fn tm => Term.type_of tm = Type.bool) literals orelse
        raise ERR "from_literals" "non-Boolean literal occurrence"
      val _ = check_endpoint (term literals) thm
      (* Prepend from right to left so lookup can stop at the first
         matching source occurrence, including in duplicate-heavy clauses. *)
      fun add (literal, (position, index)) =
        let
          val key = hash 6 literal
          val first = position - 1
        in (first, Redblackmap.insertWith (fn (saved, entry) => entry @ saved)
          (index, key, [(literal, first)])) end
      val (_, index) = List.foldr add
        (List.length literals, Redblackmap.mkDict Int.compare) literals
    in Clause {literals = literals, thm = thm, index = index} end
  (* The occurrence list and its Boolean types were checked when indexed.
     Check the replacement theorem against that same typed endpoint. *)
  fun replace_theorem (Clause {literals,thm = previous,index}) thm =
    (check_endpoint (Thm.concl previous) thm;
     Clause {literals = literals,thm = thm,index = index})
  fun find literal (Clause {index, ...}) =
    let val key = hash 6 literal in
      Option.map #2 (List.find (fn (saved, _) => same saved literal)
        (Option.getOpt (Redblackmap.peek (index, key), [])))
    end

  val swap = Library.specialised_law boolTheory.DISJ_COMM
  val move = Library.specialised_law HolSmtTheory.clause_move
  val associate = Library.specialised_law HolSmtTheory.clause_associate
  val right_false = cooperTheory.F_or_r
  val left_false = cooperTheory.F_or_l
  val positive_resolution =
    Library.specialised_law HolSmtTheory.clause_positive_resolution
  val negative_resolution =
    Library.specialised_law HolSmtTheory.clause_negative_resolution

  (* Move exactly the indexed occurrence.  Each recursive step uses a small
     general equality; it never reinterprets a literal's internal syntax. *)
  fun extract 0 [literal] _ =
        ([], SmtReplayRuleObservation.SYM
          (SmtReplayRuleObservation.SPEC literal right_false))
    | extract 0 (_ :: rest) source =
        (rest, SmtReplayRuleObservation.REFL source)
    | extract position (literal :: rest) source =
        let
          val (remaining, tail_eq) =
            extract (position - 1) rest (#2 (boolSyntax.dest_disj source))
          val result =
            if List.null remaining then
              Library.law_specl swap
                [literal, boolSyntax.lhs (Thm.concl tail_eq)]
            else
              let
                val (pivot, suffix) =
                  boolSyntax.dest_disj (boolSyntax.rhs (Thm.concl tail_eq))
                val lifted = Conv.RAND_CONV (fn _ => tail_eq) source
                val moved = Library.law_specl move [literal, pivot, suffix]
              in SmtReplayRuleObservation.TRANS lifted moved end
        in (literal :: remaining, result) end
    | extract _ [] _ = raise ERR "extract" "invalid literal occurrence"

  fun merge left right left_term right_term =
    let
      fun nonempty [_] source = SmtReplayRuleObservation.REFL
            (boolSyntax.mk_disj (source, right_term))
        | nonempty (literal :: rest) source =
            let
              val (_, suffix) = boolSyntax.dest_disj source
              val associated =
                Library.law_specl associate [literal, suffix, right_term]
              val tail_eq = nonempty rest suffix
              val lifted = Conv.RAND_CONV (fn _ => tail_eq)
                (boolSyntax.rhs (Thm.concl associated))
            in SmtReplayRuleObservation.TRANS associated lifted end
        | nonempty [] _ = raise ERR "merge" "expected nonempty clause"
    in case (left, right) of
        ([], _) => SmtReplayRuleObservation.SPEC right_term left_false
      | (_, []) => SmtReplayRuleObservation.SPEC left_term right_false
      | _ => nonempty left left_term
    end

  fun resolve (pivot as {positive, atom}) first second =
    let val (left_pivot, right_pivot) = pivot_literals pivot in
      case (find left_pivot first, find right_pivot second) of
        (SOME first_index, SOME second_index) =>
          let
            val first_thm = theorem first
            val (left, first_eq) =
              extract first_index (literals first) (Thm.concl first_thm)
            val second_thm = theorem second
            val (right, second_eq) =
              extract second_index (literals second) (Thm.concl second_thm)
            fun residual equality =
              #2 (boolSyntax.dest_disj (boolSyntax.rhs (Thm.concl equality)))
            val left_term = residual first_eq
            val right_term = residual second_eq
            val law = Library.law_specl
              (if positive then positive_resolution else negative_resolution)
              [atom, left_term, right_term]
            val resolved = SmtReplayRuleObservation.MP
              (SmtReplayRuleObservation.MP law
                (SmtReplayRuleObservation.EQ_MP
                  first_eq first_thm))
              (SmtReplayRuleObservation.EQ_MP
                second_eq second_thm)
            val merged = SmtReplayRuleObservation.EQ_MP
              (merge left right left_term right_term) resolved
          in SOME (from_literals (left @ right) merged) end
      | _ => NONE
    end

  (* Reordering, contraction and weakening are checked by mapping each
     explicit source occurrence to an exact target occurrence.  Missing
     occurrences decline before any recursive theorem is built. *)
  fun align target source =
    let
      val target_term = term target
      val source_thm = theorem source
      fun insert literal position =
        let
          fun introduce 0 [_] _ thm = thm
            | introduce 0 (_ :: _) suffix thm =
                SmtReplayRuleObservation.DISJ1 thm
                  (#2 (boolSyntax.dest_disj suffix))
            | introduce n (head :: rest) suffix thm =
                SmtReplayRuleObservation.DISJ2 head
                  (introduce (n - 1) rest
                    (#2 (boolSyntax.dest_disj suffix)) thm)
            | introduce _ [] _ _ =
                raise ERR "align" "invalid target occurrence"
        in if position < 0 then
             SmtReplayRuleObservation.D_CONTR target_term
               (SmtReplayRuleObservation.ASSUME literal)
           else introduce position target target_term
             (SmtReplayRuleObservation.ASSUME literal) end
      fun derive [] [] thm =
            SmtReplayRuleObservation.D_CONTR target_term thm
        | derive [literal] [SOME position] thm =
            SmtReplayRuleObservation.D_PROVE_HYP thm
              (insert literal position)
        | derive (literal :: rest) (SOME position :: positions) thm =
            SmtReplayRuleObservation.DISJ_CASES thm
              (insert literal position)
              (derive rest positions (SmtReplayRuleObservation.ASSUME
                (#2 (boolSyntax.dest_disj (Thm.concl thm)))))
        | derive _ _ _ = raise ERR "align" "invalid occurrence mapping"
    in
      if same target_term (Thm.concl source_thm) then
        SOME (from_literals target source_thm)
      else
        let
          val destination = from_literals target
            (SmtReplayRuleObservation.ASSUME target_term)
          val source_literals = literals source
          val mapping = List.map (fn literal =>
            if same literal boolSyntax.F then SOME (~1)
            else find literal destination) source_literals
        in
          if List.all Option.isSome mapping then
            SOME (replace_theorem destination
              (derive source_literals mapping source_thm))
          else NONE
        end
    end


end
