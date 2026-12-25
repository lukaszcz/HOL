(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtCongruence :> SmtCongruence =
struct

  val literal_value_types =
    [numSyntax.num, intSyntax.int_ty, realSyntax.real_ty]

  (* The value of a numeric, word, truth value or string literal.  Two
     literals of one type are distinct if their values are. *)
  fun literal_value t =
    let
      fun number () =
        if not (List.exists (fn ty => ty = Term.type_of t)
                  literal_value_types) then NONE
        else if numSyntax.is_numeral t then
          SOME (Arbnum.toString (numSyntax.dest_numeral t))
        else if intSyntax.is_int_literal t then
          SOME (Arbint.toString (intSyntax.int_of_term t))
        else if realSyntax.is_real_literal t then
          SOME (Arbint.toString (realSyntax.int_of_term t))
        else NONE
      fun word () =
        if not (wordsSyntax.is_word_literal t) then NONE
        else
          Option.map (fn width => Arbnum.toString
              (Arbnum.mod (wordsSyntax.dest_word_literal t,
                 Arbnum.pow (Arbnum.two, width))))
            (Lib.total (fcpSyntax.dest_numeric_type o wordsSyntax.dim_of) t)
    in
      if Term.is_const t then
        if Term.aconv t boolSyntax.T then SOME "T"
        else if Term.aconv t boolSyntax.F then SOME "F"
        else number ()
      else if stringSyntax.is_string_literal t then
        SOME (stringSyntax.fromHOLstring t)
      else
        case word () of
          NONE => number ()
        | value => value
    end

  fun is_literal t = Option.isSome (literal_value t)

  (* The arguments of the applications the functions below read.  Literals
     and abstractions have none. *)
  fun arguments t =
    if not (Term.is_comb t) orelse is_literal t then []
    else #2 (boolSyntax.strip_comb t)

  (* [visit] each node of the graph of [root] once, after its arguments. *)
  fun app_nodes visit root =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      fun walk t =
        case SmtPointerTable.probe seen t of
          SmtPointerTable.Bound () => ()
        | SmtPointerTable.Unbound place =>
            let val below = arguments t in
              List.app walk below;
              visit t below;
              SmtPointerTable.settle seen place t ()
            end
    in walk root end

  (* [rebuild replace] is a term with [replace] applied to each largest
     subterm for which it answers: [whole] may replace the term itself,
     [below] only its arguments.  Shared subterms are rebuilt once. *)
  fun rebuild replace =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      fun whole t =
        case SmtPointerTable.probe seen t of
          SmtPointerTable.Bound result => result
        | SmtPointerTable.Unbound place =>
            let
              val result =
                case replace t of SOME other => other | NONE => below t
            in
              SmtPointerTable.settle seen place t result;
              result
            end
      and below t =
        case arguments t of
          [] => t
        | old =>
            let val new = List.map whole old in
              if ListPair.all Portable.pointer_eq (old, new) then t
              else Term.list_mk_comb (#1 (boolSyntax.strip_comb t), new)
            end
    in
      {whole = whole, below = below}
    end

  (* The goal that states [facts], each given in the form it takes in the
     goal with its theorem, before [target].  [names] pairs each variable of
     the goal with the term it stands for. *)
  fun assuming names facts target =
    (boolSyntax.list_mk_imp (List.map #1 facts, target),
     fn theorem =>
       List.foldl (fn ((_, fact), theorem) => Thm.MP theorem fact)
         (Thm.INST (List.map (fn (variable, named) =>
            {redex = variable, residue = named}) names) theorem)
         facts)

  (* A variable for each of [terms], the lookup that replaces them, and the
     pairs [assuming] takes. *)
  fun name_terms terms =
    let
      val names =
        List.map (fn t => (Term.genvar (Term.type_of t), t)) terms
      val table =
        List.foldl (fn ((variable, t), table) =>
            Redblackmap.insert (table, t, variable))
          (Redblackmap.mkDict Term.compare) names
      fun replace t =
        if Term.is_comb t then Redblackmap.peek (table, t) else NONE
    in
      (names, replace)
    end

  (* [|- a1 = b1 /\ ... ==> t1 = t2] for two applications of one head, or
     NONE if their arguments cannot all be equal. *)
  fun congruence_instance (t1, t2) =
    let
      val (head, arguments1) = boolSyntax.strip_comb t1
      val pairs = ListPair.zip (arguments1, #2 (boolSyntax.strip_comb t2))
      fun distinct (a, b) =
        case (literal_value a, literal_value b) of
          (SOME x, SOME y) => x <> y
        | _ => false
      val differing = List.filter (not o Lib.uncurry Term.aconv) pairs
    in
      if List.exists distinct pairs orelse List.null differing then NONE
      else
        let
          val antecedent =
            boolSyntax.list_mk_conj (List.map boolSyntax.mk_eq differing)
          fun apply ((a, b), (function, equations)) =
            if Term.aconv a b then
              (Thm.MK_COMB (function, Thm.REFL a), equations)
            else
              (Thm.MK_COMB (function, List.hd equations), List.tl equations)
          val (equation, _) =
            List.foldl apply
              (Thm.REFL head,
               Drule.CONJUNCTS (Thm.ASSUME antecedent)) pairs
        in
          SOME (Thm.DISCH antecedent equation)
        end
    end

  (* The applications of [t] for which [foreign] holds, deepest last. *)
  fun applications foreign t =
    let
      val depths = SmtReplayCanon.new_pointer_table ()
      fun depth_of s = Option.getOpt (SmtPointerTable.lookup depths s, 0)
      val collected = ref (Redblackmap.mkDict Term.compare)
      fun collect subterm below =
        if List.null below then ()
        else
          let
            val depth =
              1 + List.foldl (fn (s, d) => Int.max (depth_of s, d)) 0 below
          in
            SmtPointerTable.insert depths subterm depth;
            if foreign subterm then
              collected :=
                Redblackmap.insert (!collected, subterm, depth)
            else ()
          end
      val () = app_nodes collect t
    in
      List.map #1
        (Lib.sort (fn (_, a) => fn (_, b) => a <= b)
           (Redblackmap.listItems (!collected)))
    end

  (* [t] with a variable in place of each foreign application, the instances
     of congruence for them, and the way back from the theorem that states the
     instances before the new goal. *)
  fun expand foreign t =
    let
      val applications = applications foreign t
      fun instances ([], _, found) = List.rev found
        | instances (first :: rest, heads, found) =
            let
              val head = #1 (boolSyntax.strip_comb first)
              val others = Option.getOpt (Redblackmap.peek (heads, head), [])
              val found =
                List.foldl (fn (other, found) =>
                    case congruence_instance (other, first) of
                      NONE => found
                    | SOME instance => instance :: found)
                  found others
            in
              instances
                (rest, Redblackmap.insert (heads, head, first :: others),
                 found)
            end
      val facts =
        instances (applications, Redblackmap.mkDict Term.compare, [])
      val (names, replace) = name_terms applications
      val abstract = #whole (rebuild replace)
      val facts =
        List.map (fn fact => (abstract (Thm.concl fact), fact)) facts
      val target = abstract t
    in
      {instances = List.map #1 facts, target = target,
       back = #2 (assuming names facts target)}
    end

  (* The instances are not given to a prover: deciding [t] under all of them
     at once splits on each.  Instead each argument equation is proved from
     [t] on its own, and the equations of applications that follow are added
     to what the next ones are proved from. *)
  fun prove {foreign, equation, goal} t =
    let
      fun decline message =
        raise Feedback.mk_HOL_ERR "SmtCongruence" "prove" message
      val {instances, target, back} = expand foreign t
      val () =
        if List.null instances then
          decline "no two applications to relate"
        else ()
      val negated = Thm.ASSUME (boolSyntax.mk_neg target)
      (* [known] holds the equations proved under [negated]; [units] the
         equations of applications that they gave, last first. *)
      val known = ref (Redblackmap.mkDict Term.compare)
      val units = ref []
      fun under units target =
        boolSyntax.list_mk_imp (List.rev (List.map Thm.concl units), target)
      fun used units theorem =
        List.foldl (fn (unit, theorem) => Thm.MP theorem unit)
          theorem (List.rev units)
      fun argument failed e =
        case Redblackmap.peek (!known, e) of
          SOME theorem => SOME theorem
        | NONE =>
            if HOLset.member (!failed, e) then NONE
            else
              let
                val ty = Term.type_of (boolSyntax.lhs e)
                val either =
                  equation ty
                    (under (!units) (boolSyntax.mk_disj (target, e)))
                val theorem =
                  Thm.DISJ_CASES (used (!units) either)
                    (Drule.CONTR e
                       (Thm.MP (Thm.NOT_ELIM negated) (Thm.ASSUME target)))
                    (Thm.ASSUME e)
              in
                known := Redblackmap.insert (!known, e, theorem);
                SOME theorem
              end
              handle Feedback.HOL_ERR _ =>
                (failed := HOLset.add (!failed, e); NONE)
      fun conclude failed instance =
        let
          val (antecedent, _) = boolSyntax.dest_imp instance
          fun all [] found = SOME (List.rev found)
            | all (e :: rest) found =
                case argument failed e of
                  NONE => NONE
                | SOME theorem => all rest (theorem :: found)
        in
          Option.map (fn equations =>
              Thm.MP (Thm.ASSUME instance) (Drule.LIST_CONJ equations))
            (all (boolSyntax.strip_conj antecedent) [])
        end
      (* A round over the instances left, deepest last; another one if it
         concluded some but not all of them. *)
      fun rounds pending =
        let
          val failed = ref (HOLset.empty Term.compare)
          val left =
            List.filter (fn instance =>
                case conclude failed instance of
                  NONE => true
                | SOME unit => (units := unit :: !units; false))
              pending
        in
          if List.null left orelse List.length left = List.length pending
          then ()
          else rounds left
        end
      val () = rounds instances
      val () =
        if List.null (!units) then decline "no argument equations follow"
        else ()
      val proof = used (!units) (goal (under (!units) target))
      val proof =
        Thm.DISJ_CASES (Thm.SPEC target boolTheory.EXCLUDED_MIDDLE)
          (Thm.ASSUME target) proof
    in
      back (List.foldr (fn (instance, theorem) =>
                Thm.DISCH instance theorem) proof instances)
    end

  fun name_shared t =
    if not (SmtPointerTable.shared_enough 128 arguments
              {hint = SmtResource.pointer_code, same = Portable.pointer_eq}
              [t]) then (t, Lib.I)
    else
      let
        val uses = SmtReplayCanon.new_pointer_table ()
        val shared = ref (HOLset.empty Term.compare)
        fun use argument =
          if List.null (arguments argument) then ()
          else
            case SmtPointerTable.probe uses argument of
              SmtPointerTable.Bound () =>
                shared := HOLset.add (!shared, argument)
            | SmtPointerTable.Unbound place =>
                SmtPointerTable.settle uses place argument ()
        val () = app_nodes (fn _ => List.app use) t
        val (names, replace) = name_terms (HOLset.listItems (!shared))
        val {whole, below} = rebuild replace
      in
        assuming names
          (List.map (fn (variable, named) =>
               (boolSyntax.mk_eq (variable, below named), Thm.REFL named))
             names)
          (whole t)
      end

  fun oriented (a, b) =
    if Term.compare (a, b) = GREATER then boolSyntax.mk_eq (b, a)
    else boolSyntax.mk_eq (a, b)

  (* [|- (a ~ b) /\ (b ~ c) ==> (a ~ c)], each equation oriented. *)
  fun transitivity (a, b, c) =
    let
      val antecedent =
        boolSyntax.mk_conj (oriented (a, b), oriented (b, c))
      val (first, second) =
        Drule.CONJ_PAIR (Thm.ASSUME antecedent)
      fun from x theorem =
        if Term.aconv (boolSyntax.lhs (Thm.concl theorem)) x then theorem
        else Thm.SYM theorem
      val chained = Thm.TRANS (from a first) (from b second)
      val conclusion =
        if Term.compare (a, c) = GREATER then Thm.SYM chained else chained
    in
      Thm.DISCH antecedent conclusion
    end

  (* The transitivity instances that the graph of the equations [edges]
     needs: its vertices are eliminated, one of least degree first, joining
     the neighbours of each (Bryant and Velev). *)
  fun transitivity_instances edges =
    let
      val empty = HOLset.empty Term.compare
      fun neighbours graph v =
        Option.getOpt (Redblackmap.peek (graph, v), empty)
      fun join ((a, b), graph) =
        let
          fun add (x, y, graph) =
            Redblackmap.insert (graph, x, HOLset.add (neighbours graph x, y))
        in add (a, b, add (b, a, graph)) end
      fun least graph =
        #1 (Redblackmap.foldl (fn (v, set, (found, degree)) =>
              let val n = HOLset.numItems set in
                if n < degree then (SOME (v, set), n) else (found, degree)
              end)
            (NONE, Redblackmap.numItems graph) graph)
      fun eliminate graph facts =
        case least graph of
          NONE => facts
        | SOME (v, set) =>
            let
              fun triangle ((u, w), facts) =
                transitivity (u, v, w) :: transitivity (v, u, w) ::
                transitivity (u, w, v) :: facts
              fun pairs [] (graph, facts) = (graph, facts)
                | pairs (u :: rest) state =
                    pairs rest (List.foldl (fn (w, (graph, facts)) =>
                        (join ((u, w), graph), triangle ((u, w), facts)))
                      state rest)
              val around = HOLset.listItems set
              val without =
                List.foldl (fn (u, graph) =>
                    Redblackmap.insert (graph, u,
                      HOLset.delete (neighbours graph u, v)))
                  (#1 (Redblackmap.remove (graph, v))) around
              val (graph, facts) = pairs around (without, facts)
            in
              eliminate graph facts
            end
    in
      eliminate
        (List.foldl join (Redblackmap.mkDict Term.compare) edges) []
    end

  fun close_equalities uninterpreted t =
    let
      fun equation subterm =
        case Lib.total boolSyntax.dest_eq subterm of
          SOME (a, b) =>
            if uninterpreted (Term.type_of a) andalso not (Term.aconv a b)
            then SOME (a, b) else NONE
        | NONE => NONE
      val edges = ref []
      val () = app_nodes (fn subterm => fn _ =>
        case equation subterm of
          NONE => ()
        | SOME edge => edges := edge :: !edges) t
      fun orient subterm =
        case equation subterm of
          SOME (a, b) =>
            if Term.compare (a, b) = GREATER then
              SOME (Drule.ISPECL [a, b] boolTheory.EQ_SYM_EQ)
            else NONE
        | NONE => NONE
      val orientation =
        if List.null (!edges) then NONE
        else
          SmtReplayCanon.rewrite_shared
            {whole = fn s => if Term.is_abs s then SOME NONE else NONE,
             node = orient} t
      val (oriented_t, back_oriented) =
        case orientation of
          NONE => (t, Lib.I)
        | SOME theorem =>
            (boolSyntax.rhs (Thm.concl theorem),
             Thm.EQ_MP (Thm.SYM theorem))
      val facts = transitivity_instances (!edges)
    in
      if List.null facts then (oriented_t, back_oriented)
      else
        let
          val (closed, back) =
            assuming []
              (List.map (fn fact => (Thm.concl fact, fact)) facts) oriented_t
        in
          (closed, back_oriented o back)
        end
    end

end
