(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtCongruence :> SmtCongruence =
struct

  val literal_value_types =
    [numSyntax.num, intSyntax.int_ty, realSyntax.real_ty]

  (* A string of SMT-LIB given by its code points. *)
  fun is_string_value t =
    let
      val (constructor, codes) = Term.dest_comb t
      val {Thy, Name, ...} = Term.dest_thy_const constructor
      val limit = Arbnum.fromInt SmtLib_String_Literal.max_code_point
      fun legal code =
        Arbnum.<= (numSyntax.dest_numeral code, limit)
    in
      Thy = "smtstring" andalso Name = "SmtStr" andalso
      List.all legal (#1 (listSyntax.dest_list codes))
    end
    handle Feedback.HOL_ERR _ => false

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
      else if is_string_value t then
        SOME (String.concatWith " "
          (List.map (Arbnum.toString o numSyntax.dest_numeral)
             (#1 (listSyntax.dest_list (Term.rand t)))))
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

  (* The applications of [t] for which [takes_part] holds, deepest last. *)
  fun applications takes_part t =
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
            if takes_part subterm then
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

  (* An instance of congruence, read in the new goal: the equations it needs
     and the one it gives. *)
  type instance =
    {implication : Term.term,
     equations : Term.term list,
     conclusion : Term.term}

  (* [t] with a variable in place of each application that [abstract] holds
     for, the instances of congruence for the applications that [takes_part]
     selects, deepest last, and the way back from the theorem that states the
     instances before the new goal. *)
  fun expand takes_part abstract t =
    let
      val applications = applications takes_part t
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
      val (names, replace) =
        name_terms (List.filter abstract applications)
      val rename = #whole (rebuild replace)
      val facts =
        List.map (fn fact => (rename (Thm.concl fact), fact)) facts
      val target = rename t
      fun read (implication, _) : instance =
        let val (antecedent, conclusion) = boolSyntax.dest_imp implication in
          {implication = implication,
           equations = boolSyntax.strip_conj antecedent,
           conclusion = conclusion}
        end
    in
      {instances = List.map read facts, target = target,
       back = #2 (assuming names facts target)}
    end

  (* The facts that [|- ~t] states: the negated disjunctions and implications
     and the conjunctions in it are taken apart. *)
  fun negation_facts theorem =
    let val t = boolSyntax.dest_neg (Thm.concl theorem) in
      if boolSyntax.is_neg t then
        facts_of (Conv.CONV_RULE
          (Conv.REWR_CONV (Thm.CONJUNCT1 boolTheory.NOT_CLAUSES)) theorem)
      else if boolSyntax.is_disj t then
        let
          val (left, right) = Drule.CONJ_PAIR (Conv.CONV_RULE
            (Conv.REWR_CONV
               (Thm.CONJUNCT2 (Drule.SPEC_ALL boolTheory.DE_MORGAN_THM)))
            theorem)
        in negation_facts left @ negation_facts right end
      else if boolSyntax.is_imp_only t then
        let
          val (premise, conclusion) = Drule.CONJ_PAIR
            (Conv.CONV_RULE (Conv.REWR_CONV boolTheory.NOT_IMP) theorem)
        in facts_of premise @ negation_facts conclusion end
      else [theorem]
    end

  and facts_of theorem =
    if boolSyntax.is_conj (Thm.concl theorem) then
      let val (left, right) = Drule.CONJ_PAIR theorem in
        facts_of left @ facts_of right
      end
    else if boolSyntax.is_neg (Thm.concl theorem) then negation_facts theorem
    else [theorem]

  datatype outcome =
      Proved of Thm.thm
    (* an argument equation that neither holds nor is excluded so far *)
    | Undecided of Term.term

  (* The goal is refuted from the facts that its negation states.  Instances
     of congruence are not given to a prover: deciding under all of them at
     once splits on each.  First one query asks whether the conclusions of all
     of them refute the facts; if not, no subset helps.  Then only the
     instances of a smallest such subset, and those about the applications in
     their equations, are considered: their argument equations are proved one
     at a time, and the equations of applications that follow are added to
     what the next ones are proved from.  [split] then decides an equation
     that does not follow both ways.

     No disjunction of equations between numbers, or between values of an
     uninterpreted type, follows from facts that do not mention them, so
     such an equation is not split on. *)
  fun congruence {takes_part, abstract, values, equation, goal} t =
    let
      fun decline message =
        raise Feedback.mk_HOL_ERR "SmtCongruence" "congruence" message
      val {instances, target, back} = expand takes_part abstract t
      val () =
        if List.null instances andalso not (values t) then
          decline "no two applications to relate"
        else ()
      val facts =
        negation_facts (Thm.ASSUME (boolSyntax.mk_neg target))
      val mentioned = Term.FVL (List.map Thm.concl facts) Term.empty_tmset
      fun may_follow e =
        let
          val ty = Term.type_of (boolSyntax.lhs e)
        in
          not (Type.is_vartype ty orelse
               List.exists (fn other => other = ty) literal_value_types)
          orelse
          List.exists (fn v => HOLset.member (mentioned, v)) (Term.free_vars e)
        end
      (* [|- conclusion] from [given] by [prover] *)
      fun from given prover conclusion =
        List.foldl (fn (fact, theorem) => Thm.MP theorem fact)
          (prover (boolSyntax.list_mk_imp
             (List.map Thm.concl given, conclusion)))
          given
      fun refute given (used : instance list) =
        from (given @ List.map (Thm.ASSUME o #conclusion) used)
          goal boolSyntax.F
      fun attempt f = SOME (f ()) handle Feedback.HOL_ERR _ => NONE
      (* A subset of [used] that still refutes [given], with the theorem:
         halves are dropped while one suffices, then single instances. *)
      fun shrink given used theorem =
        let
          fun single kept [] theorem = (List.rev kept, theorem)
            | single kept (first :: rest) theorem =
                case attempt (fn () =>
                       refute given (List.revAppend (kept, rest))) of
                  SOME theorem => single kept rest theorem
                | NONE => single (first :: kept) rest theorem
          fun halve used theorem =
            if List.length used < 4 then single [] used theorem
            else
              let
                val n = List.length used div 2
                fun try half =
                  Option.map (fn theorem => (half, theorem))
                    (attempt (fn () => refute given half))
              in
                case try (List.take (used, n)) of
                  SOME (half, theorem) => halve half theorem
                | NONE =>
                    case try (List.drop (used, n)) of
                      SOME (half, theorem) => halve half theorem
                    | NONE => single [] used theorem
              end
        in
          halve used theorem
        end
      (* [core] and the instances of [available] about the applications in
         their equations, in the order of [available]. *)
      fun needed (core : instance list) (available : instance list) =
        let
          fun member set (i : instance) =
            HOLset.member (set, #implication i)
          fun add (i : instance, set) = HOLset.add (set, #implication i)
          fun occurs equations (i : instance) =
            let val (a, b) = boolSyntax.dest_eq (#conclusion i) in
              List.exists (fn e => Term.free_in a e orelse Term.free_in b e)
                equations
            end
          fun close set [] = set
            | close set (first :: rest) =
                let
                  val found = List.filter (fn i =>
                    not (member set i) andalso
                    occurs (#equations (first : instance)) i) available
                in
                  close (List.foldl add set found) (found @ rest)
                end
          val set =
            close (List.foldl add (HOLset.empty Term.compare) core) core
        in
          List.filter (member set) available
        end
      (* Refute [given] with the instances [available], which [given] does
         not contradict. *)
      fun decide given available =
        let
          val theorem =
            case attempt (fn () => refute given available) of
              SOME theorem => theorem
            | NONE => decline "not even if all applications agree"
          val (core, theorem) = shrink given available theorem
          val known =
            ref (List.foldl (fn (fact, known) =>
                    Redblackmap.insert (known, Thm.concl fact, fact))
                  (Redblackmap.mkDict Term.compare) given)
          val concluded = ref (HOLset.empty Term.compare)
          val units = ref []
          fun argument failed e =
            case Redblackmap.peek (!known, e) of
              SOME theorem => SOME theorem
            | NONE =>
                if HOLset.member (!failed, e) then NONE
                else
                  let
                    val proof =
                      from (given @ List.rev (!units))
                        (equation (Term.type_of (boolSyntax.lhs e))) e
                  in
                    known := Redblackmap.insert (!known, e, proof);
                    SOME proof
                  end
                  handle Feedback.HOL_ERR _ =>
                    (failed := HOLset.add (!failed, e); NONE)
          fun conclude failed (i : instance) =
            let
              fun all [] found =
                    SOME (Drule.LIST_CONJ (List.rev found))
                | all (e :: rest) found =
                    case argument failed e of
                      NONE => NONE
                    | SOME proof => all rest (proof :: found)
            in
              case all (#equations i) [] of
                NONE => false
              | SOME equations =>
                  (units := Thm.MP (Thm.ASSUME (#implication i)) equations
                     :: !units;
                   concluded := HOLset.add (!concluded, #implication i);
                   true)
            end
          fun done () =
            List.all (fn i : instance =>
              HOLset.member (!concluded, #implication i)) core
          (* Rounds over the instances left, deepest last; another one if it
             concluded some of them. *)
          fun rounds pending =
            let
              val failed = ref (HOLset.empty Term.compare)
              val left = List.filter (not o conclude failed) pending
            in
              if done () orelse List.length left = List.length pending then ()
              else rounds left
            end
          val considered = needed core available
          val () = if done () then () else rounds considered
        in
          if done () then
            Proved (List.foldl (fn (unit, theorem) =>
              Drule.PROVE_HYP unit theorem) theorem (!units))
          else
            case List.find (fn e => not (Redblackmap.inDomain (!known, e))
                                   andalso may_follow e)
                   (List.concat (List.map #equations considered)) of
              SOME e => Undecided e
            | NONE => decline "no argument equations follow"
        end
      (* [e] both ways; the way that excludes it goes first, as it is the one
         that fails if the goal does not follow. *)
      fun cases given available e =
        let
          val excluded =
            solve (given @ [Thm.ASSUME (boolSyntax.mk_neg e)])
              (List.filter (fn i : instance =>
                 not (List.exists (Term.aconv e) (#equations i))) available)
          val holds = solve (given @ [Thm.ASSUME e]) available
        in
          Thm.DISJ_CASES (Thm.SPEC e boolTheory.EXCLUDED_MIDDLE)
            holds excluded
        end
      and solve given available =
        case decide given available of
          Proved theorem => theorem
        | Undecided e => cases given available e
      (* [|- t] from [|- F] *)
      fun finish refutation =
        back (List.foldr (fn (i : instance, theorem) =>
            Thm.DISCH (#implication i) theorem)
          (Thm.CCONTR target refutation) instances)
      (* The first decision, shared by the two methods. *)
      val first = ref NONE
      fun decided () =
        case !first of
          SOME result => result ()
        | NONE =>
            let
              val result =
                (let val outcome = decide facts instances
                 in fn () => outcome end)
                handle error as Feedback.HOL_ERR _ => (fn () => raise error)
            in
              first := SOME result; result ()
            end
      fun rounds () =
        case decided () of
          Proved theorem => finish theorem
        | Undecided _ => decline "the argument equations do not follow"
      fun split budget =
        case decided () of
          Proved theorem => SOME (finish theorem)
        | Undecided e =>
            let
              (* Some branch of the splits excludes every argument equation:
                 one query tells if that one can be refuted. *)
              val equations =
                List.filter may_follow
                  (HOLset.listItems (HOLset.addList
                     (HOLset.empty Term.compare,
                      List.concat (List.map #equations instances))))
              val excluded =
                SmtResource.limited_rung SmtResource.max_split_query_time
                  (from (facts @
                         List.map (Thm.ASSUME o boolSyntax.mk_neg) equations)
                     goal) boolSyntax.F budget
            in
              Option.map (fn _ => finish (cases facts instances e)) excluded
            end
    in
      {rounds = rounds, split = split}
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

  (* The equations of [t] between operands of a type for which [closed]
     holds. *)
  fun closed_equations closed t =
    let
      fun equation subterm =
        case Lib.total boolSyntax.dest_eq subterm of
          SOME (a, b) =>
            if closed (Term.type_of a) andalso not (Term.aconv a b)
            then SOME (a, b) else NONE
        | NONE => NONE
      val edges = ref []
      val () = app_nodes (fn subterm => fn _ =>
        case equation subterm of
          NONE => ()
        | SOME edge => edges := edge :: !edges) t
    in
      (equation, !edges)
    end

  (* The pairs of distinct literals that the equations [edges] connect.  Only
     the string values of SMT-LIB are literals of a closed type. *)
  fun separated_literals edges =
    if not (List.exists (fn (a, b) => is_literal a orelse is_literal b) edges)
    then []
    else
      let
        fun neighbours graph v =
          Option.getOpt (Redblackmap.peek (graph, v), [])
        fun add ((a, b), graph) =
          Redblackmap.insert (graph, a, b :: neighbours graph a)
        val graph =
          List.foldl (fn ((a, b), graph) => add ((b, a), add ((a, b), graph)))
            (Redblackmap.mkDict Term.compare) edges
        fun component ([], seen) = seen
          | component (v :: rest, seen) =
              if HOLset.member (seen, v) then component (rest, seen)
              else component (neighbours graph v @ rest, HOLset.add (seen, v))
        fun pairs (literals, found) =
          case literals of
            [] => found
          | first :: rest =>
              pairs (rest, List.foldl (fn (other, found) =>
                  if literal_value first = literal_value other then found
                  else (first, other) :: found)
                found rest)
        fun components ((v, _), (seen, found)) =
          if HOLset.member (seen, v) then (seen, found)
          else
            let
              val members = component ([v], HOLset.empty Term.compare)
            in
              (HOLset.union (seen, members),
               pairs (List.filter is_literal (HOLset.listItems members),
                      found))
            end
      in
        #2 (List.foldl components (HOLset.empty Term.compare, [])
              (Redblackmap.listItems graph))
      end

  fun distinct_literals closed t =
    not (List.null (separated_literals (#2 (closed_equations closed t))))

  fun close_equalities closed t =
    let
      val (equation, edges) = closed_equations closed t
      fun orient subterm =
        case equation subterm of
          SOME (a, b) =>
            if Term.compare (a, b) = GREATER then
              SOME (Drule.ISPECL [a, b] boolTheory.EQ_SYM_EQ)
            else NONE
        | NONE => NONE
      val orientation =
        if List.null edges then NONE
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
      val separated = separated_literals edges
      (* as [orient] writes the equations of [t] *)
      fun disequality (a, b) =
        Drule.EQF_ELIM (bossLib.EVAL
          (if Term.compare (a, b) = GREATER then boolSyntax.mk_eq (b, a)
           else boolSyntax.mk_eq (a, b)))
      val facts =
        List.map disequality separated @
        transitivity_instances (separated @ edges)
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
