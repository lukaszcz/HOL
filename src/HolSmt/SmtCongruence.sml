(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtCongruence :> SmtCongruence =
struct

  fun propositional_result t =
    case SmtSkeletonProve.propositional_prove_outcome_in
           (SmtSkeletonProve.new_sat_context ()) t of
      Library.Sat_proved theorem => SOME theorem
    | Library.Sat_counterexample _ => NONE

  fun propositional_prove t =
    case propositional_result t of
      SOME theorem => theorem
    | NONE => raise Feedback.mk_HOL_ERR "SmtCongruence" "propositional_prove"
                "the propositional abstraction has a counterexample"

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
  fun restore_assumptions names facts theorem =
    List.foldl (fn ((_, fact), theorem) => Thm.MP theorem fact)
      (Thm.INST (List.map (fn (variable, named) =>
         {redex = variable, residue = named}) names) theorem)
      facts

  fun assuming names facts target =
    (boolSyntax.list_mk_imp (List.map #1 facts, target),
     restore_assumptions names facts)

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

  fun application_instances_by signature_of order compatible applications =
    let
      fun instances ([], _, found) = List.rev found
        | instances (first :: rest, heads, found) =
            let
              val key = signature_of first
              val others = Option.getOpt (Redblackmap.peek (heads, key), [])
              val found =
                List.foldl (fn (other, found) =>
                    if compatible (other, first) then
                      (case congruence_instance (other, first) of
                         NONE => found | SOME instance => instance :: found)
                    else found)
                  found others
            in
              instances
                (rest, Redblackmap.insert (heads, key, first :: others),
                 found)
            end
    in
      instances (applications, Redblackmap.mkDict order, [])
    end

  fun application_instances compatible =
    let
      fun arity t =
        let val (head, args) = boolSyntax.strip_comb t
        in (head, List.length args) end
    in
      application_instances_by arity
        (Lib.pair_compare (Term.compare, Int.compare)) compatible
    end

  (* Relate applications before eliminating their functional arguments. *)
  fun functional_instances takes_part t =
    let
      fun function tm = Lib.can Type.dom_rng (Term.type_of tm)
      fun has_function t = takes_part t andalso List.exists function
        (#2 (boolSyntax.strip_comb t))
      fun differ (l, r) =
        ListPair.exists (fn (a, b) => function a andalso not (Term.aconv a b))
          (#2 (boolSyntax.strip_comb l), #2 (boolSyntax.strip_comb r))
    in
      application_instances differ (applications has_function t)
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
  fun expand_with instances takes_part abstract t =
    let
      val applications = applications takes_part t
      val facts = instances applications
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

  fun expand takes_part abstract =
    expand_with (application_instances (fn _ => true)) takes_part abstract

  (* Decompose the facts stated by the negated goal.  Each visited node
     and polarity needs only one derivation from that assumption. *)
  fun negation_facts target =
    let
      val positive_nodes = SmtReplayCanon.new_pointer_table ()
      val negative_nodes = SmtReplayCanon.new_pointer_table ()
      val undo_double_negation =
        Conv.CONV_RULE
          (Conv.REWR_CONV (Thm.CONJUNCT1 boolTheory.NOT_CLAUSES))
      val split_negative_disjunction =
        Conv.CONV_RULE (Conv.REWR_CONV
          (Thm.CONJUNCT2 (Drule.SPEC_ALL boolTheory.DE_MORGAN_THM)))
      val split_negative_implication =
        Conv.CONV_RULE (Conv.REWR_CONV boolTheory.NOT_IMP)
      fun visit positive t theorem facts =
        if not (SmtPointerTable.mark
             (if positive then positive_nodes else negative_nodes) t) then
          facts
        else if boolSyntax.is_neg t then
          visit (not positive) (boolSyntax.dest_neg t)
            (if positive then theorem else undo_double_negation theorem)
            facts
        else if positive andalso boolSyntax.is_conj t then
          let
            val (a, b) = boolSyntax.dest_conj t
            val (left, right) = Drule.CONJ_PAIR theorem
          in visit true b right (visit true a left facts) end
        else if not positive andalso boolSyntax.is_disj t then
          let
            val (a, b) = boolSyntax.dest_disj t
            val (left, right) = Drule.CONJ_PAIR
              (split_negative_disjunction theorem)
          in visit false b right (visit false a left facts) end
        else if not positive andalso boolSyntax.is_imp_only t then
          let
            val (a, b) = boolSyntax.dest_imp_only t
            val (left, right) = Drule.CONJ_PAIR
              (split_negative_implication theorem)
          in visit false b right (visit true a left facts) end
        else theorem :: facts
    in
      List.rev (visit false target (Thm.ASSUME (boolSyntax.mk_neg target)) [])
    end

  datatype outcome =
      Proved of Thm.thm
    (* an argument equation that neither holds nor is excluded so far *)
    | Undecided of Term.term

  (* The goal is refuted from the facts that its negation states.  Instances
     of congruence are not given to a prover: deciding under all of them at
     once splits on each.  First one query asks whether the conclusions of all
     of them refute the facts; if not, no subset helps.  A smaller subset
     prioritizes instances and their dependencies.  If it does not suffice,
     consider the rest and check for a refutation using the consequences
     proved so far.  [split] then considers both cases of an equation that
     does not follow. *)
  fun congruence {takes_part, abstract, values, equation, goal,
                  counterexample} t =
    let
      fun decline message =
        raise Feedback.mk_HOL_ERR "SmtCongruence" "congruence" message
      val {instances, target, back} = expand takes_part abstract t
      val () =
        if List.null instances andalso not (values t) then
          decline "no two applications to relate"
        else ()
      val facts = negation_facts target
      (* [|- conclusion] from [given] by [prover] *)
      fun from given prover conclusion =
        List.foldl (fn (fact, theorem) => Thm.MP theorem fact)
          (prover (boolSyntax.list_mk_imp
             (List.map Thm.concl given, conclusion)))
          given
      fun refute given (used : instance list) =
        from (given @ List.map (Thm.ASSUME o #conclusion) used)
          goal boolSyntax.F
      fun argument_equations (available : instance list) =
        HOLset.listItems (List.foldl (fn (i, equations) =>
            HOLset.addList (equations, #equations i))
          Term.empty_tmset available)
      fun excludes_every_equation given available =
        let
          val exclusions = List.map boolSyntax.mk_neg
            (argument_equations available)
        in
          counterexample (boolSyntax.list_mk_imp
            (List.map Thm.concl given @ exclusions, boolSyntax.F))
        end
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
      (* Prioritize the core and the conclusions it can use.  The index
         records each occurrence once across the argument DAG.  Binder
         islands contribute their free variables and keep all compound
         operands eligible, without opening the bound body. *)
      val dependencies = Susp.delay (fn () =>
        let
          val order = SmtSkeletonProve.new_semantic_order ()
          val empty = HOLset.empty order
          val compounds = ref empty
          fun add i (operand, index) =
            let val uses = Option.getOpt (Redblackmap.peek (index, operand), [])
            in
              if Term.is_var operand then ()
              else compounds := HOLset.add (!compounds, operand);
              Redblackmap.insert (index, operand, i :: uses)
            end
          val index = List.foldl (fn (i : instance, index) =>
              let val (a, b) = boolSyntax.dest_eq (#conclusion i) in
                add i (a, add i (b, index))
              end) (Redblackmap.mkDict order) instances
          fun record (t, operands) =
            if Redblackmap.inDomain (index, t) then HOLset.add (operands, t)
            else operands
          val seen = SmtReplayCanon.new_pointer_table ()
          fun occurrences t =
            SmtPointerTable.memo seen t (fn () =>
              record (t,
                if Term.is_comb t then
                  let val (f, x) = Term.dest_comb t
                  in HOLset.union (occurrences f, occurrences x) end
                else if Term.is_abs t then
                  HOLset.foldl record (!compounds)
                    (SmtReplayImport.free_variables_dag t)
                else empty))
        in (order, empty, index, occurrences) end)
      fun needed [] _ = []
        | needed core [_] = core
        | needed core available =
        let
          val (order, empty, index, occurrences) = Susp.force dependencies
          val candidates = HOLset.fromList order
            (List.map (fn i : instance => #implication i) available)
          fun visit (i : instance, (chosen, used, pending)) =
            if HOLset.member (chosen, #implication i) orelse
               not (HOLset.member (candidates, #implication i)) then
              (chosen, used, pending)
            else
              let
                val operands = List.foldl (fn (e, acc) =>
                  HOLset.union (occurrences e, acc)) empty (#equations i)
                val fresh = HOLset.difference (operands, used)
                val pending = HOLset.foldl (fn (operand, pending) =>
                  List.revAppend (Redblackmap.find (index, operand), pending))
                  pending fresh
              in
                (HOLset.add (chosen, #implication i),
                 HOLset.union (used, fresh), pending)
              end
          fun close (chosen, _, []) = chosen
            | close (chosen, used, i :: pending) =
                close (visit (i, (chosen, used, pending)))
          val chosen = close (empty, empty, core)
        in
          List.filter (fn i => HOLset.member (chosen, #implication i)) available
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
          val failed = ref (HOLset.empty Term.compare)
          fun argument e =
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
          fun conclude (i : instance) =
            let
              fun all [] found =
                    SOME (Drule.LIST_CONJ (List.rev found))
                | all (e :: rest) found =
                    case argument e of
                      NONE => NONE
                    | SOME proof => all rest (proof :: found)
            in
              case all (#equations i) [] of
                NONE => false
              | SOME equations =>
                  (units := Thm.MP (Thm.ASSUME (#implication i)) equations
                     :: !units;
                   concluded := HOLset.add (!concluded, #implication i);
                   failed := HOLset.empty Term.compare;
                   true)
            end
          fun done () =
            List.all (fn i : instance =>
              HOLset.member (!concluded, #implication i)) core
          (* A round can make earlier equations available on the next pass.
             The failed queries are shared until a new consequence is added. *)
          fun rounds pending =
            if done () then pending
            else
              let val left = List.filter (not o conclude) pending in
                if List.length left = List.length pending then left
                else rounds left
              end
          fun core_refutation () =
            List.foldl (fn (unit, theorem) => Drule.PROVE_HYP unit theorem)
              theorem (!units)
          val priority = needed core available
          val left = rounds priority
        in
          if done () then Proved (core_refutation ())
          (* A point excluding all the argument equations also satisfies
             every congruence instance. *)
          else if excludes_every_equation given available then
            decline "the exclusion query has a counterexample"
          else
            let
              val ordered = HOLset.fromList Term.compare
                (List.map #implication priority)
              val others = List.filter (fn i : instance =>
                not (HOLset.member (ordered, #implication i))) available
              val pending = rounds (left @ others)
            in
              if done () then Proved (core_refutation ())
              else
                case (if List.null (!units) then NONE
                      else attempt (fn () => refute (given @ !units) [])) of
                  SOME theorem => Proved theorem
                | NONE =>
                  case List.find (fn e =>
                           not (Redblackmap.inDomain (!known, e)))
                         (List.concat (List.map #equations pending)) of
                    SOME e => Undecided e
                  | NONE => decline "no argument equations follow"
            end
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
                handle error as Feedback.HOL_ERR detail =>
                  if SmtResource.is_limit detail then raise error
                  else fn () => raise error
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
            SmtResource.limited_rung SmtResource.max_split_query_time
              (fn () =>
                let
                  (* One query excludes all the argument equations. *)
                  val equations = argument_equations instances
                  val excluded = List.map (Thm.ASSUME o boolSyntax.mk_neg)
                    equations
                  val _ = from (facts @ excluded) goal boolSyntax.F
                in finish (cases facts instances e) end) () budget
    in
      {rounds = rounds, split = split}
    end

  fun repeated_operands keep t =
    let
      val uses = SmtReplayCanon.new_pointer_table ()
      val shared = ref []
      fun use argument =
        if not (keep argument) orelse List.null (arguments argument) then ()
        else
          case SmtPointerTable.probe uses argument of
            SmtPointerTable.Bound false =>
              (shared := argument :: !shared;
               SmtPointerTable.insert uses argument true)
          | SmtPointerTable.Bound true => ()
          | SmtPointerTable.Unbound place =>
              SmtPointerTable.settle uses place argument false
      val () = app_nodes (fn _ => List.app use) t
      fun repeated term = SmtPointerTable.lookup uses term = SOME true
    in (!shared,repeated) end

  fun indexed_names terms =
    let
      val table = SmtReplayCanon.new_pointer_table ()
      fun name term =
        let val variable = Term.genvar (Term.type_of term) in
          SmtPointerTable.insert table term variable;
          (variable, term)
        end
      val names = List.map name terms
    in (names, SmtPointerTable.lookup table) end

  fun operand_names index terms t =
    case terms of
      [] => ([], [], t)
    | terms =>
        let
          val (names, replace) = index terms
          val {whole, below} = rebuild replace
        in
          (names,
           List.map (fn (variable, named) =>
             (boolSyntax.mk_eq (variable, below named), named)) names,
           whole t)
        end

  fun repeated_names index keep t =
    operand_names index (#1 (repeated_operands keep t)) t

  fun shared_names keep t =
    if SmtPointerTable.shared_enough 128 arguments
        {hint = SmtResource.pointer_code, same = Portable.pointer_eq} [t]
    then
      let val ordered = name_terms o HOLset.listItems o
            HOLset.fromList Term.compare
      in repeated_names ordered keep t end
    else ([], [], t)

  fun name_with_sources (names, facts, goal) =
    let
      val (named, restore) = assuming names
        (List.map (fn (equation, term) => (equation, Thm.REFL term)) facts)
        goal
    in
      (names,named,restore)
    end

  val name_shared_with_sources = name_with_sources o shared_names (Lib.K true)
  val name_repeated_with_sources =
    name_with_sources o repeated_names indexed_names (Lib.K true)

  (* Repeated operands multiply the unfolding work when one contains
     another. Follow these dependencies in the original application DAG. *)
  fun name_nested_with_sources scope prepare t =
    let
      val (terms,repeated) = repeated_operands (Lib.K true) t
      val seen = SmtReplayCanon.new_pointer_table ()
      fun depends term = SmtPointerTable.memo seen term (fn () =>
        List.exists (fn operand => repeated operand orelse depends operand)
          (arguments term))
      fun finish (names,facts,goal) =
        let
          val premises = ListPair.mapEq (fn ((v,_),(fact,_)) => (v,fact))
            (names,facts)
          val (query,unfold) = scope premises goal
          val restore = restore_assumptions names
            (List.map (fn (eq, t) => (eq,Thm.REFL t)) facts)
        in (names,query,restore o unfold) end
    in
      if not (List.exists depends terms) then NONE
      else
        case prepare of
          NONE => SOME (finish (operand_names indexed_names terms t))
        | SOME share =>
            let val (shared, back) = share t
                val (names, compact, restore) = finish
                  (repeated_names indexed_names (Lib.K true) shared)
            in SOME (names, compact, back o restore) end
    end

  fun name_shared t =
    let val (_,named,restore) = name_shared_with_sources t
    in (named,restore) end

  (* Restore array names and shared scalar operands in one instantiation
     of the compact obligation. Restore each source operand once, without
     visiting the terms that the original names stand for. *)
  fun instantiate_shared substitutions t =
    let
      val (names, facts, goal) =
        shared_names (not o Lib.can Type.dom_rng o Term.type_of) t
      val table = List.foldl (fn ((v, source), table) =>
        Redblackmap.insert (table, v, source))
        (Redblackmap.mkDict Term.compare) substitutions
      val seen = SmtReplayCanon.new_pointer_table ()
      fun restore t = SmtPointerTable.memo seen t (fn () =>
        if Term.is_var t then Option.getOpt (Redblackmap.peek (table, t), t)
        else if Term.is_comb t then
          let val (f, x) = Term.dest_comb t
          in Term.mk_comb (restore f, restore x) end
        else t)
      val sigma = List.map (fn (v, source) => {redex = v, residue = source})
        (substitutions @ List.map (fn (v, t) => (v, restore t)) names)
      fun back theorem =
        List.foldl (fn ((_, term), th) =>
          SmtReplayTermBridge.match_mp th (Thm.REFL (restore term)))
          (Thm.INST sigma theorem) facts
    in
      (List.map #1 facts, goal, back)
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
  fun transitivity_instances literal edges =
    let
      val empty = HOLset.empty Term.compare
      fun neighbours graph v =
        Option.getOpt (Redblackmap.peek (graph, v), empty)
      fun join ((a, b), graph) =
        let
          fun add (x, y, graph) =
            Redblackmap.insert (graph, x, HOLset.add (neighbours graph x, y))
        in add (a, b, add (b, a, graph)) end
      (* Literal pairs already have a fixed value.  Eliminate only vertices
         whose equality to a neighbour can vary. *)
      fun least graph =
        #1 (Redblackmap.foldl (fn (v, set, (found, degree)) =>
              let val n = HOLset.numItems set in
                if n < degree andalso not (Option.isSome (literal v)) then
                  (SOME (v, set), n)
                else (found, degree)
              end)
            (NONE, Redblackmap.numItems graph) graph)
      fun eliminate graph facts =
        case least graph of
          NONE => facts
        | SOME (v, set) =>
            let
              fun triangle ((u, w), (graph, facts)) =
                let val facts = transitivity (u, v, w) :: facts in
                  case (literal u, literal w) of
                    (SOME a, SOME b) =>
                      if a <> b then (graph, facts)
                      else (graph, transitivity (v, u, w) ::
                                   transitivity (u, w, v) :: facts)
                  | _ => (join ((u, w), graph),
                          transitivity (v, u, w) ::
                          transitivity (u, w, v) :: facts)
                end
              fun pairs [] (graph, facts) = (graph, facts)
                | pairs (u :: rest) state =
                    pairs rest (List.foldl (fn (w, state) =>
                      triangle ((u, w), state)) state rest)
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
      eliminate (List.foldl (fn ((a, b), graph) =>
          if Option.isSome (literal a) andalso Option.isSome (literal b)
          then graph else join ((a, b), graph))
        (Redblackmap.mkDict Term.compare) edges) []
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

  (* Visit the literal values in each component of the equality graph. *)
  fun app_literals literal_node component edges =
    let
      fun neighbours graph v =
        Option.getOpt (Redblackmap.peek (graph, v), [])
      fun add ((a, b), graph) =
        Redblackmap.insert (graph, a, b :: neighbours graph a)
      val graph =
        List.foldl (fn ((a, b), graph) => add ((b, a), add ((a, b), graph)))
          (Redblackmap.mkDict Term.compare) edges
      fun visit ([], seen) = seen
        | visit (v :: rest, seen) =
            if HOLset.member (seen, v) then visit (rest, seen)
            else
              (literal_node v;
               visit (neighbours graph v @ rest, HOLset.add (seen, v)))
      fun next (v, _, seen) =
        if HOLset.member (seen, v) then seen
        else let val seen = visit ([v], seen) in component (); seen end
    in
      ignore (Redblackmap.foldl next (HOLset.empty Term.compare) graph)
    end

  fun distinct_literals closed t =
    let
      exception Distinct
      val first = ref NONE
      fun note v =
        case (literal_value v, !first) of
          (SOME value, SOME previous) =>
            if value = previous then () else raise Distinct
        | (SOME value, NONE) => first := SOME value
        | (NONE, _) => ()
      val edges = #2 (closed_equations closed t)
    in
      if List.exists (fn (a, b) => is_literal a orelse is_literal b) edges
      then (app_literals note (fn () => first := NONE) edges; false)
           handle Distinct => true
      else false
    end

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
      val values = ref (Redblackmap.mkDict Term.compare)
      fun literal t =
        case Redblackmap.peek (!values, t) of
          SOME value => value
        | NONE =>
            let val value = literal_value t in
              values := Redblackmap.insert (!values, t, value);
              value
            end
      val literals = ref []
      val fixed = ref []
      fun note t = if Option.isSome (literal t)
                   then literals := t :: !literals else ()
      fun pairs [] = ()
        | pairs (t :: rest) =
            (List.app (fn u =>
               let val eq = bossLib.EVAL (oriented (t, u)) in
                 fixed := (if literal t = literal u then Drule.EQT_ELIM eq
                           else Drule.EQF_ELIM eq) :: !fixed
               end) rest;
             pairs rest)
      fun component () = (pairs (!literals); literals := [])
      val () =
        if List.exists (fn (a, b) => Option.isSome (literal a) orelse
                                   Option.isSome (literal b)) edges
        then app_literals note component edges
        else ()
      val facts = List.revAppend (!fixed, transitivity_instances literal edges)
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

  datatype equality_result =
      OtherTheories
    | EqualityProof of Thm.thm
    | EqualityCounterexample

  (* On these sorts, equality and distinct literals describe the scalar
     values completely. Booleans are handled by the propositional solver.
     Reject interpreted operators, binders and function-valued arguments. *)
  fun equality_fragment t =
    let
      fun scalar ty =
        ty = Type.bool orelse Type.is_vartype ty orelse
        Lib.mem ty literal_value_types
      val seen = SmtReplayCanon.new_pointer_table ()
      fun visit node = SmtPointerTable.memo seen node (fn () =>
        scalar (Term.type_of node) andalso
        (case SmtSkeletonProve.skeleton_children node of
           SOME children => List.all visit children
         | NONE =>
             if Term.is_var node then true
             else if boolSyntax.is_eq node then
               let val (a, b) = boolSyntax.dest_eq node
               in visit a andalso visit b end
             else if is_literal node then true
             else if Term.is_comb node then
               let val (head, args) = boolSyntax.strip_comb node in
                 Term.is_var head andalso List.all visit args
               end
             else false))
    in visit t end

  (* Only unconditional equations enter the closure. A conjunction
     supplies both facts, with hypothesis proofs opened only when used. *)
  fun asserted_equations premises =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      fun collect t prove facts =
        if not (SmtPointerTable.mark seen t) then facts
        else if boolSyntax.is_eq t then (boolSyntax.dest_eq t, prove) :: facts
        else if boolSyntax.is_conj t then
          let
            val (a, b) = boolSyntax.dest_conj t
            val pair = Susp.delay (fn () => Drule.CONJ_PAIR (Susp.force prove))
          in
            collect b (Susp.delay (fn () => #2 (Susp.force pair)))
              (collect a (Susp.delay (fn () => #1 (Susp.force pair))) facts)
          end
        else facts
    in
      List.foldl (fn (t, facts) =>
        collect t (Susp.delay (fn () => Thm.ASSUME t)) facts) [] premises
    end

  datatype node = Leaf of Term.term | Apply of int * int

  (* Intern application DAGs by their children, sharing semantic leaves. *)
  fun node_index () =
    let
      val pair_order = Lib.pair_compare (Int.compare, Int.compare)
      val term_order = SmtSkeletonProve.new_semantic_order ()
      fun node_order (Leaf a, Leaf b) = term_order (a, b)
        | node_order (Apply a, Apply b) = pair_order (a, b)
        | node_order (Leaf _, Apply _) = LESS
        | node_order (Apply _, Leaf _) = GREATER
      val seen = SmtReplayCanon.new_pointer_table ()
      val index = ref (Redblackmap.mkDict node_order)
      val numbered = ref []
      val next = ref 0
      fun intern t = SmtPointerTable.memo seen t (fn () =>
        let
          val key = if Term.is_comb t then
              Apply (intern (Term.rator t), intern (Term.rand t))
            else Leaf t
        in
          case Redblackmap.peek (!index, key) of
            SOME i => i
          | NONE =>
              let val i = !next in
                next := i + 1;
                index := Redblackmap.insert (!index, key, i);
                numbered := (t, key) :: !numbered;
                i
              end
        end)
    in (intern, fn () => Vector.fromList (List.rev (!numbered))) end

  (* Index each application by its two child classes. A union reindexes
     only the uses of the smaller class. Old keys mention a retired root
     and cannot be queried again. The merge callback runs before the
     parent changes so that checked links can capture their proof paths. *)
  fun class_graph nodes =
    let
      val n = Vector.length nodes
      val parents = Array.tabulate (n, Lib.I)
      val sizes = Array.array (n, 1)
      val uses = Array.array (n, [])
      val signatures = ref (Redblackmap.mkDict
        (Lib.pair_compare (Int.compare, Int.compare)))
      fun add_use i app =
        Array.update (uses, i, app :: Array.sub (uses, i))
      fun register (i, (_, Apply (f, x)), apps) =
            (add_use f i;
             if f = x then () else add_use x i;
             i :: apps)
        | register (_, _, apps) = apps
      val apps = Vector.foldri register [] nodes
      fun parent i = Array.sub (parents, i)
      fun root i =
        let val p = parent i in if i = p then i else root p end
      fun join (i,j) record pending =
        let val a = root i and b = root j in
          if a = b then pending
          else
            let
              val (small, big, first, last) =
                if Array.sub (sizes, a) <= Array.sub (sizes, b)
                then (a, b, i, j) else (b, a, j, i)
              val changed = Array.sub (uses, small)
            in
              record (small, first, last);
              Array.update (parents, small, big);
              Array.update (sizes, big,
                Array.sub (sizes, big) + Array.sub (sizes, small));
              Array.update (uses, small, []);
              Array.update (uses, big, changed @ Array.sub (uses, big));
              changed @ pending
            end
        end
      fun children i = case #2 (Vector.sub (nodes, i)) of
          Apply args => args
        | Leaf _ => raise Feedback.mk_HOL_ERR "SmtCongruence"
                      "class_graph" "expected an application"
      fun close done equate =
        let
          fun scan [] = ()
            | scan (i :: pending) =
                if done () then ()
                else
                  let
                    val (f,x) = children i
                    val key = (root f, root x)
                  in
                    case Redblackmap.peek (!signatures, key) of
                      NONE =>
                        (signatures :=
                           Redblackmap.insert (!signatures, key, i);
                         scan pending)
                    | SOME j =>
                        scan (if root i = root j then pending
                              else equate (i,j) pending)
                  end
        in scan apps end
    in
      {parent = parent, root = root, children = children,
       join = join, close = close}
    end

  fun prove_asserted_equality t =
    let
      val (premises, conclusion) = boolSyntax.strip_imp_only t
    in
      if not (boolSyntax.is_eq conclusion) then NONE
      else case asserted_equations premises of
        [] => NONE
      | facts =>
        let
          val (intern, snapshot) = node_index ()
          fun endpoints (a,b) = (intern a, intern b)
          val goal as (lhs, rhs) = boolSyntax.dest_eq conclusion
          val (left, right) = endpoints goal
          val equations = List.map (fn (ends, th) =>
            (endpoints ends, th)) facts
          val nodes = snapshot ()
          val {parent, root, children, join, close} = class_graph nodes
          val links =
            Array.array (Vector.length nodes, NONE : Thm.thm Susp.susp option)
          fun term i = #1 (Vector.sub (nodes, i))
          fun path i =
            case Array.sub (links, i) of
              NONE => Susp.delay (fn () => Thm.REFL (term i))
            | SOME link =>
                let val tail = path (parent i) in
                  Susp.delay (fn () =>
                    Thm.TRANS (Susp.force link) (Susp.force tail))
                end
          fun explain (i,j) =
            if i = j then Susp.delay (fn () => Thm.REFL (term i))
            else
              let val a = path i and b = path j in
                Susp.delay (fn () =>
                  Thm.TRANS (Susp.force a) (Thm.SYM (Susp.force b)))
              end
          fun exact l r th =
            Thm.SYM (SmtReplayTermBridge.exact_left r
              (Thm.SYM (SmtReplayTermBridge.exact_left l th)))
          fun merge (ends as (i,_)) proof =
            join ends (fn (small, first, last) =>
              let
                val source = path first and dest = path last
                val orient = if i = first then Lib.I else Thm.SYM
                val link = Susp.delay (fn () =>
                  Thm.TRANS (Thm.SYM (Susp.force source))
                    (Thm.TRANS (orient (Susp.force proof)) (Susp.force dest)))
              in Array.update (links, small, SOME link) end)
          fun assert ((i,j), proof) =
            let val oriented = Susp.delay (fn () =>
              exact (term i) (term j) (Susp.force proof))
            in ignore (merge (i,j) oriented []) end
          fun equate (i,j) =
            let
              val (f,x) = children i and (g,y) = children j
              val operator = explain (f,g)
              val operand = explain (x,y)
              val a = term i and b = term j
              val proof = Susp.delay (fn () =>
                SmtReplayTermBridge.application_bridge a b
                  (exact (Term.rator a) (Term.rator b) (Susp.force operator))
                  (exact (Term.rand a) (Term.rand b) (Susp.force operand)))
            in merge (i,j) proof end
          fun done () = root left = root right
          val () = List.app assert equations
          val () = close done equate
        in
          if done () then
            let
              val theorem = exact lhs rhs (Susp.force (explain (left,right)))
            in SOME (List.foldr (fn (p, th) => Thm.DISCH p th)
                                  theorem premises)
            end
          else NONE
        end
    end

  (* Every observed equation may hold, even under a guard or negation.
     Numeric literals can have the same value, and Boolean terms share
     one class because their values cannot be chosen independently.
     These unions constrain the application index only. *)
  fun potential_classes t =
    let
      val (intern, snapshot) = node_index ()
      val equations = ref []
      val boolean = ref NONE
      val values = ref (Redblackmap.mkDict
        (Lib.pair_compare (Type.compare, String.compare)))
      fun pair i j = equations := (i,j) :: !equations
      fun note term _ =
        let
          val i = intern term
          val ty = Term.type_of term
        in
          if ty = Type.bool then
            (case !boolean of NONE => boolean := SOME i | SOME j => pair i j)
          else
            (case literal_value term of
               NONE => ()
             | SOME value =>
                 let val key = (ty, value) in
                   case Redblackmap.peek (!values, key) of
                     SOME j => pair i j
                   | NONE =>
                       values := Redblackmap.insert (!values, key, i)
                 end);
          if boolSyntax.is_eq term then
            let val (a,b) = boolSyntax.dest_eq term
            in pair (intern a) (intern b) end
          else ()
        end
      val () = app_nodes note t
      val {root, join, close, ...} = class_graph (snapshot ())
      fun merge ends = join ends (fn _ => ())
      val () = List.app (fn ends => ignore (merge ends [])) (!equations)
      val () = close (fn () => false) merge
    in root o intern end

  (* Each cross-class pair of arguments can receive distinct values:
     reserve disjoint values for the non-Boolean components, respecting
     the fixed literals, and keep the SAT assignment to Booleans.
     All observed equations are within components. Applications of the
     same head that agree on their arguments have the same signature and
     a congruence constraint. The sparse model thus gives a consistent
     value for that head on every observed argument tuple. *)
  fun scalar_instances t apps =
    case apps of
      [] => []
    | [_] => []
    | _ =>
        let
          val class = potential_classes t
          fun signature_of app =
            let val (head, args) = boolSyntax.strip_comb app
            in (head, List.map class args) end
        in
          application_instances_by signature_of
            (Lib.pair_compare (Term.compare, Lib.list_compare Int.compare))
            (fn _ => true) apps
        end

  (* The propositional graph opens Boolean equations. Reflexive scalar
     equations are otherwise opaque atoms and need a checked truth rewrite. *)
  fun reflexive_equalities t =
    let
      val order = SmtSkeletonProve.new_semantic_order ()
      fun simplify node =
        if boolSyntax.is_eq node then
          let val (a, b) = boolSyntax.dest_eq node in
            if Term.type_of a <> Type.bool andalso order (a, b) = EQUAL then
              SOME
                (Drule.EQT_INTRO (SmtReplayTermBridge.nodewise_equality a b))
            else NONE
          end
        else NONE
    in
      case SmtReplayCanon.rewrite_shared
        {whole = fn _ => NONE, node = simplify} t of
        NONE => (t, Lib.I)
      | SOME theorem =>
          (boolSyntax.rhs (Thm.concl theorem),
           SmtReplayTermBridge.match_eq_mp (Thm.SYM theorem))
    end

  (* Supply the checked congruence implications themselves to SAT. In
     this fragment there are no other theory facts for an iterative search
     to uncover, and no reason to query the argument equations separately. *)
  fun equality_prove t =
    if not (equality_fragment t) then OtherTheories
    else
      case (prove_asserted_equality t
        handle error as Feedback.HOL_ERR detail =>
          if SmtResource.is_limit detail then raise error else NONE) of
        SOME theorem => EqualityProof theorem
      | NONE =>
          let
            fun application u = Term.is_var (#1 (boolSyntax.strip_comb u))
            val {instances, target, back} =
              expand_with (scalar_instances t) application application t
            val (opened, restore) = reflexive_equalities
              (boolSyntax.list_mk_imp
                (List.map #implication instances, target))
            val (closed, reopen) =
              close_equalities (fn ty => ty <> Type.bool) opened
          in
            case propositional_result closed of NONE => EqualityCounterexample
            | SOME theorem => EqualityProof (back (restore (reopen theorem)))
          end
      handle error as Feedback.HOL_ERR detail =>
        if SmtResource.is_limit detail then raise error else OtherTheories

end
