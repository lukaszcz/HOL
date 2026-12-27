(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtStepProve :> SmtStepProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtStepProve"

  fun profile name f x =
    Profile.profile_with_exn_name ("step(" ^ name ^ ")") f x

  datatype theory =
      FloatingPoint
    | Strings
    | Sequences
    | Bags
    | ArraysSets
    | Datatypes
    | Words
    | Arithmetic

  val all_theories =
    [FloatingPoint, Strings, Sequences, Bags, ArraysSets, Datatypes, Words,
     Arithmetic]

  fun theory_name theory =
    case theory of
      FloatingPoint => "floating point"
    | Strings => "strings"
    | Sequences => "sequences"
    | Bags => "bags"
    | ArraysSets => "arrays/sets"
    | Datatypes => "datatypes"
    | Words => "words"
    | Arithmetic => "arithmetic"

  fun is_string_value_type ty =
    case Lib.total Type.dest_thy_type ty of
      SOME {Thy = "smtstring", ...} => true
    | _ => false

  (* An atom about strings or regular languages themselves, such as an
     equation between two strings, unlike a comparison of their lengths. *)
  fun is_string_atom t =
    Term.type_of t = Type.bool andalso Term.is_comb t andalso
    List.exists (is_string_value_type o Term.type_of)
      (#2 (boolSyntax.strip_comb t))

  (* The datatypes whose constructors the datatype prover reasons about.
     Lists belong to the sequence prover, and [one] has no facts to use. *)
  fun datatype_type ty =
    SmtDatatypeProve.datatype_owned_type ty andalso
    not (listSyntax.is_list_type ty) andalso ty <> oneSyntax.one_ty

  (* Whether the values of [ty] are among those the theory is about. *)
  fun carries theory ty =
    let
      fun operator segments =
        case Lib.total Type.dest_thy_type ty of
          SOME {Thy, ...} => Lib.mem Thy segments
        | NONE => false
    in
      case theory of
        FloatingPoint => operator ["binary_ieee", "smtfloat"]
      | Strings =>
          is_string_value_type ty orelse ty = stringSyntax.string_ty orelse
          ty = stringSyntax.char_ty
      | Sequences => listSyntax.is_list_type ty
      | Bags => Lib.can Type.dom_rng ty
      | ArraysSets => Lib.can Type.dom_rng ty
      | Datatypes => datatype_type ty
      | Words => wordsSyntax.is_word_type ty
      | Arithmetic => Library.is_number_type ty
    end

  (* A numeral that is an argument of a word operation or of an index into a
     word: such a number is no arithmetic. *)
  fun index_numeral tm =
    Term.is_comb tm andalso numSyntax.is_numeral (Term.rand tm) andalso
    let val head = #1 (boolSyntax.strip_comb tm) in
      Term.is_const head andalso
      Lib.mem (#Thy (Term.dest_thy_const head)) ["words", "fcp"]
    end

  (* The theories that occur in [t], in the order their provers are tried,
     and whether a string atom occurs, from one walk that visits each shared
     subterm once.  Datatypes, words and arithmetic are read off the types of
     the subterms.  A word literal is not opened, and an index numeral is
     passed over. *)
  fun theories_of t =
    let
      val floating_point = ref false
      val strings = ref false
      val string_atoms = ref false
      val sequences = ref false
      val bags = ref false
      val arrays = ref (SmtArrayProve.has_function_equality_disjunct t)
      val datatypes = ref false
      val words = ref false
      val arithmetic = ref false
      val fp_term = SmtFpProve.new_is_fp_theory_term ()
      fun test found predicate subterm =
        if !found orelse not (predicate subterm) then () else found := true
      fun note in_value subterm =
        let val ty = Term.type_of subterm in
          test floating_point fp_term subterm;
          test strings SmtStringProve.is_string_theory_node subterm;
          test string_atoms is_string_atom subterm;
          if in_value then ()
          else test sequences SmtSeqProve.is_sequence_head subterm;
          test bags SmtBagProve.is_bag_encoding_node subterm;
          test arrays SmtArrayProve.is_array_family_node subterm;
          if carries Words ty then words := true
          else if carries Arithmetic ty then arithmetic := true
          else if carries Datatypes ty then datatypes := true
          else ()
        end
      val seen = SmtReplayCanon.new_pointer_table ()
      (* String values are opened last: the lists inside them are not
         sequence terms, unless they also occur outside. *)
      val values = ref []
      (* A node enters the table when it is left (see [SmtResource.scan]). *)
      fun walk in_value under subterm =
        case SmtPointerTable.probe seen subterm of
          SmtPointerTable.Bound () => ()
        | SmtPointerTable.Unbound place =>
           (note in_value subterm;
            if wordsSyntax.is_word_literal subterm then ()
            else if not in_value andalso
                    SmtSeqProve.is_smtstr_value subterm then
              values := subterm :: !values
            else
              List.app (walk in_value (under orelse Term.is_abs subterm))
                (if index_numeral subterm then [Term.rator subterm]
                 else SmtResource.term_children_under under subterm);
            SmtPointerTable.settle seen place subterm ())
      val () = walk false false t
      val () = List.app (fn value =>
        List.app (walk true false) (SmtResource.term_children value)) (!values)
    in
      (List.mapPartial (fn (theory, found) =>
           if !found then SOME theory else NONE)
         [(FloatingPoint, floating_point), (Strings, strings),
          (Sequences, sequences), (Bags, bags), (ArraysSets, arrays),
          (Datatypes, datatypes), (Words, words), (Arithmetic, arithmetic)],
       !string_atoms)
    end

  fun mentions_arithmetic t =
    List.exists (fn theory => theory = Arithmetic) (#1 (theories_of t))

  (* The methods of one theory for [t], as rungs of a budget ladder.  The
     string searches are not among them (see [prove_closed]).  String
     evaluation is left out if not [evaluate]. *)
  fun theory_rungs evaluate t theory =
    let
      fun named name rung budget = profile name rung budget
      fun rung name prove =
        named name (SmtResource.budget_rung (fn () => prove t))
      val admission = SmtDatatypeProve.default_admission
    in
      case theory of
        FloatingPoint =>
          [rung "floating-point"
             (SmtFpProve.fp_prove_with_decompositions_and_arith
                SmtArithProve.prove [])]
      | Strings =>
          named "strings:rewrite" (SmtStringProve.string_step_rewrite_rung t)
          :: (if evaluate then
                [named "strings:evaluation"
                   (SmtStringProve.string_step_evaluation_rung
                      SmtArithProve.prove t)]
              else [])
      | Sequences =>
          [named "sequences"
             (fn budget => SmtSeqProve.seq_rung (admission ()) budget t)]
      | Bags =>
          [named "bags"
             (SmtBagProve.bag_rung (admission ()) SmtArithProve.prove t)]
      | ArraysSets => [named "arrays/sets" (SmtArrayProve.array_rung t)]
      | Datatypes =>
          [rung "datatypes"
             (SmtDatatypeProve.datatype_prove_without_metis_with_admission
                (admission ()))]
      | Words => [rung "words" SmtWordProve.prove]
      | Arithmetic => [rung "arithmetic" SmtArithProve.prove]
    end

  fun uninterpreted ty =
    ty <> Type.bool andalso
    not (List.exists (fn theory => carries theory ty) all_theories)

  (* The theory that the head of an application belongs to: sequences for the
     heads their prover reads, otherwise that of the segment of a constant, or
     of its result for the constants of HolSmt.  A variable belongs to
     none. *)
  fun theory_of_application t =
    let
      val head = #1 (boolSyntax.strip_comb t)
      fun of_result () =
        List.find (fn theory => carries theory (Term.type_of t)) all_theories
    in
      if not (Term.is_const head) then NONE
      else if SmtSeqProve.is_sequence_head head then SOME Sequences
      else
        case #Thy (Term.dest_thy_const head) of
          "binary_ieee" => SOME FloatingPoint
        | "smtfloat" => SOME FloatingPoint
        | "smtstring" => SOME Strings
        | "smtstringz3" => SOME Strings
        | "string" => SOME Strings
        | "bag" => SOME Bags
        | "pred_set" => SOME ArraysSets
        | "combin" => SOME ArraysSets
        | "pair" => SOME Datatypes
        | "words" => SOME Words
        | "integer_word" => SOME Words
        | "bitstring" => SOME Words
        | "bit" => SOME Arithmetic
        | "int_bitwise" => SOME Arithmetic
        | "option" => SOME Datatypes
        | "sum" => SOME Datatypes
        | "smtfloatReplay" => SOME FloatingPoint
        | "fcp" => SOME Words
        | "num" => SOME Arithmetic
        | "prim_rec" => SOME Arithmetic
        | "arithmetic" => SOME Arithmetic
        | "numeral" => SOME Arithmetic
        | "integer" => SOME Arithmetic
        | "realax" => SOME Arithmetic
        | "real" => SOME Arithmetic
        | "intreal" => SOME Arithmetic
        | "HolSmt" => of_result ()
        (* membership is defined in [bool] *)
        | "bool" =>
            if pred_setSyntax.is_in t then SOME ArraysSets else NONE
        | _ =>
            if TypeBase.is_constructor head orelse TypeBase.is_case t then
              SOME Datatypes
            else NONE
    end

  (* How the provers of [theories] read the head of an application.  The
     arithmetic, word and array provers classify their own heads.  Other
     provers can still read their operators when congruence is supplied. *)
  fun reading theories t =
    case theory_of_application t of
      NONE => SmtArithProve.Unread
    | SOME theory =>
        if not (List.exists (fn other => other = theory) theories) then
          SmtArithProve.Unread
        else if theory = Arithmetic then SmtArithProve.reading t
        else
          let
            fun by decides =
              if decides t then SmtArithProve.Decides else SmtArithProve.Partly
          in
            case theory of
              Words => by SmtWordProve.decides
            | ArraysSets => by SmtArrayProve.decides
            | _ =>
                if TypeBase.is_constructor (#1 (boolSyntax.strip_comb t))
                then SmtArithProve.Decides else SmtArithProve.Partly
          end

  (* An application that the provers of [theories] may not relate to another
     one with the same head: no connective, and either they do not decide the
     equality of two of them from that of the arguments, or the theory of the
     head does not decide the equality of some argument, or of the value unless
     it is a truth value. *)
  fun takes_part theories t =
    let
      val (head, arguments) = boolSyntax.strip_comb t
      val theory = theory_of_application t
      val connective =
        not (Option.isSome theory) andalso Term.is_const head andalso
        Lib.mem (#Thy (Term.dest_thy_const head)) ["bool", "min"]
      fun undecided theory =
        List.exists (not o carries theory o Term.type_of) arguments orelse
        (Term.type_of t <> Type.bool andalso
         not (carries theory (Term.type_of t)))
    in
      not connective andalso
      (reading theories t <> SmtArithProve.Decides orelse
       undecided (valOf theory))
    end

  (* A variable stands for an application if no prover reads its head.  A
     constructor is always kept: it is distinct from the other constructors
     of its type. *)
  fun abstracted theories t =
    reading theories t = SmtArithProve.Unread andalso
    not (TypeBase.is_constructor (#1 (boolSyntax.strip_comb t)))

  (* [leaf] proves the arithmetic atoms of the skeleton. *)
  fun skeleton leaf t =
    #theorem (SmtSkeletonDispatch.prove
      (SmtSkeletonDispatch.new_context leaf) t)

  fun ladder leaf evaluate theories t =
    SmtResource.budget_ladder
      (profile "propositional"
         (SmtResource.budget_rung (fn () =>
           SmtCongruence.propositional_prove t)))
      (profile "skeleton" (SmtResource.budget_rung (fn () => skeleton leaf t))
       :: List.concat (List.map (theory_rungs evaluate t) theories))

  (* The theory methods on an atom. *)
  fun theory_prove atom =
    case List.concat (List.map (theory_rungs true atom)
                        (#1 (theories_of atom))) of
      [] => raise ERR "theory_prove" "the atom belongs to no theory"
    | first :: rest => SmtResource.budget_ladder first rest

  (* [t] with its equations of uninterpreted types closed, by the
     propositional methods and the provers of its theories that [wanted]
     selects. *)
  fun closed_type ty = uninterpreted ty orelse is_string_value_type ty

  fun closed_prove wanted t =
    let
      val (closed, reopen) =
        SmtCongruence.close_equalities closed_type t
    in
      reopen (ladder theory_prove true
        (List.filter wanted (#1 (theories_of closed))) closed)
    end

  (* Theories are combined by congruence: each proves the equations of its
     own sort between the arguments of the applications that take part, and
     the equations of those applications follow. *)
  fun combination wanted theories =
    SmtCongruence.congruence
      {takes_part = takes_part theories,
       abstract = abstracted theories,
       values = SmtCongruence.distinct_literals closed_type,
       equation = fn ty =>
         closed_prove (fn theory => wanted theory andalso carries theory ty),
       goal = closed_prove wanted,
       counterexample = SmtArithProve.ordered_counterexample}

  (* Try the premises connected to the conclusion before building a
     large array observation basis. Ground symbols can connect otherwise
     closed premises, and a conjunction contributes its individual facts.
     This is a stronger goal: a failure says nothing about the full step. *)
  fun focused_implication target =
    let
      val (binders, body) = boolSyntax.strip_forall target
      val (premises, conclusion) = boolSyntax.strip_imp_only body
      val order = SmtSkeletonProve.new_semantic_order ()
      val empty = HOLset.empty order
      val conjunctions = SmtReplayCanon.new_pointer_table ()
      val facts = ref []
      fun collect t prove =
        if not (SmtPointerTable.mark conjunctions t) then ()
        else if boolSyntax.is_conj t then
          let
            val (l, r) = boolSyntax.dest_conj t
            val pair = Susp.delay (fn () => Drule.CONJ_PAIR (prove ()))
          in
            collect l (fn () => #1 (Susp.force pair));
            collect r (fn () => #2 (Susp.force pair))
          end
        else facts := (t, prove) :: !facts
      val () = List.app (fn t => collect t (fn () => Thm.ASSUME t)) premises
      val facts = Vector.fromList (List.rev (!facts))
    in
      if Vector.length facts < 2 then NONE
      else
        let
          val exposed = SmtReplayCanon.new_pointer_table ()
          val scoped = SmtReplayCanon.new_pointer_table ()
          val heads = SmtReplayCanon.new_pointer_table ()
          fun opaque_symbol t = Term.is_var t orelse
            (Term.is_const t andalso
             let val {Thy, ...} = Term.dest_thy_const t in
               Thy <> "min" andalso Thy <> "bool" andalso
               not (Option.isSome (theory_of_application t))
             end)
          fun head t = SmtPointerTable.memo heads t (fn () =>
            if Term.is_comb t then head (Term.rator t) else t)
          fun merge ((a, b), (c, d)) =
            (HOLset.union (a, c), HOLset.union (b, d))
          fun remove v set =
            if HOLset.member (set, v) then HOLset.delete (set, v) else set
          (* A read can require a premise about the entire function, but
             does not connect to every other read with the same operator.
             Index premises by actual symbols and applications, and use
             the operator only as an additional lookup from a read. *)
          fun symbols under t = SmtPointerTable.memo
            (if under then scoped else exposed) t (fn () =>
              if opaque_symbol t then (HOLset.add (empty, t), empty)
              else if Term.is_comb t then
                let
                  val (f, x) = Term.dest_comb t
                  val (ordinary, operators) = merge
                    (if opaque_symbol f then (empty, HOLset.add (empty, f))
                     else symbols under f, symbols under x)
                in
                  (if boolSyntax.is_eq t andalso
                      Lib.can Type.dom_rng (Term.type_of (boolSyntax.lhs t))
                   then
                     HOLset.union (ordinary, operators)
                   else if not under andalso opaque_symbol (head t) then
                     HOLset.add (ordinary, t) else ordinary, operators)
                end
              else if Term.is_abs t then
                let
                  val (v, inner) = SmtResource.term_binder_under under t
                  val (ordinary, operators) = symbols true inner
                in (remove v ordinary, remove v operators) end
              else (empty, empty))
          val dependencies = Vector.map (symbols false o #1) facts
          fun add symbol (i, index) =
            let
              val prior = Option.getOpt (Redblackmap.peek (index, symbol), [])
            in Redblackmap.insert (index, symbol, i :: prior) end
          val index = Vector.foldli (fn (i, (ordinary, _), index) =>
            HOLset.foldl (fn (symbol, ix) => add symbol (i, ix))
              index ordinary)
            (Redblackmap.mkDict order) dependencies
          fun push (ordinary, operators) pending =
            HOLset.foldl (op ::)
              (HOLset.foldl (op ::) pending operators) ordinary
          val selected = Array.array (Vector.length facts, false)
          val seen = ref empty
          fun reach [] = ()
            | reach (symbol :: rest) =
                if HOLset.member (!seen, symbol) then reach rest
                else
                  let
                    val () = seen := HOLset.add (!seen, symbol)
                    fun select (i, pending) =
                      if Array.sub (selected, i) then pending
                      else (Array.update (selected, i, true);
                            push (Vector.sub (dependencies, i)) pending)
                    val related = Option.getOpt
                      (Redblackmap.peek (index, symbol), [])
                  in reach (List.foldl select rest related) end
          val () = reach (push (symbols false conclusion) [])
          val used = Vector.foldri (fn (i, fact, keep) =>
            if Array.sub (selected, i) then fact :: keep else keep) [] facts
        in
          if List.null used orelse List.length used = Vector.length facts then
            NONE
          else
            let
              val focus = boolSyntax.list_mk_imp (List.map #1 used, conclusion)
              fun weaken theorem =
                let
                  val proof = List.foldl (fn ((_, prove), th) =>
                    SmtReplayTermBridge.match_mp th (prove ())) theorem used
                  val full = Thm.GENL binders (List.foldr
                    (fn (premise, th) => Thm.DISCH premise th) proof premises)
                in SmtReplayTermBridge.align_conclusion target full end
            in SOME (focus, weaken) end
        end
    end

  (* A proof from the order consequences is sufficient. A counterexample
     to that stronger goal does not decide the original order premises.
     On the full reduction, only try this proof when it adds an equality. *)
  fun prove_ordered_scalar require_equalities t =
    let
      val (premises, conclusion) = boolSyntax.strip_imp_only t
      val assumptions = List.map Thm.ASSUME premises
      val (equalities, remaining) = SmtArithProve.order_equalities assumptions
      fun close facts theorem =
        let
          val result = List.foldl (fn (fact, th) =>
            SmtReplayTermBridge.match_mp th fact) theorem facts
        in List.foldr (fn (p, th) => Thm.DISCH p th) result premises end
      fun imply facts =
        boolSyntax.list_mk_imp (List.map Thm.concl facts, conclusion)
      fun with_congruence () =
        let val facts = equalities @ remaining in
          case SmtCongruence.equality_prove (imply facts) of
            SmtCongruence.EqualityProof theorem => SOME (close facts theorem)
          | _ => NONE
        end
      (* Use the checked equalities as one-way rewrites first. This can
         make the scalar read arguments identical without generating
         congruence instances for every pair of the other applications. *)
      fun rewritten () =
        let
          val order = SmtSkeletonProve.new_semantic_order ()
          fun orient (th, rules) =
            Redblackmap.insert
              (rules, boolSyntax.rhs (Thm.concl th), Thm.SYM th)
          val rules = List.foldl orient (Redblackmap.mkDict order) equalities
          fun whole node =
            if Term.is_abs node then SOME NONE
            else Option.map (SOME o SmtReplayTermBridge.exact_left node)
                   (Redblackmap.peek (rules, node))
          fun reflexive node =
            if boolSyntax.is_eq node then
              let val (a, b) = boolSyntax.dest_eq node in
                if order (a, b) = EQUAL then
                  SOME (Drule.EQT_INTRO
                    (SmtReplayTermBridge.nodewise_equality a b))
                else NONE
              end
            else NONE
        in
          case SmtReplayCanon.rewrite_shared {whole = whole, node = reflexive}
                                            (imply remaining) of
            NONE => NONE
          | SOME eq =>
              let
                val proof = SmtArrayProve.propositional_prove
                  (boolSyntax.rhs (Thm.concl eq))
              in
                SOME (close remaining
                  (SmtReplayTermBridge.match_eq_mp (Thm.SYM eq) proof))
              end
        end handle Feedback.HOL_ERR _ => NONE
    in
      if List.null equalities then
        if require_equalities then NONE else with_congruence ()
      else
        case rewritten () of
          SOME theorem => SOME theorem
        | NONE => with_congruence ()
    end
    handle Feedback.HOL_ERR _ => NONE
         | Conv.UNCHANGED => NONE

  (* First-order search, which also instantiates quantified premises.  It
     reads a term as a tree, so shared subterms are named. *)
  fun first_order target =
    SmtResource.metis_rung (fn target =>
      let val (named, back) = SmtCongruence.name_shared target
      in back (metisLib.METIS_PROVE [] named) end) target

  (* The rungs of the theories in [theories] on each of [forms], a term with
     the way back from its theorem. *)
  fun deferred_rungs theories forms =
    List.concat (List.map (fn theory =>
        List.concat (List.map (fn (target, back) =>
            List.map (fn rung => fn budget => Option.map back (rung budget))
              (theory_rungs true target theory))
          forms))
      theories)

  val logic_rules = SmtSharedSimp.rules (simpLib.++
    (boolSimps.bool_ss, simpLib.rewrites
      [HolSmtTheory.xor_def, listTheory.ALL_DISTINCT, listTheory.MEM]))
  val xor_tm = Term.prim_mk_const {Thy = "HolSmt", Name = "xor"}

  fun normalize_logic target =
    if SmtResource.exists_dag (fn term =>
         Term.same_const xor_tm term orelse
         Term.same_const listSyntax.all_distinct_tm term) target then
      case SmtSharedSimp.normal_form logic_rules [] target of
        SOME theorem => theorem
      | NONE => raise Conv.UNCHANGED
    else raise Conv.UNCHANGED

  (* After every method declined [target]: once more on its normal form,
     which has the closed subterms evaluated.  Then the final methods on the
     normal form: the string searches, the [deferred] theories, the
     combination of theories, its case splits and first-order search.  String
     evaluation reads a canonical form and evaluates closed subterms itself,
     so it is not repeated if evaluation is all that the two forms differ
     in.  The ladder raises the error of its last rung. *)
  fun after_normalisation (string_search, string_retry) theories deferred
                          target =
    let
      val evaluate =
        Conv.THENC
          (SmtStringProve.ground_eval_conv,
           computeLib.CBV_CONV SmtFpProve.ground_eval_compset)
      val (evaluation, normalisation) =
        profile "normalise" (fn () =>
          let
            val evaluation =
              Conv.QCONV (SmtStringProve.evaluate_closed_conv evaluate) target
            val canon = Conv.QCONV
              (Conv.THENC (normalize_logic,
                           SmtReplayCanon.cpc_canon_conv))
              (boolSyntax.rhs (Thm.concl evaluation))
          in (evaluation, Thm.TRANS evaluation canon) end) ()
      val normalised = boolSyntax.rhs (Thm.concl normalisation)
      val changed =
        not (SmtReplayCanon.equality_operands_alpha_equal
               (Thm.concl normalisation))
      fun back theorem = Thm.EQ_MP (Thm.SYM normalisation) theorem
      val strings = List.exists (fn theory => theory = Strings) theories
      fun evaluate () =
        not (strings andalso
             Term.aconv
               (SmtStringProve.canonical_form
                  (boolSyntax.rhs (Thm.concl evaluation)))
               (SmtStringProve.canonical_form normalised))
      fun final () =
        let
          val search =
            if strings then
              [fn _ => SOME (profile "strings:search" string_search
                                     (normalised, back))]
            else []
          val forms =
            (target, Lib.I) :: (if changed then [(normalised, back)] else [])
          val arrays = List.exists (fn theory => theory = ArraysSets) theories
          fun nonarray theory = theory <> ArraysSets
          fun guarded build =
            Exn.Res (build ())
            handle error as Feedback.HOL_ERR detail =>
              if SmtResource.is_limit detail then raise error
              else Exn.Exn error
          val original = Susp.delay (fn () =>
            guarded (fn () =>
              (combination (fn _ => true) (theories @ deferred) normalised,
               Lib.I)))
          (* An opaque application can depend on its entire function
             argument. Supply those congruence laws before projection. *)
          fun opaque t = not (Option.isSome (theory_of_application t))
                         andalso takes_part theories t
          fun function_operand t =
            Term.is_comb t andalso
            Lib.can Type.dom_rng (Term.type_of (Term.rand t)) andalso opaque t
          fun has_function_operand t =
            SmtResource.exists_dag function_operand t
          val higher_order = arrays andalso has_function_operand normalised
          fun reduce with_congruence target =
            let
              val congruences =
                if with_congruence then
                  SmtCongruence.functional_instances opaque
                else (fn _ => [])
            in
              SOME (SmtArrayProve.reduce_with congruences target)
              handle Conv.UNCHANGED => NONE
            end
          val reduction = Susp.delay (fn () =>
            if arrays then reduce higher_order normalised else NONE)
          val methods = Susp.delay (fn () =>
            case Susp.force reduction of
              NONE => Susp.force original
            | SOME (target, undo) =>
                guarded (fn () =>
                  (combination nonarray
                     (List.filter nonarray (#1 (theories_of target))) target,
                   undo)))
          fun combine saved (_ : SmtResource.step_budget) =
            SOME (back (profile "combination" (fn () =>
              let val (method, undo) = Exn.release (Susp.force saved)
              in undo (#rounds method ()) end) ()))
          val reduced_counterexample = ref false
          fun unless_disproved prove budget =
            if !reduced_counterexample then
              raise ERR "array-reduction" "scalar observation counterexample"
            else prove budget
          fun disprove flag =
            (flag := true;
             raise ERR "array-reduction" "scalar observation counterexample")
          fun counterexample_at_point goal =
            case SmtArithProve.ordered_instance goal of
              NONE => false
            | SOME instance =>
                (case SmtCongruence.equality_prove instance of
                   SmtCongruence.EqualityCounterexample => true
                 | _ => false)
          fun prove_reduced flag goal =
            case SmtCongruence.equality_prove goal of
              SmtCongruence.OtherTheories =>
                (case prove_ordered_scalar true goal of
                   SOME theorem => theorem
                 | NONE =>
                     if counterexample_at_point goal then disprove flag
                     else SmtArrayProve.propositional_prove goal)
            | SmtCongruence.EqualityProof theorem => theorem
            | SmtCongruence.EqualityCounterexample => disprove flag
          val focus = Susp.delay (fn () => focused_implication normalised)
          fun prove_focus target =
            let
              fun prove_scalar t =
                case prove_ordered_scalar false t of
                  SOME theorem => theorem
                | NONE => raise ERR "focused-observations"
                            "focused scalar equality declined"
              val use_congruence =
                higher_order andalso has_function_operand target
            in
              case reduce use_congruence target of
                NONE => prove_scalar target
              | SOME (small, restore) => restore (prove_scalar small)
            end
          fun focused budget =
            SmtResource.budget_rung (fn () =>
              case Susp.force focus of
                NONE => raise ERR "focused-observations"
                          "no independent premises"
              | SOME (target, weaken) =>
                  back (weaken
                    (profile "focused-observations" prove_focus target)))
              budget
          fun reduced budget =
            case Susp.force reduction of
              NONE => raise ERR "array-reduction" "no array observations"
            | SOME (target, undo) =>
                SmtResource.budget_rung (fn () =>
                  back (undo (profile "array-reduction"
                    (prove_reduced reduced_counterexample) target)))
                  budget
          fun reduced_theory budget =
            case Susp.force reduction of
              NONE => raise ERR "array-reduction" "no array observations"
            | SOME (target, undo) =>
                SmtResource.budget_rung (fn () =>
                  let
                    val (closed, reopen) =
                      SmtCongruence.close_equalities closed_type target
                    val theories =
                      List.filter nonarray (#1 (theories_of closed))
                    val rungs = List.concat
                      (List.map (theory_rungs true closed) theories)
                    val theorem = SmtResource.budget_ladder
                      (SmtResource.budget_rung (fn () =>
                        skeleton theory_prove closed)) rungs
                  in back (undo (reopen theorem)) end) budget
          val stores = arrays andalso SmtArrayProve.has_update_comb normalised
          fun combined budget =
            if higher_order andalso not (Option.isSome (Susp.force reduction))
            then raise ERR "combination" "unchanged by array reduction"
            else combine methods budget
          fun split saved budget =
            Option.map back (profile "case-split" (fn () =>
              let val (method, undo) = Exn.release (Susp.force saved)
              in Option.map undo (#split method budget) end) ())
          val equations =
            if strings orelse List.exists (fn theory => theory = Sequences)
                                theories then
              let val rung = SmtSeqEquations.split_rung normalised in
                [fn budget => Option.map back
                  (profile "word-equations:split" rung budget)]
              end
            else []
          val retry = if strings then
                        [profile "strings:lemmas:retry" string_retry]
                      else []
          fun if_projected prove budget =
            case Susp.force reduction of
              SOME _ => prove budget
            | NONE => raise ERR "combination" "unchanged by array reduction"
          val last =
            (if arrays andalso not stores then
               [unless_disproved reduced_theory]
             else []) @
            [unless_disproved (split methods)] @
            (if higher_order then [if_projected (split original)] else []) @
            equations @ retry @
            [fn budget => Option.map back
              (profile "metis" (first_order normalised) budget)]
        in
          case search @ deferred_rungs deferred forms @
                 (if arrays then [focused] else []) @
                 (if higher_order then [combine original] else []) @
                 (if arrays then [reduced] else []) @
                 (if stores then [unless_disproved reduced_theory] else []) of
            [] => SmtResource.budget_ladder (unless_disproved combined) last
          | first :: rest => SmtResource.budget_ladder first
              (rest @ unless_disproved combined :: last)
        end
    in
      if not changed then final ()
      else
        back (ladder SmtArithProve.prove (evaluate ()) theories normalised)
        handle Feedback.HOL_ERR _ => final ()
    end

  (* A step whose conclusion states that one string occurs in another is
     most often a lemma about strings that the search's lemmas prove at once,
     so they are tried before every other method. *)
  fun occurrence_lemmas lemmas target =
    if SmtStringProve.states_occurrence target then
      SOME (profile "strings:lemmas" lemmas (target, Lib.I))
      handle Feedback.HOL_ERR _ => NONE
    else NONE

  (* General arithmetic reads a string atom as an arbitrary truth value.  A
     step with such atoms is a lemma about strings, so arithmetic is tried on
     it only after the string methods, the search among them. *)
  fun prove_closed target =
    let
      val (theories, string_atoms) = theories_of target
      val string_steps = Susp.delay SmtStringProve.step_searches
      fun lemmas t = #lemmas (Susp.force string_steps) t
      fun search t = #search (Susp.force string_steps) t
      fun retry budget = #retry (Susp.force string_steps) budget
      val (deferred, first) =
        List.partition
          (fn theory => string_atoms andalso theory = Arithmetic) theories
    in
      (case occurrence_lemmas lemmas target of
         SOME theorem => theorem
       | NONE =>
           ladder SmtArithProve.prove true first target
           handle Feedback.HOL_ERR _ =>
             after_normalisation (search, retry) first deferred target)
      handle Feedback.HOL_ERR failure =>
        raise ERR "prove"
          ("no method proved the step; theories: " ^
           String.concatWith ", " (List.map theory_name theories) ^
           "; last method: " ^ Feedback.message_of failure)
    end

  fun prove premises target =
    Drule.LIST_MP premises (prove_closed
      (boolSyntax.list_mk_imp (List.map Thm.concl premises, target)))

end
