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

  (* The theories that occur in [t], in the order their provers are tried,
     and whether a string atom occurs, from one walk that visits each shared
     subterm once.  Datatypes, words and arithmetic are read off the types of
     the subterms; lists belong to the sequence prover, and [one] has no
     facts to use.  A word literal is not opened, and a numeral that is an
     argument of a word operation or of an index into a word is passed
     over: these numbers are no arithmetic. *)
  fun index_numeral tm =
    Term.is_comb tm andalso numSyntax.is_numeral (Term.rand tm) andalso
    let val head = #1 (boolSyntax.strip_comb tm) in
      Term.is_const head andalso
      Lib.mem (#Thy (Term.dest_thy_const head)) ["words", "fcp"]
    end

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
          if wordsSyntax.is_word_type ty then words := true
          else if Library.is_number_type ty then arithmetic := true
          else if SmtDatatypeProve.datatype_owned_type ty andalso
                  not (listSyntax.is_list_type ty) andalso
                  ty <> oneSyntax.one_ty then datatypes := true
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

  fun propositional t =
    let
      fun counterexample () =
        raise ERR "propositional"
          "the propositional abstraction has a counterexample"
    in
      SmtSkeletonProve.propositional_prove t
      handle HolSatLib.SAT_cex _ => counterexample ()
           | HolSatLib.SAT_satisfiable _ => counterexample ()
    end

  fun skeleton t =
    #theorem (SmtSkeletonDispatch.prove
      (SmtSkeletonDispatch.new_context SmtArithProve.prove) t)

  fun ladder evaluate theories t =
    SmtResource.budget_ladder
      (profile "propositional"
         (SmtResource.budget_rung (fn () => propositional t)))
      (profile "skeleton" (SmtResource.budget_rung (fn () => skeleton t)) ::
       List.concat (List.map (theory_rungs evaluate t) theories))

  (* After every other method declined [target] and its normal form: the
     [deferred] theories on both, or [failure] if there are none. *)
  fun deferred_ladder theories forms failure =
    case List.concat (List.map (fn theory =>
             List.concat (List.map (fn (target, back) =>
                 List.map (fn rung => fn budget =>
                     Option.map back (rung budget))
                   (theory_rungs true target theory))
               forms))
           theories) of
      [] => raise Feedback.HOL_ERR failure
    | first :: rest => SmtResource.budget_ladder first rest

  (* After every method declined [target]: once more on its normal form,
     which has the closed subterms evaluated, and there the string searches.
     String evaluation reads a canonical form and evaluates closed subterms
     itself, so it is not repeated if evaluation is all that the two differ
     in.  The [deferred] theories come last. *)
  fun after_normalisation theories deferred target failure =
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
            val canon = Conv.QCONV SmtReplayCanon.cpc_canon_conv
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
      fun again () =
        if changed then ladder (evaluate ()) theories normalised
        else raise Feedback.HOL_ERR failure
    in
      back
        (again ()
         handle Feedback.HOL_ERR failure =>
           if strings then
             profile "strings:search" SmtStringProve.string_step_search
               normalised
           else raise Feedback.HOL_ERR failure)
      handle Feedback.HOL_ERR failure =>
        deferred_ladder deferred
          ((target, Lib.I) ::
           (if changed then [(normalised, back)] else []))
          failure
    end

  (* General arithmetic reads a string atom as an arbitrary truth value.  A
     step with such atoms is a lemma about strings, so arithmetic is tried on
     it only after the string methods, the search among them. *)
  fun prove_closed target =
    let
      val (theories, string_atoms) = theories_of target
      val (deferred, first) =
        List.partition
          (fn theory => string_atoms andalso theory = Arithmetic) theories
    in
      (ladder true first target
       handle Feedback.HOL_ERR failure =>
         after_normalisation first deferred target failure)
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
