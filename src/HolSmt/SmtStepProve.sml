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

  (* The theories that occur in [t], in the order their provers are tried,
     from one walk that visits each shared subterm once.  Datatypes, words
     and arithmetic are read off the types of the subterms; lists belong to
     the sequence prover, and [one] has no facts to use. *)
  fun theories_of t =
    let
      val floating_point = ref false
      val strings = ref false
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
          if in_value then ()
          else test sequences SmtSeqProve.is_sequence_head subterm;
          test bags SmtBagProve.is_bag_encoding_node subterm;
          test arrays SmtArrayProve.is_array_family_node subterm;
          if wordsSyntax.is_word_type ty then words := true
          else if ty = intSyntax.int_ty orelse ty = realSyntax.real_ty orelse
                  ty = numSyntax.num then arithmetic := true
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
            if not in_value andalso SmtSeqProve.is_smtstr_value subterm then
              values := subterm :: !values
            else
              List.app (walk in_value (under orelse Term.is_abs subterm))
                (SmtResource.term_children_under under subterm);
            SmtPointerTable.settle seen place subterm ())
      val () = walk false false t
      val () = List.app (fn value =>
        List.app (walk true false) (SmtResource.term_children value)) (!values)
    in
      List.mapPartial (fn (theory, found) =>
          if !found then SOME theory else NONE)
        [(FloatingPoint, floating_point), (Strings, strings),
         (Sequences, sequences), (Bags, bags), (ArraysSets, arrays),
         (Datatypes, datatypes), (Words, words), (Arithmetic, arithmetic)]
    end

  (* The methods of one theory for [t], as rungs of a budget ladder.  The
     string searches are not among them (see [prove_closed]). *)
  fun theory_rungs t theory =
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
          [named "strings:rewrite" (SmtStringProve.string_step_rewrite_rung t),
           named "strings:evaluation"
             (SmtStringProve.string_step_evaluation_rung SmtArithProve.prove
                t)]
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

  fun ladder theories t =
    SmtResource.budget_ladder
      (profile "propositional"
         (SmtResource.budget_rung (fn () => propositional t)))
      (profile "skeleton" (SmtResource.budget_rung (fn () => skeleton t)) ::
       List.concat (List.map (theory_rungs t) theories))

  (* After every method declined [target]: once more on its normal form,
     and there, last, the string searches. *)
  fun after_normalisation theories target failure =
    let
      val normalisation =
        profile "normalise"
          (Conv.QCONV SmtReplayCanon.cpc_canon_conv) target
      val normalised = boolSyntax.rhs (Thm.concl normalisation)
      fun again () =
        if SmtReplayCanon.equality_operands_alpha_equal
             (Thm.concl normalisation) then raise Feedback.HOL_ERR failure
        else ladder theories normalised
      val theorem =
        again ()
        handle Feedback.HOL_ERR failure =>
          if List.exists (fn theory => theory = Strings) theories then
            profile "strings:search" SmtStringProve.string_step_search
              normalised
          else raise Feedback.HOL_ERR failure
    in
      Thm.EQ_MP (Thm.SYM normalisation) theorem
    end

  fun prove_closed target =
    let val theories = theories_of target in
      (ladder theories target
       handle Feedback.HOL_ERR failure =>
         after_normalisation theories target failure)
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
