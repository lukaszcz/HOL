(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtStepProve :> SmtStepProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtStepProve"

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

  (* The theories that occur in [t], in the order their provers are tried.
     Datatypes, words and arithmetic are read off the types of the
     subterms; lists belong to the sequence prover, and [one] has no
     facts to use. *)
  fun theories_of t =
    let
      val datatypes = ref false
      val words = ref false
      val arithmetic = ref false
      fun note subterm =
        let val ty = Term.type_of subterm in
          if wordsSyntax.is_word_type ty then words := true
          else if ty = intSyntax.int_ty orelse ty = realSyntax.real_ty orelse
                  ty = numSyntax.num then arithmetic := true
          else if SmtDatatypeProve.datatype_owned_type ty andalso
                  not (listSyntax.is_list_type ty) andalso
                  ty <> oneSyntax.one_ty then datatypes := true
          else ();
          false
        end
      val _ = Library.exists_shared_subterm note t
    in
      List.mapPartial (fn (theory, occurs) =>
          if occurs () then SOME theory else NONE)
        [(FloatingPoint, fn () => SmtFpProve.has_fp_theory_term t),
         (Strings, fn () => SmtStringProve.has_string_theory_term t),
         (Sequences, fn () => SmtSeqProve.has_seq_type t),
         (Bags, fn () => SmtBagProve.has_bag_encoding t),
         (ArraysSets, fn () => SmtArrayProve.has_array_family t),
         (Datatypes, fn () => !datatypes),
         (Words, fn () => !words),
         (Arithmetic, fn () => !arithmetic)]
    end

  (* The methods of one theory for [t], as rungs of a budget ladder. *)
  fun theory_rungs t theory =
    let
      fun rung prove = SmtResource.budget_rung (fn () => prove t)
      val admission = SmtDatatypeProve.default_admission
    in
      case theory of
        FloatingPoint =>
          [rung (SmtFpProve.fp_prove_with_decompositions_and_arith
             SmtArithProve.prove [])]
      | Strings =>
          [SmtStringProve.string_rewrite_rung t,
           rung (SmtStringProve.string_prove SmtArithProve.prove)]
      | Sequences =>
          [fn budget => SmtSeqProve.seq_rung (admission ()) budget t]
      | Bags => [SmtBagProve.bag_rung (admission ()) SmtArithProve.prove t]
      | ArraysSets => [SmtArrayProve.array_rung t]
      | Datatypes =>
          [rung (SmtDatatypeProve.datatype_prove_without_metis_with_admission
             (admission ()))]
      | Words => [rung SmtWordProve.prove]
      | Arithmetic => [rung SmtArithProve.prove]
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

  fun ladder t =
    SmtResource.budget_ladder
      (SmtResource.budget_rung (fn () => propositional t))
      (SmtResource.budget_rung (fn () => skeleton t) ::
       List.concat (List.map (theory_rungs t) (theories_of t)))

  fun ladder_after_normalisation target failure =
    let
      val normalisation = Conv.QCONV SmtReplayCanon.cpc_canon_conv target
      val normalised = boolSyntax.rhs (Thm.concl normalisation)
    in
      if Term.aconv target normalised then raise Feedback.HOL_ERR failure
      else Thm.EQ_MP (Thm.SYM normalisation) (ladder normalised)
    end

  fun prove_closed target =
    (ladder target
     handle Feedback.HOL_ERR failure =>
       ladder_after_normalisation target failure)
    handle Feedback.HOL_ERR failure =>
      raise ERR "prove"
        ("no method proved the step; theories: " ^
         String.concatWith ", " (List.map theory_name (theories_of target)) ^
         "; last method: " ^ Feedback.message_of failure)

  fun prove premises target =
    Drule.LIST_MP premises (prove_closed
      (boolSyntax.list_mk_imp (List.map Thm.concl premises, target)))

end
