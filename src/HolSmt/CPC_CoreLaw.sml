(* Copyright (c) 2026 The HOL4 contributors. *)

structure CPC_CoreLaw :> CPC_CoreLaw =
struct
  open CPC_Proof

  val ERR = Feedback.mk_HOL_ERR "CPC_CoreLaw"

  val tangent_laws = Drule.CONJUNCTS cpcCoreTheory.arith_mult_tangent

  fun theorems XorElim1 = [cpcCoreTheory.xor_elim1]
    | theorems XorElim2 = [cpcCoreTheory.xor_elim2]
    | theorems NotXorElim1 = [cpcCoreTheory.not_xor_elim1]
    | theorems NotXorElim2 = [cpcCoreTheory.not_xor_elim2]
    | theorems ArraysReadOverWriteContra =
        [cpcCoreTheory.arrays_read_over_write_contra]
    | theorems SetsSingletonInj =
        [cpcCoreTheory.sets_singleton_inj]
    | theorems QuantMiniscopeIte =
        [cpcCoreTheory.quant_miniscope_ite]
    | theorems ArithMultTangent = tangent_laws

  fun argument_equation [tm] =
        if boolSyntax.is_eq tm then SOME tm else NONE
    | argument_equation _ = NONE

  fun prefer (SOME value) _ = SOME value
    | prefer NONE fallback = fallback

  fun attempt f =
    SOME (f ()) handle Feedback.HOL_ERR error =>
      if SmtResource.is_limit error then raise Feedback.HOL_ERR error
      else NONE

  fun first f [] = raise ERR "prove" "no core law matches the step"
    | first f (law :: rest) =
        case attempt (fn () => f law) of
          SOME result => result
        | NONE => first f rest

  fun exact NONE theorem = theorem
    | exact (SOME target) theorem =
        if Library.same_term target (Thm.concl theorem) then theorem
        else raise ERR "prove" "law conclusion differs from the target"

  (* Match the supplied premises and any target together so that shared
     schematic variables get a consistent instantiation. The remaining
     antecedents are side conditions. *)
  fun instance premises target schema =
    let
      val supplied = List.map Thm.concl premises
      fun add_target terms = case target of
          SOME tm => terms @ [tm]
        | NONE => terms
      fun pattern body =
        let val (conditions, conclusion) = boolSyntax.strip_imp_only body
            val inputs = List.take (conditions, List.length supplied)
              handle Subscript => raise ERR "instance" "too many premises"
        in boolSyntax.list_mk_conj
             (case target of SOME _ => inputs @ [conclusion] | NONE => inputs)
        end
      val matched =
        if List.null supplied andalso not (Option.isSome target) then schema
        else Drule.INST_TY_TERM
          (Term.match_term (pattern (Thm.concl schema))
            (boolSyntax.list_mk_conj (add_target supplied))) schema
      fun discharge theorem =
        if boolSyntax.is_imp_only (Thm.concl theorem) then
          let val condition = #1 (boolSyntax.dest_imp_only (Thm.concl theorem))
          in discharge (Thm.MP theorem (SmtStepProve.prove premises condition))
          end
        else exact target theorem
    in discharge (Drule.LIST_MP premises matched) end

  (* An equation that moves one binder can move a whole block by
     rewriting its innermost binder first and lifting the equality. *)
  fun binder_instance schema target =
    let
      val source = boolSyntax.lhs target
      val rewrite = Conv.HO_REWR_CONV schema
      fun lift [variable] = rewrite
        | lift (_ :: rest) = Conv.THENC (Conv.BINDER_CONV (lift rest), rewrite)
        | lift [] = raise ERR "instance" "expected a binder block"
    in exact (SOME target) (lift (#1 (boolSyntax.strip_forall source)) source)
    end

  val choose_branch = Conv.FIRST_CONV
    (List.map Conv.REWR_CONV
      (Drule.CONJUNCTS (Drule.SPEC_ALL boolTheory.COND_CLAUSES)))

  fun positional_instance premises args target schema =
    let
      val (variables, _) = boolSyntax.strip_forall (Thm.concl schema)
      val _ = List.length args = List.length variables orelse
        raise ERR "instance" "wrong number of positional arguments"
      val supplied = Library.law_specl (Library.specialised_law schema) args
      val theorem = if boolSyntax.is_cond (Thm.concl supplied)
        then Conv.CONV_RULE choose_branch supplied
        else supplied
    in
      exact target (instance premises NONE theorem)
    end

  fun specialized law premises args target =
    let
      fun apply schema =
        if boolSyntax.is_forall (Thm.concl schema) then
          positional_instance premises args target schema
        else
          case attempt (fn () => instance premises target schema) of
            SOME theorem => theorem
          | NONE =>
              (case (premises, target) of
                 ([], SOME tm) =>
                   if boolSyntax.is_forall (boolSyntax.lhs (Thm.concl schema))
                   then binder_instance schema tm
                   else raise ERR "instance" "no matching instance"
               | _ => raise ERR "instance" "no matching instance")
    in first apply (theorems law) end

  fun fallback premises NONE =
        raise ERR "prove" "no core law matches and no conclusion is available"
    | fallback premises (SOME target) = SmtStepProve.prove premises target

  fun prove law {premises, args, stated} =
    let val target = prefer stated (argument_equation args) in
      case attempt (fn () => specialized law premises args target) of
        SOME theorem => theorem
      | NONE => fallback premises target
    end

  fun prove_lazy law {premises, args, stated} =
    let val target = argument_equation args in
      case attempt (fn () => specialized law premises args target) of
        SOME theorem => theorem
      | NONE =>
          (case stated () of
             NONE => fallback premises target
           | SOME printed =>
               if Option.isSome target then fallback premises (SOME printed)
               else prove law {premises = premises, args = args,
                               stated = SOME printed})
    end
end
