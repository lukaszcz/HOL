(* Checked extensional regular-language relations shared by proof formats.
   Source HOL equality on the regex syntax datatype remains intensional. *)

structure SmtRegLanProve =
struct
  val ERR = Feedback.mk_HOL_ERR "SmtRegLanProve"

  val reglan_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "reglan", Args = []}
  val equiv_tm = Term.prim_mk_const
    {Thy = "smtstring", Name = "reglan_equiv"}

  fun mk_equiv (left, right) =
    Term.list_mk_comb (equiv_tm, [left, right])

  fun dest_equiv proposition =
    case boolSyntax.strip_comb proposition of
      (head, [left, right]) =>
        if Term.same_const head equiv_tm then (left, right)
        else raise ERR "dest_equiv" "not regular-language equivalence"
    | _ => raise ERR "dest_equiv" "not regular-language equivalence"

  val is_equiv = Lib.can dest_equiv

  fun proof_equality (left, right) =
    if Type.compare (Term.type_of left, reglan_ty) = EQUAL then
      mk_equiv (left, right)
    else boolSyntax.mk_eq (left, right)

  fun specialize project law =
    let
      val generic = Drule.SPEC_ALL law
      val pattern = project (Thm.concl generic)
    in
      fn target =>
        Drule.INST_TY_TERM (Term.match_term pattern target) generic
    end

  val refl =
    let
      val theorem = Drule.SPEC_ALL smtstringTheory.reglan_equiv_refl
      val variable = #1 (dest_equiv (Thm.concl theorem))
    in fn regex => Thm.INST [{redex = variable, residue = regex}] theorem end

  fun apply law =
    let val instance = specialize (#1 o boolSyntax.dest_imp) law
    in fn premise => Thm.MP (instance (Thm.concl premise)) premise end

  val sym = apply smtstringTheory.reglan_equiv_sym

  val trans =
    let
      val law = Drule.SPEC_ALL smtstringTheory.reglan_equiv_trans
      val (first, second) = boolSyntax.dest_conj
        (#1 (boolSyntax.dest_imp (Thm.concl law)))
      val (a, b) = dest_equiv first
      val (_, c) = dest_equiv second
      fun bind redex residue = {redex = redex, residue = residue}
    in
      fn first => fn second =>
        let
          val (left, middle) = dest_equiv (Thm.concl first)
          val (other, right) = dest_equiv (Thm.concl second)
          val rule = Thm.INST [bind a left, bind b middle, bind c right] law
          val premises = Thm.CONJ first second
        in
          if Portable.pointer_eq (middle, other) then Thm.MP rule premises
          else SmtReplayTermBridge.match_mp rule premises
        end
    end

  val congruence_theorems =
    [smtstringTheory.reglan_eq_imp_equiv,
     smtstringTheory.reglan_equiv_refl,
     smtstringTheory.reglan_equiv_sym,
     smtstringTheory.reglan_equiv_trans,
     smtstringTheory.reglan_equiv_equiv_eq,
     smtstringTheory.reglan_concat_equiv,
     smtstringTheory.reglan_union_equiv,
     smtstringTheory.reglan_inter_equiv,
     smtstringTheory.reglan_diff_equiv,
     smtstringTheory.reglan_comp_equiv,
     smtstringTheory.reglan_star_equiv,
     smtstringTheory.reglan_plus_equiv,
     smtstringTheory.reglan_opt_equiv,
     smtstringTheory.reglan_power_equiv,
     smtstringTheory.reglan_loop_equiv,
     smtstringTheory.reglan_cond_equiv,
     smtstringTheory.smt_in_re_equiv_eq,
     smtstringTheory.smt_in_re_cong]

  fun metis facts target =
    SmtResource.with_metis_limit
      (HOLFlags.with_flags [(metisTools.metis_trace, 0)]
        (metisLib.METIS_PROVE facts)) target

  (* The compact boundary supplies the same laws in its injective local
     namespace, including variables absent from a law's consequence. *)
  fun instantiate_congruence schemas premises target =
    let
      fun exact proposition =
        case List.find (Term.aconv proposition o Thm.concl) premises of
          SOME theorem => theorem
        | NONE =>
            (case Lib.total boolSyntax.dest_conj proposition of
               SOME (left, right) => Thm.CONJ (exact left) (exact right)
             | NONE =>
                 case Lib.total dest_equiv proposition of
                   SOME (left, right) =>
                     if Term.aconv left right then refl left
                     else raise ERR "congruence" "missing operand relation"
                 | NONE =>
                     let val (left, right) = boolSyntax.dest_eq proposition in
                       Thm.ALPHA left right
                     end)
      fun instantiate schema =
        let
          val generic = Drule.SPEC_ALL schema
          val (_, consequence) = boolSyntax.strip_imp (Thm.concl generic)
          val instance = Drule.INST_TY_TERM
            (Term.match_term consequence target) generic
          val (antecedents, _) = boolSyntax.strip_imp (Thm.concl instance)
        in Drule.LIST_MP (List.map exact antecedents) instance end
    in
      Lib.tryfind instantiate schemas
    end

  fun congruence_with_theorems schemas premises target =
    SmtResource.or_else
      (fn () => instantiate_congruence schemas premises target)
      (fn () => metis (premises @ schemas) target)

  fun congruence premises target =
    congruence_with_theorems congruence_theorems premises target

  fun rewrite target =
    let val (left, right) = dest_equiv target in
      if Portable.pointer_eq (left, right) then refl left
      else SmtResource.or_else
        (fn () => SmtRegLanDecide.equiv_prove (left, right))
        (fn () => instantiate_congruence congruence_theorems [] target)
    end
end
