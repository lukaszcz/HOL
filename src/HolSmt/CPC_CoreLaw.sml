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
    | theorems PairwiseCong =
        [cpcCoreTheory.pairwise_cong]
    | theorems DistinctTrue =
        [cpcCoreTheory.distinct_true]
    | theorems DistinctCardConflict =
        [cpcCoreTheory.distinct_card_conflict]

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

  fun sized_set theorem = boolSyntax.lhand (Thm.concl theorem)

  (* A constructor's range is a singleton or an injective image of the
     product of its field types. The ranges form a disjoint cover. *)
  fun datatype_size size ty =
    let
      val constructors = SmtDatatypeProve.constructors_of ty
      val constructor_laws =
        List.mapPartial (fn rule => Lib.total rule ty)
          [TypeBase.one_one_of, TypeBase.distinct_of]
      val tuple_laws =
        [pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD,
         pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ]
      val membership_laws =
        [pred_setTheory.IN_UNIV, pred_setTheory.IN_IMAGE,
         pred_setTheory.IN_UNION, pred_setTheory.IN_SING]
      val simplify = bossLib.SIMP_TAC (bossLib.srw_ss())
      fun pieces 1 tuple = [tuple]
        | pieces count tuple =
            pairSyntax.mk_fst tuple ::
            pieces (count - 1) (pairSyntax.mk_snd tuple)
      fun range constructor =
        case #1 (boolSyntax.strip_fun (Term.type_of constructor)) of
          [] => Drule.ISPEC constructor cpcCoreTheory.singleton_size
        | fields =>
            let
              val domain = pairSyntax.list_mk_prod fields
              val domain_size = size domain
              val tuple = Term.genvar domain
              val encode = Term.mk_abs (tuple, Term.list_mk_comb
                (constructor, pieces (List.length fields) tuple))
              val count = Term.rand (Thm.concl domain_size)
              val schema = Drule.ISPECL [encode, sized_set domain_size, count]
                pred_setTheory.HAS_SIZE_IMAGE_INJ
              val (injectivity, _) = boolSyntax.dest_conj
                (#1 (boolSyntax.dest_imp (Thm.concl schema)))
              val injective = Tactical.TAC_PROOF (([], injectivity),
                simplify (constructor_laws @ tuple_laws @ membership_laws))
            in Thm.MP schema (Thm.CONJ injective domain_size) end
      fun add (left, right) =
        let
          val goal = pred_setSyntax.mk_disjoint
            (sized_set left, sized_set right)
          val disjoint = Tactical.TAC_PROOF (([], goal),
            simplify (pred_setTheory.IN_DISJOINT ::
              constructor_laws @ tuple_laws @ membership_laws))
        in
          Drule.MATCH_MP pred_setTheory.HAS_SIZE_UNION
            (Thm.CONJ left (Thm.CONJ right disjoint))
        end
      val union =
        case List.map range constructors of
          first :: rest => List.foldl add first rest
        | [] => raise ERR "cardinality" "type has no datatype constructors"
      val variable = Term.genvar ty
      val cases = Drule.ISPEC variable (TypeBase.nchotomy_of ty)
      val cover = Tactical.TAC_PROOF
        (([], boolSyntax.mk_eq (pred_setSyntax.mk_univ ty, sized_set union)),
         Tactical.THEN
           (bossLib.SIMP_TAC boolSimps.bool_ss
              [pred_setTheory.EXTENSION, pred_setTheory.IN_UNIV],
            Tactical.THEN
              (Tactic.X_GEN_TAC variable,
               Tactical.THEN (Tactic.FULL_STRUCT_CASES_TAC cases,
                 simplify (constructor_laws @ tuple_laws @ membership_laws)))))
    in
      Conv.CONV_RULE (Conv.LAND_CONV (Conv.REWR_CONV (Thm.SYM cover))) union
    end

  (* Keep size arithmetic symbolic until the comparison with the list
     length. Reuse proofs for repeated field and component types. *)
  fun finite_type_size root =
    let
      val cache = ref (Redblackmap.mkDict Type.compare)
      fun size ancestors ty =
        case Redblackmap.peek (!cache, ty) of
          SOME theorem => theorem
        | NONE =>
            let
              val _ = if List.exists (fn seen => seen = ty) ancestors
                then raise ERR "cardinality" "recursive datatype"
                else ()
              val descend = size (ty :: ancestors)
              fun binary rule first second =
                Drule.MATCH_MP rule
                  (Thm.CONJ (descend first) (descend second))
              val theorem =
                if ty = Type.bool then cardinalityCoreTheory.HAS_SIZE_BOOL
                else if Library.finite_element_type ty then
                  let
                    val index = wordsSyntax.dest_word_type ty
                    val width = fcpLib.index_to_num index
                  in
                    Rewrite.PURE_REWRITE_RULE [fcpLib.DIMINDEX width]
                      (Drule.MATCH_MP cpcCoreTheory.univ_word_size
                        (fcpLib.FINITE width))
                  end
                else
                  case Type.dest_thy_type ty of
                    {Thy = "min", Tyop = "fun", Args = [a, b]} =>
                      binary cpcCoreTheory.univ_function_size a b
                  | {Thy = "pair", Tyop = "prod", Args = [a, b]} =>
                      binary cpcCoreTheory.univ_product_size a b
                  | _ => datatype_size descend ty
            in
              cache := Redblackmap.insert (!cache, ty, theorem);
              theorem
            end
    in size [] root end

  (* The side condition only needs a numeral below the length of the
     list. Saturate all arithmetic at that length before asking HOL to
     compute the exact comparison. Bounded squaring never multiplies two
     operands larger than the length. *)
  fun size_below limit expression =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      fun cap n = if Arbnum.< (n, limit) then n else limit
      fun add (left, right) = cap (Arbnum.+ (left, right))
      fun multiply (left, right) = cap (Arbnum.* (left, right))
      fun power base exponent =
        if exponent = Arbnum.zero then cap Arbnum.one
        else if base = Arbnum.zero orelse base = Arbnum.one then base
        else
          let
            fun square base exponent result =
              if exponent = Arbnum.zero orelse result = limit then result
              else
                let
                  val (next, bit) = Arbnum.divmod (exponent, Arbnum.two)
                  val result = if bit = Arbnum.zero then result
                    else multiply (base, result)
                in square (multiply (base, base)) next result end
          in square base exponent Arbnum.one end
      fun count tm = SmtPointerTable.memo seen tm (fn () =>
        if numSyntax.is_numeral tm then cap (numSyntax.dest_numeral tm)
        else if numSyntax.is_plus tm then binary add numSyntax.dest_plus tm
        else if numSyntax.is_mult tm then binary multiply numSyntax.dest_mult tm
        else binary (Lib.uncurry power) numSyntax.dest_exp tm)
      and binary operation dest tm =
        let val (left, right) = dest tm
        in operation (count left, count right) end
    in
      Arbnum.< (Arbnum.one, limit) andalso Arbnum.< (count expression, limit)
    end

  exception ImpossibleCardinality

  fun cardinality_condition premises condition =
    let
      val (finite, short) = boolSyntax.dest_conj condition
      val universe = pred_setSyntax.dest_finite finite
      val (cardinality, len) = numSyntax.dest_less short
      val counted = pred_setSyntax.dest_card cardinality
      val _ = pred_setSyntax.is_univ universe andalso
        Library.same_term universe counted orelse
        raise ERR "cardinality" "expected the size of a finite universe"
      val ty = pred_setSyntax.dest_set_type (Term.type_of universe)
      val facts = Rewrite.PURE_REWRITE_RULE [pred_setTheory.HAS_SIZE]
        (finite_type_size ty)
      val card = Thm.CONJUNCT2 facts
      val length = listLib.LENGTH_CONV len
      val limit = numSyntax.dest_numeral (boolSyntax.rhs (Thm.concl length))
      val _ = size_below limit (boolSyntax.rhs (Thm.concl card)) orelse
        raise ImpossibleCardinality
      val comparison = Thm.MK_COMB
        (Thm.AP_TERM numSyntax.less_tm card, length)
      val reduced = Conv.CONV_RULE (Conv.RAND_CONV (Conv.THENC
        (Rewrite.PURE_REWRITE_CONV
           [arithmeticTheory.EXP_0, arithmeticTheory.EXP_1,
            arithmeticTheory.MULT_0, arithmeticTheory.MULT_LEFT_1,
            arithmeticTheory.MULT_RIGHT_1, arithmeticTheory.ADD_0],
         reduceLib.REDUCE_CONV))) comparison
      val proved = SmtStepProve.prove premises
        (boolSyntax.rhs (Thm.concl reduced))
    in Thm.CONJ (Thm.CONJUNCT1 facts)
      (Thm.EQ_MP (Thm.SYM reduced) proved)
    end

  fun side_condition premises condition =
    (case attempt (fn () => cardinality_condition premises condition) of
       SOME proof => proof
     | NONE => SmtStepProve.prove premises condition)
    handle ImpossibleCardinality =>
      raise ERR "cardinality" "the list cannot exceed the universe"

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
          in discharge (Thm.MP theorem (side_condition premises condition))
          end
        else exact target theorem
    in discharge (Drule.LIST_MP premises matched) end

  (* Move the innermost binder first. Only the small branch templates
     reach higher-order matching and the kernel's binder conversions. *)
  fun binder_instance schema target =
    let
      val source = boolSyntax.lhs target
      fun open_block tm =
        if boolSyntax.is_forall tm then
          let
            val {variables, body, ...} = CPC_ProofParser.binder_view tm
            val (inner, leaf) = open_block body
          in (variables @ inner, leaf) end
        else ([], tm)
      val (variables, body) = open_block source
      val (guard, yes, no) = boolSyntax.dest_cond body
      val packed = CPC_ProofParser.contains_compact target
      val abstract = if packed then CPC_ProofParser.abstract_binder_data
        else CPC_ProofParser.abstract_binder_parts
      val (parts, restore) = abstract variables [guard, yes, no]
      val compact = boolSyntax.mk_cond (Lib.triple_of_list parts)
      val named = List.map (Term.genvar o Term.type_of) variables
      (* The last binder of one name owns its occurrences in the body. *)
      val renames = ListPair.foldlEq (fn (old, fresh, map) =>
        Redblackmap.insert (map, old, fresh))
        (Redblackmap.mkDict Term.var_compare) (variables, named)
      val sigma = List.map (fn (old, fresh) => {redex = old, residue = fresh})
        (Redblackmap.listItems renames)
      val template = boolSyntax.list_mk_forall (named, Term.subst sigma compact)
      val rewrite = Conv.HO_REWR_CONV schema
      fun lift [_] = rewrite
        | lift (_ :: rest) = Conv.THENC (Conv.BINDER_CONV (lift rest), rewrite)
        | lift [] = raise ERR "instance" "expected a binder block"
      val projected = lift named template
    in
      if packed then
        (CPC_ProofParser.align_projected_binders restore projected target
         handle Feedback.HOL_ERR _ =>
           let val theorem = CPC_ProofParser.restore_binder_views restore projected
           in Thm.EQ_MP (CPC_ProofParser.align_cpc_binders
             (Thm.concl theorem) target) theorem end)
      else
        let val theorem = Thm.INST restore projected
        in Thm.EQ_MP (Thm.ALPHA (Thm.concl theorem) target) theorem end
    end

  val choose_branch = Conv.FIRST_CONV
    (List.map Conv.REWR_CONV
      (Drule.CONJUNCTS (Drule.SPEC_ALL boolTheory.COND_CLAUSES)))

  fun positional_instance premises args target schema =
    let
      val (formals, theorem) = Library.specialised_law schema
      val _ = List.length args = List.length formals orelse
        raise ERR "instance" "wrong number of positional arguments"
      val supplied = Library.law_specl (formals, theorem) args
      val theorem = if boolSyntax.is_cond (Thm.concl supplied)
        then Conv.CONV_RULE choose_branch supplied
        else supplied
    in
      exact target (instance premises NONE theorem)
    end

  (* For term-only callers the operand positions are explicit in a curried
     application, or in the literal list to which ALL_DISTINCT applies. *)
  fun pairwise_cong premises [source] =
        let
          fun rewrite operand theorem =
            SmtSkeletonProve.anchor_left operand theorem
          fun paired operands =
            ListPair.mapEq (Lib.uncurry rewrite) (operands, premises)
            handle ListPair.UnequalLengths =>
              raise ERR "pairwise_cong" "one premise is required per operand"
        in
          if listSyntax.is_all_distinct source then
            let
              val list = listSyntax.dest_all_distinct source
              val (elements, _) = listSyntax.dest_list list
              fun build [] tail = Thm.REFL tail
                | build (theorem :: rest) term =
                    let
                      val (_, tail) = listSyntax.dest_cons term
                      val cons = Term.rator (Term.rator term)
                    in
                      Thm.MK_COMB (Thm.AP_TERM cons theorem,
                        build rest tail)
                    end
            in Thm.AP_TERM (Term.rator source)
                 (build (paired elements) list)
            end
          else
            let val (operator, operands) = boolSyntax.strip_comb source in
              List.foldl (fn (argument, theorem) =>
                Thm.MK_COMB (theorem, argument)) (Thm.REFL operator)
                (paired operands)
            end
        end
    | pairwise_cong _ _ =
        raise ERR "pairwise_cong" "expected an application argument"

  fun distinct_true distinct_value premises target =
    let
      val (distinct, truth) = boolSyntax.dest_eq target
      val _ = Library.same_term truth boolSyntax.T orelse
        raise ERR "distinct_true" "expected an equality to true"
      val expansion = Library.all_distinct_unfolded
        (listSyntax.dest_all_distinct distinct)
      fun prove_pairs tm =
        if boolSyntax.is_conj tm then
          let val (left, right) = boolSyntax.dest_conj tm
          in Thm.CONJ (prove_pairs left) (prove_pairs right) end
        else
          case attempt (fn () =>
              Drule.EQT_ELIM (SmtReplayCanon.ground_reduce_conv tm)) of
            SOME theorem => theorem
          | NONE =>
              (case attempt (fn () => distinct_value tm) of
                 SOME theorem => theorem
               | NONE => SmtStepProve.prove premises tm)
      val proved = Thm.EQ_MP (Thm.SYM expansion)
        (prove_pairs (boolSyntax.rhs (Thm.concl expansion)))
    in Drule.MATCH_MP cpcCoreTheory.distinct_true proved end

  datatype method = Schematic of Thm.thm list | Congruence | Distinct

  fun method PairwiseCong = Congruence
    | method DistinctTrue = Distinct
    | method law = Schematic (theorems law)

  fun specialized {congruence, distinct_value} method premises args target =
    case method of
      Congruence => exact target (congruence ())
    | Distinct =>
        (case target of
           SOME tm => exact target (distinct_true distinct_value premises tm)
         | NONE => raise ERR "instance" "expected a distinctness equation")
    | Schematic laws =>
    let
      fun apply schema =
        if boolSyntax.is_forall (Thm.concl schema) then
          positional_instance premises args target schema
        else if List.null premises andalso not (Option.isSome target) then
          raise ERR "instance" "no inputs to instantiate the law"
        else
          case (premises, target,
                Lib.total (boolSyntax.lhs o Thm.concl) schema) of
            ([], SOME tm, SOME lhs) =>
              if Lib.can (boolSyntax.dest_cond o #2 o boolSyntax.dest_forall)
                   lhs then binder_instance schema tm
              else instance premises target schema
          | _ => instance premises target schema
    in first apply laws end

  fun argument_equation Congruence _ = NONE
    | argument_equation _ [tm] =
        if boolSyntax.is_eq tm then SOME tm else NONE
    | argument_equation _ _ = NONE

  fun fallback _ NONE =
        raise ERR "prove" "no core law matches and no conclusion is available"
    | fallback premises (SOME target) =
        Profile.profile_with_exn_name "CPC(step:general)"
          (SmtStepProve.prove premises) target

  fun prove_target services method premises args target =
    case attempt (fn () => specialized services method premises args target) of
      SOME theorem => theorem
    | NONE => fallback premises target

  fun prove law {premises, args, stated} =
    let
      val method = method law
      val target = case stated of
          SOME _ => stated
        | NONE => argument_equation method args
      val services =
        {congruence = fn () => pairwise_cong premises args,
         distinct_value = SmtDatatypeProve.datatype_prove_with_admission
           (SmtDatatypeProve.default_admission ())}
    in prove_target services method premises args target end

  fun prove_lazy law {premises, args, stated, congruence, distinct_value} =
    let
      val services = {congruence = congruence, distinct_value = distinct_value}
      val method = method law
      val target = argument_equation method args
    in
      case attempt (fn () => specialized services method premises args target) of
        SOME theorem => theorem
      | NONE =>
          case stated () of
            NONE => fallback premises target
          | printed =>
              (case (method, target) of
                 (Congruence, _) => fallback premises printed
               | (_, SOME _) => fallback premises printed
               | _ => prove_target services method premises args printed)
    end
end
