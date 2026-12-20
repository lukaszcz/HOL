(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtLib_ResidualNum :> SmtLib_ResidualNum =
struct
  open Conv

  val image_rules =
    let
      fun index th =
        let
          val lhs =
            boolSyntax.lhs (#2 (boolSyntax.strip_forall (Thm.concl th)))
          val (head, _) = boolSyntax.strip_comb (intSyntax.dest_injected lhs)
        in (head, REWR_CONV th) end
    in List.map index SmtLib_NumericStock.residual_image_rewrites end

  fun image_rule tm =
    if Term.is_comb tm andalso Term.is_comb (Term.rator tm) then
      let val head = Term.rator (Term.rator tm)
      in
        Option.map #2 (List.find (fn (op_tm, _) =>
          Library.same_const op_tm head) image_rules)
      end
    else NONE

  fun descend conv tm =
    if Term.is_comb tm then COMB_CONV conv tm
    else if Term.is_abs tm then ABS_CONV conv tm
    else raise UNCHANGED

  fun new_memo () =
    SmtPointerTable.new
      {hint = SmtReplayImport.pointer_code 4, initial = 31, plateau = 4093}

  fun for_goal preserve_bound_arith opaque roots =
    let
      fun arguments pick tm =
        if Term.is_comb tm then
          let val application as (_, args) = boolSyntax.strip_comb tm
          in
            if List.exists pick args andalso opaque application then
              SOME application
            else NONE
          end
        else NONE
      fun supported tm = Option.isSome (image_rule tm)
      fun image_arg tm = supported tm orelse numSyntax.is_numeral tm
      fun num_cond tm =
        boolSyntax.is_cond tm andalso
        Type.compare (Term.type_of tm, numSyntax.num) = EQUAL
      fun needs_conversion tm = image_arg tm orelse num_cond tm

      fun in_value_branch memo test tm =
        SmtPointerTable.memo memo tm (fn () =>
          if num_cond tm then
            let val (_, yes, no) = boolSyntax.dest_cond tm
            in in_value_branch memo test yes orelse
               in_value_branch memo test no end
          else test tm)

      val has_arithmetic = in_value_branch (new_memo ()) supported
      val active = List.exists (Library.exists_shared_subterm
        (Option.isSome o arguments has_arithmetic)) roots

      (* cvc5 can lose an instantiation trigger when arithmetic takes the
         place of an opaque operator applied to a bound variable. *)
      fun has_bound_arithmetic bound terms =
        let
          val seen = new_memo ()
          fun bound_arithmetic arg =
            supported arg andalso
            let val free = Term.FVL [arg] Term.empty_tmset
            in List.exists (fn v => HOLset.member (free, v)) bound end
          val depends = in_value_branch (new_memo ()) bound_arithmetic

          fun visit tm =
            SmtPointerTable.mark seen tm andalso
            (if Term.is_abs tm then
               let val (v, body) = Term.dest_abs tm
               in has_bound_arithmetic (v :: bound) [body] end
             else Term.is_comb tm andalso
               ((not (null bound) andalso
                 Option.isSome (arguments depends tm)) orelse
                visit (Term.rator tm) orelse visit (Term.rand tm)))
        in List.exists visit terms end
    in
      if not active orelse
         (preserve_bound_arith andalso has_bound_arithmetic [] roots) then
        NONE
      else
        let
          val image_memo = new_memo ()
          val cond_memo = new_memo ()
          val conversion_memo = new_memo ()
          val num_image =
            Conv.THENC (REWR_CONV integerTheory.Num_EQ_ABS,
                        REWR_CONV integerTheory.INT_ABS)

          fun image tm = SmtPointerTable.memo image_memo tm (fn () =>
            let val cast = intSyntax.mk_injected tm in
              case image_rule tm of
                SOME rule => Conv.THENC (rule, lower_casts) cast
              | NONE =>
                  if intSyntax.is_Num tm then num_image cast
                  else Thm.REFL cast
            end)
          (* Visit just the image equation's right side. At a cast, process
             the operand by its original syntax and stop this traversal. *)
          and lower_casts tm =
            if intSyntax.is_injected tm then image (intSyntax.dest_injected tm)
            else descend lower_casts tm

          fun normalize_arg tm =
            if image_arg tm then
              Thm.TRANS (Thm.SYM (Thm.SPEC tm integerTheory.NUM_OF_INT))
                (Thm.AP_TERM intSyntax.Num_tm (image tm))
            else if num_cond tm then
              SmtPointerTable.memo cond_memo tm
                (fn () => BINOP_CONV normalize_arg tm)
            else Thm.REFL tm

          fun normalize_args tm =
            case arguments needs_conversion tm of
              NONE => raise UNCHANGED
            | SOME (head, args) =>
                List.foldl
                  (fn (arg, eq) => Thm.MK_COMB (eq, normalize_arg arg))
                  (Thm.REFL head) args

          fun convert tm =
            case SmtPointerTable.memo conversion_memo tm (fn () =>
                SOME (Conv.THENC (descend convert, normalize_args) tm)
                handle UNCHANGED => NONE) of
              SOME th => th
            | NONE => raise UNCHANGED
        in SOME convert end
    end
end
