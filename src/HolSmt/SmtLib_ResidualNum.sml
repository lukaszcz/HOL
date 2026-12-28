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

  val square = numSyntax.mk_numeral (Arbnum.fromInt 2)
  val cube = numSyntax.mk_numeral (Arbnum.fromInt 3)
  val power_image = REWR_CONV (GSYM integerTheory.INT_EXP)
  val square_image = Conv.THENC (power_image, REWR_CONV HolSmtTheory.INT_EXP_2)
  val cube_image = Conv.THENC (power_image, REWR_CONV HolSmtTheory.INT_EXP_3)
  val conditional_image = REWR_CONV int_arithTheory.INT_NUM_COND

  fun image_rule tm =
    if numSyntax.is_exp tm then
      let val (_, exponent) = numSyntax.dest_exp tm in
        if Term.aconv exponent square then SOME square_image
        else if Term.aconv exponent cube then SOME cube_image
        else NONE
      end
    else if Term.is_comb tm andalso Term.is_comb (Term.rator tm) then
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

  fun num_cond tm =
    boolSyntax.is_cond tm andalso
    Type.compare (Term.type_of tm, numSyntax.num) = EQUAL

  val num_image =
    Conv.THENC (REWR_CONV integerTheory.Num_EQ_ABS,
                REWR_CONV integerTheory.INT_ABS)

  fun cast_value_facts record_selector (asms, concl) =
    let
      val seen = new_memo ()
      val variables = ref Term.empty_tmset
      fun keep v = variables := HOLset.add (!variables, v)

      fun add_value tm =
        case Lib.total intSyntax.dest_Num tm of
          SOME v => if Term.is_var v then keep v else ()
        | NONE => ()

      fun add_field tm =
        if num_cond tm then
          let val (_, yes, no) = boolSyntax.dest_cond tm
          in add_value yes; add_value no end
        else add_value tm

      (* Only the use of the LET variable is inspected under a binder.
         Its value is outside the abstraction. *)
      fun add_let tm =
        let val (abstraction, value) = boolSyntax.dest_let tm in
          case (Lib.total Term.dest_abs abstraction,
                Lib.total intSyntax.dest_Num value) of
            (SOME (v, body), SOME i) =>
              if Term.is_var i andalso
                 SmtResource.contains_with_pruning Term.is_abs
                   (Term.aconv (intSyntax.mk_injected v)) body
              then keep i else ()
          | _ => ()
        end

      fun index_constructor scrutinee value index =
        let val (head, args) = boolSyntax.strip_comb value in
          if Term.is_const head andalso TypeBase.is_constructor head andalso
             TypeBase.is_record_type (Term.type_of value)
          then
            let val previous = Option.getOpt
                  (Redblackmap.peek (index, scrutinee), [])
            in Redblackmap.insert (index, scrutinee, (head, args) :: previous)
            end
          else index
        end

      fun index_equality (premise, index) =
        if boolSyntax.is_eq premise then
          let val (left, right) = boolSyntax.dest_eq premise in
            index_constructor left right (index_constructor right left index)
          end
        else index

      val constructors = Susp.delay (fn () =>
        List.foldl index_equality (Redblackmap.mkDict Term.compare) asms)

      fun add_projection operand =
        case record_selector operand of
          SOME {constructor, selector_index, scrutinee} =>
            let
              fun add (head, args) =
                if Term.same_const head constructor then
                  add_field (List.nth (args, selector_index))
                else ()
            in
              List.app add (Option.getOpt
                (Redblackmap.peek (Susp.force constructors, scrutinee), []))
            end
        | NONE => ()

      fun visit [] = ()
        | visit (tm :: rest) =
            if not (Term.is_comb tm) orelse
               not (SmtPointerTable.mark seen tm) then visit rest
            else
              (if boolSyntax.is_let tm then add_let tm
               else if intSyntax.is_injected tm then
                 add_projection (intSyntax.dest_injected tm)
               else ();
               visit (SmtResource.term_children tm @ rest))
    in
      visit (concl :: asms);
      List.map (num_image o intSyntax.mk_injected o intSyntax.mk_Num)
        (HOLset.listItems (!variables))
    end
    handle failure as Feedback.HOL_ERR error =>
      if SmtResource.is_limit error andalso
         Feedback.top_function_of error = "contains_with_pruning" then []
      else raise failure

  (* Give the integer image one outer branch when a source operand is
     conditional. This leaves arithmetic inside each branch. *)
  fun lift_conditional_operand tm =
    let
      val (operator, right) = Term.dest_comb tm
      val left = Term.rand operator
    in
      if num_cond right andalso not (num_cond left) then
        SOME (REWR_CONV boolTheory.COND_RAND)
      else if num_cond left andalso not (num_cond right) then
        SOME (Conv.THENC (RATOR_CONV (REWR_CONV boolTheory.COND_RAND),
                          REWR_CONV boolTheory.COND_RATOR))
      else NONE
    end

  fun round_trip tm = Thm.SYM (Thm.SPEC tm integerTheory.NUM_OF_INT)

  val string_length_head =
    Term.rator (boolSyntax.lhs (Thm.concl smtstringTheory.str_inj_STRLEN))

  datatype selection = Argument of Term.term | Guard of Term.term

  exception BoundArithmetic

  fun for_goal {preserve_bound_arith, opaque, bag_count, string_to_smt}
      (asms, concl) =
    let
      val roots = concl :: asms
      fun supported tm = Option.isSome (image_rule tm)

      fun in_value_branch memo test tm =
        SmtPointerTable.memo memo tm (fn () =>
          if num_cond tm then
            let val (_, yes, no) = boolSyntax.dest_cond tm
            in in_value_branch memo test yes orelse
               in_value_branch memo test no end
          else test tm)

      fun arguments pick tm =
        if Term.is_comb tm then
          let val application as (_, args) = boolSyntax.strip_comb tm
          in if List.exists pick args andalso opaque application then args else []
          end
        else []

      val has_arithmetic = in_value_branch (new_memo ()) supported
      val active = List.exists (SmtResource.exists_dag
        (not o null o arguments has_arithmetic)) roots

      (* An opaque argument can share an integer view with a premise,
         even if the argument itself is not an arithmetic expression. *)
      val (cast_operands, length_views) =
        let
          val operands = ref Term.empty_tmset
          val lengths = ref Term.empty_tmset
          fun visit tm =
            if intSyntax.is_injected tm then
              operands := HOLset.add (!operands, intSyntax.dest_injected tm)
            else if Term.is_comb tm andalso
                    Library.same_const string_length_head (Term.rator tm) then
              lengths := HOLset.add (!lengths, tm)
            else ()
        in
          if active then List.app (SmtResource.app_dag visit) roots
          else ();
          (!operands, !lengths)
        end

      fun has_length_view tm =
        not (HOLset.isEmpty length_views) andalso stringSyntax.is_strlen tm
        andalso
          HOLset.member (length_views, boolSyntax.rhs (Thm.concl
            (string_to_smt (intSyntax.mk_injected tm))))

      fun candidate tm =
        supported tm orelse numSyntax.is_numeral tm orelse
        intSyntax.is_Num tm orelse has_length_view tm orelse
        (HOLset.member (cast_operands, tm) andalso not (bag_count tm))

      val has_candidate = in_value_branch (new_memo ()) candidate

      val assumptions =
        if active then HOLset.addList (Term.empty_tmset, asms)
        else Term.empty_tmset

      (* The transfer can introduce Num i together with 0 <= i.
         Its absolute-value image adds nothing in that case. *)
      fun redundant_num_image arg =
        intSyntax.is_Num arg andalso
        not (HOLset.member (cast_operands, arg)) andalso
        HOLset.member (assumptions,
          intSyntax.mk_leq (intSyntax.zero_tm, intSyntax.dest_Num arg))

      fun enclosing_vars bound tm =
        if null bound then [] else
          let val free = Term.FVL [tm] Term.empty_tmset
          in List.filter (fn v => HOLset.member (free, v)) bound end

      (* Keep cvc5's original instantiation triggers when the arithmetic
         depends on a surviving binder. *)
      fun scoped_arguments bound terms acc =
        let
          val seen = new_memo ()
          val selected = new_memo ()
          fun add (arg, found) =
            if not (SmtPointerTable.mark selected arg) then found
            else if num_cond arg then
              let
                val (guard, yes, no) = boolSyntax.dest_cond arg
                val found =
                  if has_candidate arg then (bound, Guard guard) :: found
                  else found
              in add (no, add (yes, found)) end
            else if candidate arg then
              let val enclosing = enclosing_vars bound arg in
                if preserve_bound_arith andalso not (null enclosing) then
                  if supported arg then raise BoundArithmetic else found
                else if null enclosing andalso redundant_num_image arg then
                  found
                else (enclosing, Argument arg) :: found
              end
            else found
          fun visit (tm, found) =
            if not (SmtPointerTable.mark seen tm) then found
            else if Term.is_abs tm then
              let val (v, body) = Term.dest_abs tm
              in scoped_arguments (v :: bound) [body] found end
            else if Term.is_comb tm then
              let
                val found = List.foldl add found (arguments has_candidate tm)
                val found = visit (Term.rator tm, found)
              in visit (Term.rand tm, found) end
            else found
        in List.foldl visit acc terms end
    in
      if not active then []
      else
        let
          val args = scoped_arguments [] roots []
          val image_memo = new_memo ()

          fun image tm = SmtPointerTable.memo image_memo tm (fn () =>
            let val cast = intSyntax.mk_injected tm in
              if num_cond tm then
                Conv.THENC (conditional_image, BINOP_CONV lower_casts) cast
              else case image_rule tm of
                SOME rule =>
                  let val lift = lift_conditional_operand tm
                      val first = case lift of
                         SOME conv => RAND_CONV conv
                       | NONE => rule
                  in Conv.THENC (first, lower_casts) cast end
              | NONE =>
                  if intSyntax.is_Num tm then num_image cast
                  else Thm.REFL cast
            end)
          and lower_casts tm =
            if intSyntax.is_injected tm then image (intSyntax.dest_injected tm)
            else descend lower_casts tm

          fun add_fact bound th (seen, facts) =
            let
              val conclusion = Thm.concl th
              val closed = Thm.GENL (enclosing_vars bound conclusion) th
              val key = Thm.concl closed
            in
              if HOLset.member (seen, key) then (seen, facts)
              else (HOLset.add (seen, key), closed :: facts)
            end

          fun add_image bound arg eq found =
            add_fact bound
              (Thm.TRANS (round_trip arg) (Thm.AP_TERM intSyntax.Num_tm eq))
              found

          (* The conversion removes casts of Num operands from the image.
             Relate those operands to the image before looking for casts
             that remain. *)
          fun add_num_images bound arg facts =
            let
              val seen = new_memo ()
              fun visit (tm, found) =
                if not (SmtPointerTable.mark seen tm) then found
                else if intSyntax.is_Num tm then
                  add_image bound tm (image tm) found
                else if num_cond tm then
                  let val (_, yes, no) = boolSyntax.dest_cond tm
                  in visit (no, visit (yes, found)) end
                else if supported tm then
                  List.foldl visit found (#2 (boolSyntax.strip_comb tm))
                else found
            in visit (arg, facts) end

          (* A remaining cast is an integer view of a natural term also
             present in the original goal. Connect the two views and
             record the range of the integer view. *)
          fun add_leaf_facts bound =
            let
              fun scan local_bound root facts =
                let
                  val seen = new_memo ()
                  fun visit tm found =
                    if not (SmtPointerTable.mark seen tm) then found
                    else if intSyntax.is_injected tm then
                      let
                        val operand = intSyntax.dest_injected tm
                        val found = visit operand found
                      in
                        if numSyntax.is_numeral operand orelse
                           not (null (enclosing_vars local_bound operand)) then
                          found
                        else
                          let
                            val found =
                              if bag_count operand then found
                              else add_fact bound (round_trip operand) found
                          in
                            add_fact bound
                              (Thm.SPEC operand integerTheory.INT_POS) found
                          end
                      end
                    else if Term.is_abs tm then
                      let val (v, body) = Term.dest_abs tm
                      in scan (v :: local_bound) body found end
                    else if Term.is_comb tm then
                      visit (Term.rand tm) (visit (Term.rator tm) found)
                    else found
                in visit root facts end
            in scan (if preserve_bound_arith then bound else []) end

          fun add_selection ((bound, Argument arg), found) =
                let
                  val eq = image arg
                  val found =
                    add_num_images bound arg (add_image bound arg eq found)
                in
                  add_leaf_facts bound (boolSyntax.rhs (Thm.concl eq)) found
                end
            | add_selection ((bound, Guard guard), found) =
                add_leaf_facts bound guard found

          val (_, facts) =
            List.foldl add_selection (Term.empty_tmset, []) (List.rev args)
        in List.rev facts end
    end
    handle BoundArithmetic => []
         | failure as Feedback.HOL_ERR error =>
             if SmtResource.is_limit error andalso
                Feedback.top_function_of error = "term_children" then []
             else raise failure
end
