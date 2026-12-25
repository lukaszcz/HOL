(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtNonlinearAbstract :> SmtNonlinearAbstract =
struct

  datatype operation = Product | Quotient | Remainder | SmtQuotient

  val smt_quotient = Term.prim_mk_const {Thy = "HolSmt", Name = "smt_bvudiv"}

  (* The operation that [tm] applies, with its operands, if neither of them
     is a literal. *)
  fun nonlinear tm =
    case boolSyntax.strip_comb tm of
      (head, [a, b]) =>
        if wordsSyntax.is_word_literal a orelse
           wordsSyntax.is_word_literal b then NONE
        else if wordsSyntax.is_word_mul tm then SOME (Product, a, b)
        else if wordsSyntax.is_word_div tm then SOME (Quotient, a, b)
        else if wordsSyntax.is_word_mod tm then SOME (Remainder, a, b)
        else if Term.same_const head smt_quotient then
          SOME (SmtQuotient, a, b)
        else NONE
    | _ => NONE

  (* One class of equal applications: [term] stands for all of them. *)
  type class =
    {operation : operation, term : Term.term, left : Term.term,
     right : Term.term}

  (* |- tm = tm', or NONE where they are the same term, by
     [SmtReplayCanon.rewrite_shared] with the bodies of binders left alone:
     an operand there may have a bound variable. *)
  fun outside_binders {whole, node} =
    SmtReplayCanon.rewrite_shared
      {whole = fn tm => if Term.is_abs tm then SOME NONE else whole tm,
       node = node}

  (* [base] on [goal] with the terms of [classes] replaced by variables. *)
  fun abstracted base (classes : class list) goal =
    let
      val named = List.map
        (fn {term, ...} => (term, Term.genvar (Term.type_of term))) classes
      (* Only the right-hand side of the equation is used. *)
      fun name tm =
        if Option.isSome (nonlinear tm) then
          Option.map (fn (_, variable) =>
              SOME (Thm.ASSUME (boolSyntax.mk_eq (tm, variable))))
            (List.find (Term.aconv tm o Lib.fst) named)
        else NONE
      val (generalised, restore) =
        case outside_binders {whole = name, node = fn _ => NONE} goal of
          NONE => (goal, [])
        | SOME equation =>
            (boolSyntax.rhs (Thm.concl equation),
             List.map (fn (term, variable) =>
               {redex = variable, residue = term}) named)
    in Thm.INST restore (base generalised) end

  (* |- x = y, if [base] shows it with the classes abstracted *)
  fun equal base classes (x, y) =
    if Term.aconv x y then SOME (Thm.REFL x)
    else SOME (abstracted base classes (boolSyntax.mk_eq (x, y)))
      handle Feedback.HOL_ERR _ => NONE

  (* |- tm = term, for a class of [tm]'s operation whose operands [base]
     shows to be those of [tm], in either order for a product. *)
  fun join base classes tm (operation, a, b) =
    let
      val head = Term.rator (Term.rator tm)
      fun apply (x, y) = Thm.MK_COMB (Thm.MK_COMB (Thm.REFL head, x), y)
      fun operands (x, y) (x', y') =
        case equal base classes (x, x') of
          NONE => NONE
        | SOME first =>
            Option.map (fn second => (first, second))
              (equal base classes (y, y'))
      fun matches ({operation = other, term, left, right} : class) =
        if operation <> other orelse Term.type_of tm <> Term.type_of term then
          NONE
        else
          case operands (a, b) (left, right) of
            SOME equations => SOME (apply equations)
          | NONE =>
              if operation <> Product then NONE
              else
                Option.map (fn equations =>
                  Thm.TRANS
                    (Drule.ISPECL [a, b] wordsTheory.WORD_MULT_COMM)
                    (apply equations))
                  (operands (b, a) (left, right))
      fun first [] = NONE
        | first (class :: rest) =
            case matches class of NONE => first rest | some => some
    in first classes end

  (* The facts that tie the quotients and remainders among [classes] *)
  fun division_facts (classes : class list) =
    let
      fun facts ({operation, left, right, ...} : class) =
        let
          val remainder_occurs = List.exists
            (fn class => #operation class = Remainder andalso
               Term.aconv (#left class) left andalso
               Term.aconv (#right class) right) classes
          fun of_quotient bound division =
            Drule.ISPECL [left, right] bound ::
            (if remainder_occurs then
               [Drule.ISPECL [left, right] division]
             else [])
        in
          case operation of
            Quotient =>
              of_quotient HolSmtTheory.word_div_ls_dividend
                HolSmtTheory.word_div_mod_division
          | SmtQuotient =>
              of_quotient HolSmtTheory.smt_bvudiv_ls_dividend
                HolSmtTheory.smt_bvudiv_mod_division
          | Product => []
          | Remainder => []
        end
    in List.concat (List.map facts classes) end

  fun prove base goal =
    let
      val classes = ref ([] : class list)
      fun node tm =
        case nonlinear tm of
          NONE => NONE
        | SOME (operation, a, b) =>
            case join base (!classes) tm (operation, a, b) of
              SOME equation =>
                if Term.aconv tm (boolSyntax.rhs (Thm.concl equation)) then
                  NONE
                else SOME equation
            | NONE =>
                (classes :=
                   !classes @ [{operation = operation, term = tm,
                                left = a, right = b}];
                 NONE)
      val merged =
        outside_binders {whole = fn _ => NONE, node = node} goal
      fun abstractly () =
        let
          val reduced = case merged of
              NONE => goal
            | SOME equation => boolSyntax.rhs (Thm.concl equation)
          fun with_facts failure =
            case division_facts (!classes) of
              [] => raise Feedback.HOL_ERR failure
            | facts =>
                let
                  val implication = abstracted base (!classes)
                    (boolSyntax.list_mk_imp
                       (List.map Thm.concl facts, reduced))
                in List.foldl (fn (fact, th) => Thm.MP th fact)
                     implication facts
                end
          val theorem = abstracted base (!classes) reduced
            handle Feedback.HOL_ERR failure => with_facts failure
        in
          case merged of
            NONE => theorem
          | SOME equation => Thm.EQ_MP (Thm.SYM equation) theorem
        end
    in
      if List.null (!classes) then base goal
      else abstractly () handle Feedback.HOL_ERR _ => base goal
    end

end
