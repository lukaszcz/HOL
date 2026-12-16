(* Operand selection of the CPC clausal-elimination rules. *)
structure CPC_SharedReplayPlan :> CPC_SharedReplayPlan =
struct
  structure P=CPC_Proof
  datatype clausal_rule = NotImpliesElim1 | NotImpliesElim2 | ImpliesElim
    | EquivElim1 | EquivElim2 | NotEquivElim1 | NotEquivElim2
    | IteElim1 | IteElim2 | NotIteElim1 | NotIteElim2
  fun clausal_handler rule =
    case rule of
      NotImpliesElim1 => P.HNotImpliesElim1
    | NotImpliesElim2 => P.HNotImpliesElim2
    | ImpliesElim => P.HImpliesElim
    | EquivElim1 => P.HEquivElim1
    | EquivElim2 => P.HEquivElim2
    | NotEquivElim1 => P.HNotEquivElim1
    | NotEquivElim2 => P.HNotEquivElim2
    | IteElim1 => P.HIteElim1
    | IteElim2 => P.HIteElim2
    | NotIteElim1 => P.HNotIteElim1
    | NotIteElim2 => P.HNotIteElim2
  datatype clausal_polarity = ClausalPositive | ClausalNegative
  datatype binary_operand = ClausalLeft | ClausalRight
  datatype ternary_operand = ClausalCondition | ClausalThen | ClausalElse
  type 'operand clausal_literal = 'operand * clausal_polarity
  datatype implication_result = ClausalCurrent of binary_operand
    | ClausalFinished of binary_operand
    | ClausalClause of binary_operand clausal_literal *
        binary_operand clausal_literal
  datatype clausal_descriptor =
      ClausalImplication of {negated:bool,result:implication_result}
    | ClausalEquivalence of {negated:bool,
        literals:binary_operand clausal_literal *
                 binary_operand clausal_literal}
    | ClausalConditional of {negated:bool,
        literals:ternary_operand clausal_literal *
                 ternary_operand clausal_literal}
  datatype 'item clausal_selection = SelectedCurrent of 'item
    | SelectedFinished of 'item
    | SelectedClause of 'item clausal_literal * 'item clausal_literal
  local
    val left_negative = (ClausalLeft,ClausalNegative)
    val left_positive = (ClausalLeft,ClausalPositive)
    val right_negative = (ClausalRight,ClausalNegative)
    val right_positive = (ClausalRight,ClausalPositive)
    val condition_negative = (ClausalCondition,ClausalNegative)
    val condition_positive = (ClausalCondition,ClausalPositive)
    val then_positive = (ClausalThen,ClausalPositive)
    val then_negative = (ClausalThen,ClausalNegative)
    val else_positive = (ClausalElse,ClausalPositive)
    val else_negative = (ClausalElse,ClausalNegative)
    fun implication negated result =
      ClausalImplication {negated=negated,result=result}
    fun equivalence negated literals =
      ClausalEquivalence {negated=negated,literals=literals}
    fun conditional negated literals =
      ClausalConditional {negated=negated,literals=literals}
  in
    fun clausal_descriptor rule =
      case rule of
        NotImpliesElim1 => implication true (ClausalCurrent ClausalLeft)
      | NotImpliesElim2 => implication true (ClausalFinished ClausalRight)
      | ImpliesElim => implication false
          (ClausalClause (left_negative,right_positive))
      | EquivElim1 => equivalence false (left_negative,right_positive)
      | EquivElim2 => equivalence false (left_positive,right_negative)
      | NotEquivElim1 => equivalence true (left_positive,right_positive)
      | NotEquivElim2 => equivalence true (left_negative,right_negative)
      | IteElim1 => conditional false (condition_negative,then_positive)
      | IteElim2 => conditional false (condition_positive,else_positive)
      | NotIteElim1 => conditional true (condition_negative,then_negative)
      | NotIteElim2 => conditional true (condition_positive,else_negative)
  end
  (* Whether a premise that has reduced to T is kept as it is (the
     conditional rules) rather than read for operands. *)
  fun clausal_keeps_reduced_true descriptor =
    case descriptor of
      ClausalImplication _ => false
    | ClausalEquivalence _ => false
    | ClausalConditional _ => true
  (* The one selection of a descriptor's literals.  Each reader reads its
     operands, below a negation when its argument says so; the descriptor
     picks the literals out of what its own reader returned. *)
  fun clausal_select descriptor {implication,equivalence,conditional} =
    let
      fun binary (left,_) ClausalLeft = left
        | binary (_,right) ClausalRight = right
      fun ternary (condition,_,_) ClausalCondition = condition
        | ternary (_,then_item,_) ClausalThen = then_item
        | ternary (_,_,else_item) ClausalElse = else_item
      fun pick lookup (operand,polarity) = (lookup operand,polarity)
    in
      case descriptor of
        ClausalImplication {negated,result} =>
          let val lookup = binary (implication negated)
          in case result of
              ClausalCurrent operand => SelectedCurrent (lookup operand)
            | ClausalFinished operand => SelectedFinished (lookup operand)
            | ClausalClause (first,second) =>
                SelectedClause (pick lookup first,pick lookup second)
          end
      | ClausalEquivalence {negated,literals=(first,second)} =>
          let val lookup = binary (equivalence negated)
          in SelectedClause (pick lookup first,pick lookup second) end
      | ClausalConditional {negated,literals=(first,second)} =>
          let val lookup = ternary (conditional negated)
          in SelectedClause (pick lookup first,pick lookup second) end
    end
  fun clausal_literals descriptor {positive,negative} readers =
    let
      fun literal (item,ClausalPositive) = positive item
        | literal (item,ClausalNegative) = negative item
    in
      case clausal_select descriptor readers of
        SelectedCurrent item => [positive item]
      | SelectedFinished item => [negative item]
      | SelectedClause (first,second) =>
          let val first_literal = literal first
              val second_literal = literal second
          in [first_literal,second_literal] end
    end
end
