(* Operand selection of the CPC clausal-elimination rules. *)
signature CPC_SharedReplayPlan =
sig
  datatype clausal_rule = NotImpliesElim1 | NotImpliesElim2 | ImpliesElim
    | EquivElim1 | EquivElim2 | NotEquivElim1 | NotEquivElim2
    | IteElim1 | IteElim2 | NotIteElim1 | NotIteElim2
  (* Operand selection of the eleven clausal-elimination rules
       ~(a ==> b)  NotImpliesElim1 / 2   a (current) / ~b (finished)
       a ==> b     ImpliesElim           ~a \/ b
       a = b       EquivElim1 / 2        ~a \/ b / a \/ ~b
       ~(a = b)    NotEquivElim1 / 2     a \/ b / ~a \/ ~b
       if c then a else b      IteElim1 / 2       ~c \/ a / c \/ b
       ~(if c then a else b)   NotIteElim1 / 2    ~c \/ ~a / c \/ ~b
     The descriptor's constructor is the reader of the premise: an
     implication or an equation with two operands, or a conditional with
     three.  Each carries [negated] (the premise is read below a negation)
     and a result
     whose operands are named for that reader, so a literal cannot name an
     operand its reader lacks.  The conditional rules keep a premise that has
     reduced to T (see [clausal_keeps_reduced_true]). *)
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
  val clausal_descriptor : clausal_rule -> clausal_descriptor
  (* The handler of each clausal rule. *)
  val clausal_handler : clausal_rule -> CPC_Proof.replay_handler
  (* Whether a premise that has reduced to T is kept as it is, before any
     operand is read (the conditional rules).  [clausal_literals] does not
     consult it. *)
  val clausal_keeps_reduced_true : clausal_descriptor -> bool
  (* The literals the descriptor derives, in order.  The reader of the
     descriptor's kind is called once with the descriptor's [negated]; it
     returns the operands in source order. *)
  val clausal_literals : clausal_descriptor ->
    {positive:'a -> 'b,negative:'a -> 'b} ->
    {implication:bool -> 'a * 'a,equivalence:bool -> 'a * 'a,
     conditional:bool -> 'a * 'a * 'a} -> 'b list
end
