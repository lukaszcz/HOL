(* Copyright (c) 2026 The HOL4 contributors. *)

(* Equality reasoning written into a goal as antecedents, for provers that do
   not do it themselves.

   Each function returns a goal [t'] and a function that turns [|- t'] into
   [|- t].  None looks inside an abstraction, so no term with a bound variable
   is read, and each shared subterm is visited once. *)

signature SmtCongruence =
sig

  (* Propositional proof with ordinary HOL_ERR on a counterexample. *)
  val propositional_prove : Term.term -> Thm.thm

  (* Decide the supported scalar equality fragment by checked congruence
     and SAT. Other theory operators are left to the callers' provers. *)
  datatype equality_result =
      OtherTheories
    | EqualityProof of Thm.thm
    | EqualityCounterexample
  val equality_prove : Term.term -> equality_result

  (* Prove an equality from asserted equations by checked congruence. *)
  val prove_asserted_equality : Term.term -> Thm.thm option

  (* The value of a numeric, word, truth value or string literal.  Two
     literals of one type are distinct if their values are. *)
  val literal_value : Term.term -> string option

  (* Congruence laws for applications with differing function arguments. *)
  val functional_instances : (Term.term -> bool) -> Term.term -> Thm.thm list

  (* [congruence ... t] gives two methods
     that prove [t] by congruence.  They take the applications [f a1 .. an] in
     [t] for which [takes_part] holds, and read those for which [abstract]
     also holds as variables.  For every two with the same head, unless two of
     their arguments are distinct literals, they know
     [a1 = b1 /\ ... /\ an = bn ==> f a1 .. an = f b1 .. bn].  Without such a
     pair they decline, unless [values t] says that [goal] reads something in
     [t] that the other methods did not.  [equation ty]
     proves a goal whose conclusion is an equation [ai = bi] of type [ty], and
     [goal] one whose conclusion is [F]; the premises of both are what the
     negation of [t] states and what is known about the arguments.

     [rounds] proves the argument equations from those premises.  [split] does
     so too and, where an equation does not follow, proves the goal once with
     it and once with its negation.  If [counterexample] finds a point that
     satisfies the premises and excludes every equation, neither method can
     close the goal.  [split] also attempts to prove the exclusion query in a
     rung as [SmtResource.limited_rung] makes them.  A HOL_ERR
     means that the method declined. *)
  val congruence : {takes_part : Term.term -> bool,
                    abstract : Term.term -> bool,
                    values : Term.term -> bool,
                    equation : Type.hol_type -> Term.term -> Thm.thm,
                    goal : Term.term -> Thm.thm,
                    counterexample : Term.term -> bool} ->
                   Term.term ->
                   {rounds : unit -> Thm.thm,
                    split : SmtResource.step_budget -> Thm.thm option}

  (* [close_equalities closed t] orients the equations of [t] whose operands
     have a type for which [closed] holds, states transitivity for them and
     that two string values they connect differ, so that propositional
     reasoning decides what follows from them by symmetry and transitivity.
     [distinct_literals closed t] holds if it states a difference. *)
  val distinct_literals : (Type.hol_type -> bool) -> Term.term -> bool
  val close_equalities : (Type.hol_type -> bool) -> Term.term ->
                         Term.term * (Thm.thm -> Thm.thm)

  (* [name_shared t] is [t], unless [t] is far larger written out as a tree
     than as a graph.  Then [t'] has a variable in place of each subterm that
     is used more than once, and states the equations that define them, so
     that its tree is no larger than the graph of [t]. *)
  val name_shared : Term.term -> Term.term * (Thm.thm -> Thm.thm)

  (* Also return each fresh variable and the original subterm it names. *)
  val name_shared_with_sources : Term.term ->
    (Term.term * Term.term) list * Term.term * (Thm.thm -> Thm.thm)

  (* Name operands used more than once, keeping the original source terms. *)
  val name_repeated_with_sources : Term.term ->
    (Term.term * Term.term) list * Term.term * (Thm.thm -> Thm.thm)

  (* Name operands if a repeated operand contains another repeated operand.
     The scope function receives each defining variable and its equation,
     together with the named body. It returns a scoped obligation and
     checked restoration to the defining implications. An optional
     checked preparation can share the input before naming. *)
  val name_nested_with_sources :
    ((Term.term * Term.term) list -> Term.term ->
       Term.term * (Thm.thm -> Thm.thm)) ->
    (Term.term -> Term.term * (Thm.thm -> Thm.thm)) option -> Term.term ->
    ((Term.term * Term.term) list * Term.term * (Thm.thm -> Thm.thm)) option

  (* Keep auxiliary definitions separate from the obligation. The restore
     function instantiates the source and shared names in one compact step. *)
  val instantiate_shared : (Term.term * Term.term) list -> Term.term ->
    Term.term list * Term.term * (Thm.thm -> Thm.thm)

end
