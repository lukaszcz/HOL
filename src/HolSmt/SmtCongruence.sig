(* Copyright (c) 2026 The HOL4 contributors. *)

(* Equality reasoning written into a goal as antecedents, for provers that do
   not do it themselves.

   Each function returns a goal [t'] and a function that turns [|- t'] into
   [|- t].  None looks inside an abstraction, so no term with a bound variable
   is read, and each shared subterm is visited once. *)

signature SmtCongruence =
sig

  (* [prove {foreign, equation, goal} t] proves [t] by congruence.  It takes
     the applications [f a1 .. an] in [t] for which [foreign] holds, and
     reads them as variables.  For every two of them with the same head,
     unless two of their arguments are distinct literals,
     [a1 = b1 /\ ... /\ an = bn ==> f a1 .. an = f b1 .. bn].  [equation ty]
     proves that an equation [ai = bi] of type [ty] or [t] holds, and [goal]
     proves [t] from the equations of applications that follow.  A HOL_ERR
     means that no such equation follows, or that [goal] declined. *)
  val prove : {foreign : Term.term -> bool,
               equation : Type.hol_type -> Term.term -> Thm.thm,
               goal : Term.term -> Thm.thm} -> Term.term -> Thm.thm

  (* [close_equalities uninterpreted t] orients the equations of [t] whose
     operands have a type for which [uninterpreted] holds, and states
     transitivity for them, so that propositional reasoning decides what
     follows from them by symmetry and transitivity. *)
  val close_equalities : (Type.hol_type -> bool) -> Term.term ->
                         Term.term * (Thm.thm -> Thm.thm)

  (* [name_shared t] is [t], unless [t] is far larger written out as a tree
     than as a graph.  Then [t'] has a variable in place of each subterm that
     is used more than once, and states the equations that define them, so
     that its tree is no larger than the graph of [t]. *)
  val name_shared : Term.term -> Term.term * (Thm.thm -> Thm.thm)

end
