(* The types at which a proof search can meet the constants of a goal. *)
signature typeReach =
sig
  (* What a rule or a rewrite does with the constants of its statement:
     it applies to formulas that have those of one part, and adds
     formulas that have those of the other. *)
  type step
  val rule_step : clasetRules.rulekind -> Thm.thm -> step
  (* One step for each equation a rewrite states. *)
  val rewrite_steps : Thm.thm -> step list

  (* Steps, found by the constants they apply to. *)
  type steps
  val index : step list -> steps

  (* [sites steps formulas copies]: the constants, with their types, of
     the formulas and the copies, and of all that the steps make of them.
     A type variable that only a copy has stands for a type that occurs
     nowhere else, and what is at it counts for nothing.  A step whose
     result has a type that its application does not fix, or one larger
     than any type at the start, reaches the constant at every type. *)
  type sites
  val sites : steps list -> Term.term list -> Term.term list -> sites

  (* [met_elsewhere sites fixed copies statement] holds unless each of
     the [sites] at which a constant of the statement can be met is at
     the types of one of the [copies], instances of the statement.
     [fixed] are the type variables that are not instantiated.  Logical
     constants are at every type and say nothing, so a statement with a
     type that no other constant has can be met anywhere. *)
  val met_elsewhere :
    sites -> Type.hol_type list -> Term.term list -> Term.term -> bool
end
