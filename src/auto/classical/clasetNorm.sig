signature clasetNorm =
sig
  include Abbrev

  type origin = string * string

  val bound_as_variable : bool
  (* Visit the expanded tree before raw_fold forces a suspended
     substitution. Check the whole type of each abstraction before
     opening it. No work on a kernel without suspensions. *)
  val visit_suspended :
    {node : unit -> unit, binder : hol_type -> unit, inference : unit -> unit}
    -> term -> unit

  (* Beta, eta, [x IN (\y. b)], a membership in a connective short of its
     last argument ([x IN $= a] is [a = x]), and [FST]/[SND] of a pair,
     everywhere; no membership crossing. *)
  val reduce_conv : conv
  (* The connectives such a membership reads as a formula. *)
  val formula_connective : KernelSig.kernelname -> bool
  (* [reduce_conv] without eta, for a goal the caller posed: contracting
     there would re-spell a quantifier the caller wrote out.  A quantifier
     the caller posed contracted is spelled back out, [$! P] being a binder
     no tactic can take apart. *)
  val goal_reduce_conv : conv
  (* The membership crossing at formula positions, then [reduce_conv]: the
     normal form for comparing.  See the note in the implementation for
     why membership is the normal form. *)
  val normalize_conv : conv
  (* The crossing alone, for a caller that keeps its own beta-eta, and its
     inverse, for a caller that has to try both spellings.  The [_with]
     form takes the caller's test for the variables that are holes rather
     than sets; [membership_conv] uses the classical engine's own. *)
  val membership_conv_with : (term -> bool) -> conv
  val membership_conv : conv
  val applied_conv : conv
  (* [applied_conv] for a lookup's first spellings: a membership in an
     unknown set stays. *)
  val lookup_applied_conv : conv
  (* Whether [lookup_applied_conv] leaves a membership that [applied_conv]
     unfolds. *)
  val has_unknown_membership : term -> bool
  (* Whether the term holds a sum of numbers with an unknown summand. *)
  val has_unknown_summand : term -> bool
  (* One successor as an offset; increment a numeral already on the right
     of a sum. For use bottom-up. *)
  val successor_offset : conv
  (* Exchange the summands of outermost sums with a numeral summand.
     NONE if there are none. [align_conclusion] accepts either order. *)
  val exchange_offsets : term -> term option
  val is_membership : term -> bool
  val unknown_membership : term -> bool
  (* The unknowns that the terms apply to arguments somewhere, and those that
     stand by themselves.  A membership in an unknown set is neither. *)
  val unknowns_used :
    term list -> {applied : term HOLset.set, bare : term HOLset.set}
  (* [meeting_conv pattern] spells a term as the unifiers meet [pattern]
     in it: a membership facing an application unfolded, on either side. *)
  val meeting_conv : term -> conv

  (* Membership at every position: the mirror of [applied_conv], for a
     lookup that must ask for both spellings of an application whose head
     is compound, where neither is a normal form. *)
  val crossed_conv : conv

  (* The theorem restated as a target its conclusion is alpha-equivalent
     to. *)
  val restate_as : term -> thm -> thm
  (* [clasetRules.paired_conv], then [reduce_conv]. *)
  val paired_reduce_conv : conv
  (* The rule with its conclusion, behind the given number of premises, so
     reduced. *)
  val paired_conclusion_rule : int -> thm -> thm
  (* Carry a proof of a target's normal form back to the target.
     [restatement target conclusion] prepares that rule, if the two
     statements agree, before there is a proof of the conclusion. *)
  val restatement : term -> term -> (thm -> thm) option
  val align_conclusion : term -> thm -> thm
  (* The same for a whole goal: the engine renders a goal reduced, so a
     step's child is proved in that spelling while the step's validation
     was built on the spelling the step returned.  A hypothesis the proof
     states in neither spelling of the goal's own assumptions is
     discharged from the assumption it normalises to. *)
  val align_goal : goal -> thm -> thm
  (* A tactic's result whose validation takes the theorems of the goals so
     restated. *)
  val aligned_result : goal list * validation -> goal list * validation
  val normalize_thm : thm -> thm
  val normalize_rule_thm : thm -> thm
  val normalize_assumption_thm : thm -> term * thm
  val normalize_assumption : term -> term * thm
  val split_imp_prefix :
    origin -> int -> term -> term list * term
  val nth1 : origin -> 'a list -> int -> 'a
  val splice_nth : origin -> 'a list -> int -> 'a list -> 'a list
  val delete_nth : origin -> 'a list -> int -> 'a list
end
