signature clasimpLib =
sig
  include Abbrev

  (* clasimp.trace.  The tactics read its level from their context with
     traceUtil.level_of. *)
  val tracer : traceUtil.tracer

  (* The safe side-condition solver of the clasimp simpset.  It discharges
     only goals justified without witness instantiation or unsafe search,
     which is what makes it usable in a normalisation phase.  Exported so
     that simpsets derived elsewhere (aesop) share this one solver stack
     rather than restating it. *)
  val safe_solver : Traverse.ssolver

  (* The subgoaler of the clasimp simpset: the traversal's own recursion,
     then, on a side condition [QUANTIFY_CONDITIONS] left existentially
     closed, a match of the condition against the context assumptions
     and their conjuncts that reads the witnesses off them.  A condition
     that is a strictly larger instance of an existential one pending on
     the stack is only matched, not simplified.  Exported because a
     simpset rebuilt from [ssfrags_of] keeps only what the fragments
     carry, and the subgoaler is not one of those -- a caller that
     rebuilds this simpset restates it, as it already restates the
     solvers and the condition depth. *)
  val witness_subgoaler : Traverse.subgoaler

  (* Replaces the CONG fragment of a simpset by the weak conditional
     congruence, which simplifies the condition and leaves the branches
     to whatever case split the caller arranges, together with CONG's
     other congruences and ones that simplify a bounded existential's
     body ([MEM], [IN]) with its bound in context.  Exported so that the
     simpsets derived elsewhere in this layer (aesop) share the
     arrangement rather than restating it.  Raises HOL_ERR on a simpset
     with no CONG fragment rather than returning it unchanged. *)
  val weaken_cond_congruence : simpLib.simpset -> simpLib.simpset

  (* The conditional-rewrite depth of this layer's simpsets. *)
  val cond_depth : int

  (* A derivation from srw_ss that takes the bottom-up declarations as a
     layer of their own, so that a declaration does not repeat it.
     [base] is applied to srw_ss without that layer and memoised on
     it; [layered derived add] is memoised on the layer, and [add] puts
     the layer on a simpset.  Exported so that the simpsets derived
     elsewhere in this layer (aesop) share it. *)
  val layered_srw_derivation :
    {base : simpLib.simpset -> 'b,
     layered : 'b Susp.susp ->
               (simpLib.simpset -> simpLib.simpset) -> 'a} ->
    simpLib.simpset -> 'a

  val clasimp_ss : unit -> simpLib.simpset

  (* The simpset of that context's srw_ss and [arith] set; clasimp_ss ()
     is it at the ambient context. *)
  val clasimp_ss_of : Context.t -> simpLib.simpset

  (* [derive_simpset derive ss] is [derive ss], made so that the tactics
     here find what they prepare of it from what they prepared of [ss]:
     from the second simpset derived from [ss] on, [derive] is applied to
     the simpset without its decision procedures as well, which is
     stripped once for [ss].  [derive] must be pure: it is applied to
     the stripped simpset only when a tactic first needs that, and where
     it fails there the derived simpset is prepared as any other. *)
  val derive_simpset :
    (simpLib.simpset -> simpLib.simpset) -> simpLib.simpset ->
    simpLib.simpset

  (* What a decision procedure reads of the rewrites simpLib gives it as
     context.  [declare_context_reads (name, reads)] declares it for the
     procedures of the simpset fragment called [name]: [reads th] is the
     keys (fixed variables, pattern) of the terms on which the context
     theorem [th] can change the procedures' answers, [] if they do not
     read it.  A key whose pattern has no constant head reaches every
     term.  With every procedure of a simpset declared, a change of its
     rewrites rederives only the LHS views those keys and the changed
     rewrites' own reach; otherwise it rederives them all.  Relational
     procedures (simpLib.relsimp_ss) need no declaration. *)
  val declare_context_reads :
    string * (thm -> (term list * term) list) -> unit

  (* [with_extensionality ss simplify] runs [simplify] and, where it
     leaves a goal whose conclusion is an equation between functions,
     takes that equation pointwise and runs [simplify] again.  HOL4's
     library states applied what the source states at the function
     level, so a goal at the function level cannot meet the rule that
     settles it; this is the one step that brings the two together.
     Which of the two readings the equation is taken in is read off
     [ss], as [reads_as_membership] below says.  It wraps a method's
     simplification, not a step inside a search.  Exported so that a
     method built from HOL4's simplifier directly -- the parity corpus
     builds its simp method that way -- takes the step the layer's own
     methods take, rather than restating it. *)
  val with_extensionality : simpLib.simpset -> tactic -> tactic

  (* True where the pointwise reading of an equation between sets is
     its membership and not its application: a side is headed by a
     constant the simpset states a membership fact about -- some rewrite
     of its own has [_ IN c ...] for a left-hand side, as the [set],
     image and intersection rules do.  A constant-headed side that is a
     predicate short of an argument and no set has every fact stated
     applied, and read as a membership meets none of them.  It asks this
     of the equation it is given: a caller whose own pass reaches
     equations below the goal's conclusion asks it of each of those.
     The closure collects the simpset's active rewrites' heads when an
     equation first needs them.  Exported so that a method built from
     HOL4's simplifier directly -- the parity corpus builds its recipes
     that way -- can make the same decision about its own set-equality
     pass. *)
  val reads_as_membership : simpLib.simpset -> term -> bool

  (* True if the term is an equation between functions and a conjunct of
     one of the rewrites (quantified or not) states a reading and
     rewrites it at the root. *)
  val reads_as_supplied : thm list -> term -> bool

  (* The clasimp tactics' reading of supplied rules: the left-hand sides
     of the rules' equations that are abstractions, sets or functions
     written out, conjunct by conjunct and under their conditions.  The
     tactics run with rule views from the start on a goal stating an
     equation such a side states a side of ([states_a_side]), as stated
     or in the simpset's normal form, and leave that equation whole.
     Exported so that a method built from HOL4's simplifier directly --
     the parity corpus builds its recipes that way -- can make the same
     decision about its own set-equality pass. *)
  val abstraction_sides : thm list -> term list

  (* True if the term is an equation one of whose sides, once its head
     beta-redexes are reduced, is an instance of one of the given
     sides. *)
  val states_a_side : term list -> term -> bool

  (* [conclusion_conv conv] applies [conv] to the conclusion under the
     term's leading universal quantifiers and implications, and leaves
     the antecedents alone: where [with_extensionality] looks for the
     equation it takes pointwise. *)
  val conclusion_conv : conv -> conv

  (* Simplification with the assumptions.  Each application binds the
     theorem arguments once, suspending the ambient rewrites that are
     their converses, simplifies with the raw simpset and retries the
     goals it leaves with the LHS-viewed one.  The safe form offers only
     the safe solvers. *)
  val asm_full_simp : simpLib.simpset -> thm list -> tactic
  val safe_asm_full_simp : simpLib.simpset -> thm list -> tactic

  (* Whether the simpset or the theorems have a rewrite with a count of its
     uses. *)
  val counts_uses : simpLib.simpset -> thm list -> bool

  (* The safe form for the goals of one search, prepared once. A goal
     gets a fresh count for each bounded theorem argument unless it
     contains a term made by an earlier use that such an argument can
     rewrite again. Then it continues with the remaining uses. With
     [anew] even that goal gets fresh counts. A bounded rewrite already
     installed in the simpset shares its remaining uses wherever that
     simpset is used, regardless of [anew]. To give each simplification
     its own count, pass the rewrite as a theorem argument with [anew].
     When such arguments are present, a separate attempt to close the
     conclusion alone gets fresh argument counts before the assumptions
     can consume them. Only closure is kept from this attempt. [simplify]
     gives each goal a small work allowance.  [whole] gives the budget of an
     application of the other forms to a goal for which that was too little,
     and fails at every other.  The first goal has that budget at once if
     the allowance was too little and the search would repeat the work: its
     next safe step makes the [pieces] of a goal, none if it does not split
     it, and each piece has what is long in the goal, or is split again.
     Work that is cut off or in vain is taken from [budgets], and [whole]
     fails once they are spent.  [long] holds of the goals [whole] would
     try.  [spent] is called where a goal fails by using up its work.
     [apart] holds of the goals that a simplification has made several goals
     of, smaller in all.  The [cascade] form is for a search that introduces
     negations and implications itself: it neither moves an assumption into
     the conclusion nor assumes an antecedent. *)
  type whole_budgets
  val whole_budgets : unit -> whole_budgets
  (* To be called before each search of a call that shares its budgets with
     others: it has a part of them even where the others have spent all. *)
  val begin_search : whole_budgets -> unit
  (* After closing search fails, recover the original conjunction of an
     existential witness that contextual simplification may have erased. *)
  val witness_budgets : goal -> whole_budgets
  val search_witness : whole_budgets -> clasetLib.claset ->
    simpLib.simpset -> tactic
  val search_simp :
    {cascade : bool, anew : bool, budgets : whole_budgets,
     pieces : goal -> goal list, spent : unit -> unit} ->
    simpLib.simpset -> thm list ->
    {simplify : tactic, whole : tactic, long : goal -> bool,
     apart : goal -> bool}

  val add_simp_wrapper :
    simpLib.simpset -> thm list -> clasetLib.claset -> clasetLib.claset
  val add_safe_simp_wrapper :
    simpLib.simpset -> thm list -> clasetLib.claset -> clasetLib.claset

  (* The claset rules (named after the string) and the simpset rewrite
     an [iff] declaration of the theorem derives, installing neither. *)
  val iff_declaration :
    string -> thm ->
    {rules :
       (clasetRules.rulespec * (string * thm)) list,
     rewrite : thm}

  (* Installs the rules of an iff_declaration as derived rules: a
     cross-kind clash is not reported, and a rule duplicating an
     installed one is still added, so each declaration owns its rules. *)
  val add_iff_rules :
    (clasetRules.rulespec * (string * thm)) list ->
    clasetLib.claset -> clasetLib.claset

  val remove_iff : string -> unit

  (* Retracts an [iff_bottom_up] declaration: an [iff] whose simpset half
     is installed as a low-priority reducer, so that the traversal offers
     it a subject the rewrites and the descent have already left alone.
     Isabelle's simplifier rewrites the innermost redex first and so
     never offers such a rule anything else; HOL4's rewrites the
     outermost first, where a rule about an arbitrary term of a type --
     [x <> NONE] -- fires above every rule about that term's own
     head.  The claset halves are those of [iff]. *)
  val remove_iff_bottom_up : string -> unit

  (* Retracts a [simp_bottom_up] declaration: [iff_bottom_up] without the
     claset halves, for a law the source declares [simp] and not [iff].
     Isabelle's miniscoping laws are the family: fired above a
     quantifier's body, as HOL4's order would fire an ordinary rewrite,
     such a law pushes the quantifier past a side whose own antecedent
     the body had not yet been read with. A conditional equation is
     tried only on an empty rewrite-condition stack, with the
     traversal's solver and side-condition depth. *)
  val remove_simp_bottom_up : string -> unit

  (* Retracts a [clasimp_simp] declaration: a rewrite clasimp_ss carries
     and srw_ss does not, so that the tactics of this layer use it and
     a plain simp never meets it.  It is for a rewrite that would loop
     in srw_ss against a definition a user passes beside it, such as a
     reading of a constant's own definition the other way round. *)
  val remove_clasimp_simp : string -> unit

  (* The context's [clasimp_simp] rewrites, the same list for the same
     declarations, and the layer they make on a simpset this layer
     derives from srw_ss: clasimp_ss carries it, and so does aesop's. *)
  val clasimp_simp_rewrites_of :
    Context.t -> (KernelSig.kernelname * thm) list
  val clasimp_simp_layer :
    (KernelSig.kernelname * thm) list -> simpLib.simpset -> simpLib.simpset

  (* [withhold_undone_clasimp_simps ctxt supplied ss] is [ss] without the
     context's [clasimp_simp] rewrites that a supplied rewrite undoes, so
     that the two do not rewrite into each other.  Every invocation of a
     tactic on such a simpset applies it to what the caller supplies;
     extend_invocation does so for the rewrites it adds. *)
  val withhold_undone_clasimp_simps :
    Context.t -> thm list -> simpLib.simpset -> simpLib.simpset

  (* The simpset half of that declaration, for a rewrite a caller
     installs for one invocation instead of declaring: a fragment whose
     rewrites the traversal reaches only once the rewrites and the
     descent have both left a node alone.  A rule whose left side reads
     an arbitrary term of its subject's type fires, in HOL4's order,
     above every rule about the subject's own head; in this fragment it
     is offered the subject the other rules have finished with, which is
     the only subject Isabelle's order ever offers it.  The rewrites are
     oriented, unbounded equations, possibly with antecedents. As for
     [simp_bottom_up], a conditional equation needs an empty rewrite-
     condition stack. Its left side must determine the parameters and
     the caller is responsible for termination. *)
  val normalised_subject_fragment : thm list -> simpLib.ssfrag

  (* Whether the simplifier can make a rewrite of this argument that is
     able to fire.  A conditional rule whose conclusion is an equation
     between variables prepares to a rewrite matching every equation in
     the goal whose condition the match determines nothing of, which the
     simplifier then tries to discharge at each of them; an invocation
     declares such an argument to its claset instead of its simpset.  An
     argument each of whose condition variables is named through a
     conjunct shared with a side of the equation stays a rewrite: the
     match names that side, and the context then names the variable.  A
     caller that hands its arguments to a simpset directly asks here
     first. *)
  val simp_argument_can_fire : thm -> bool

  (* Whether the theorem carries a bound on its uses (Once, Ntimes). *)
  val is_bounded : thm -> bool

  val extend_invocation :
    {iff_prefix : string, simp_rules : thm list, iff_rules : thm list,
     claset : clasetLib.claset, simpset : simpLib.simpset,
     context : Context.t} ->
    clasetLib.claset * simpLib.simpset
  val simpset_steps : simpLib.simpset -> typeReach.steps list

  (* Shared packaging for theorem-list clasimp tactics. The body receives
     the temporary claset, temporary simpset, and unchanged simp controls.
     CS consumers inside the callback reuse compiled supplied origins and
     its fact environment. The binding expires on return or exception.
     Inside any such callback, even one with no arguments, AUTO omits
     the extra closing search on inserted facts to preserve the subgoals
     seen by the callback's tacticals. *)
  val process_clasimp_args :
    (clasetLib.claset -> simpLib.simpset -> thm list -> tactic) ->
    clasetLib.claset -> simpLib.simpset -> thm list -> tactic

  (* Contextual AUTO, FORCE, FASTFORCE, SLOWSIMP, BESTSIMP and CLARSIMP
     retain the supplied claset, then retry unfinished goals with
     certified rule views in the supplied simpset's form. The retry
     shares one budget and preserves the original rule role and support. *)
  val CS_AUTO_TAC :
    {blast : int, depth : int} ->
    clasetLib.claset -> simpLib.simpset -> tactic
  (* Like CS_AUTO_TAC, but require a proof and enable the standalone
     closing search even inside a process_clasimp_args callback. *)
  val CS_AUTO_CLOSE_TAC :
    {blast : int, depth : int} ->
    clasetLib.claset -> simpLib.simpset -> tactic
  type force_slice =
    {candidates : int, applications : int, normalization : int}
  type force_schedule =
    {best : force_slice, tableau : force_slice, depth : force_slice,
     blast_depth : int, classical_depth : int}
  (* FORCE's engines (first-best, tableau, classical depth) take turns,
     each on its own slice of a budget: that of the call or, for the
     tableau when the call allocates its budget, one of its own.  Slices
     must be positive and double after each yield.  Engines keep their
     search state across turns.  A depth of 0 disables that engine. *)
  val force_schedule : force_schedule ref
  val CS_FORCE_TAC :
    clasetLib.claset -> simpLib.simpset -> tactic
  val CS_FASTFORCE_TAC :
    clasetLib.claset -> simpLib.simpset -> tactic
  val CS_SLOWSIMP_TAC :
    clasetLib.claset -> simpLib.simpset -> tactic
  val CS_BESTSIMP_TAC :
    clasetLib.claset -> simpLib.simpset -> tactic
  val CS_CLARSIMP_TAC :
    clasetLib.claset -> simpLib.simpset -> tactic

  (* AUTO_DEPTH_TAC, FORCE_TAC, FASTFORCE_TAC, SLOWSIMP_TAC, BESTSIMP_TAC
     and CLARSIMP_TAC with the given claset and simpset in place of the
     context's claset and clasimpset; each of those is its explicit form
     applied to the context's. *)
  val CS_AUTO_USING_TAC :
    {blast : int, depth : int} ->
    clasetLib.claset -> simpLib.simpset -> thm list -> tactic
  val CS_FORCE_USING_TAC :
    clasetLib.claset -> simpLib.simpset -> thm list -> tactic
  val CS_FASTFORCE_USING_TAC :
    clasetLib.claset -> simpLib.simpset -> thm list -> tactic
  val CS_SLOWSIMP_USING_TAC :
    clasetLib.claset -> simpLib.simpset -> thm list -> tactic
  val CS_BESTSIMP_USING_TAC :
    clasetLib.claset -> simpLib.simpset -> thm list -> tactic
  val CS_CLARSIMP_USING_TAC :
    clasetLib.claset -> simpLib.simpset -> thm list -> tactic

  val AUTO_DEPTH_TAC :
    {blast : int, depth : int} -> thm list -> tactic
  val AUTO_TAC : thm list -> tactic
  val FORCE_TAC : thm list -> tactic
  (* FORCE_TAC and CLARSIMP_TAC charging the given budget instead of a
     fresh one; exhausting it raises searchBudget.LimitReached, where the
     tactics that allocate their own budget fail. *)
  val FORCE_TAC_BUDGETED :
    searchBudget.budget -> thm list -> tactic
  val FASTFORCE_TAC : thm list -> tactic
  val SLOWSIMP_TAC : thm list -> tactic
  val BESTSIMP_TAC : thm list -> tactic
  val CLARSIMP_TAC : thm list -> tactic
  val CLARSIMP_TAC_BUDGETED :
    searchBudget.budget -> thm list -> tactic
end
