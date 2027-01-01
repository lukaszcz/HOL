# Clasimp normalization

Ordinary HOL4 simplification keeps its parent-first traversal.  The
clasimp tactics (`asm_full_simp`, `safe_asm_full_simp`, AUTO, FORCE,
FASTFORCE, SLOWSIMP, BESTSIMP, CLARSIMP and their search wrappers) opt
into the passes below.  Work is charged to the invocation budget as
described in `../RESOURCE_BUDGETS.md`.

## Passes

- **Child-first traversal** (`Traverse.ChildFirst`,
  `simpLib.prepare_child_first`, `simpLib.GEN_GLOBAL_SIMP_TAC_CHILD_FIRST`
  and `_BOUND`).  A `Traverse.child_first_policy` is
  `{charge, keep_abstraction}`: `charge` runs before each step, and the
  subterms of a term are simplified before the reducers see it.
  Congruences still control descent and context.  Before descending
  into an application, a non-binder abstraction argument is
  eta-contracted unless `keep_abstraction` holds; simpLib's ETA
  conversion is guarded the same way.  Clasimp computes
  `keep_abstraction` from the (constant kernel identity, argument
  count) positions at which the rewrites in force take an abstraction
  argument (`position_policy`, `rule_abstraction_positions`), so no
  library theorem or client constant is named.  `Traverse.charge_only`
  is the policy that keeps no abstraction.
- **Mutual fixpoint** (`simpLib.GEN_GLOBAL_SIMP_TAC_CHILD_FIRST`,
  `xsimptac_config`).  Assumptions and conclusion are simplified until
  nothing changes (`asm_full_simp_config`).  `cascade_simp_config`
  disables implication rebuild and premise discharge, which would
  otherwise cycle with the safe cascade's negation and implication
  introduction.  Aesop's normalisation rule calls
  `safe_asm_full_simp`.
- **Weak conditional congruence** (`cond_weak_cong`,
  `weaken_cond_congruence`).  The condition is simplified; the branches
  are left to the case split (`split_ss`), so a recursive equation
  whose right-hand side is a conditional does not unfold without end.
- **Successors and sums** (`sum_reading`). The successor conversions
  can hide a summand from a rule or an unknown. If an offset or a
  successor summand occurs and the ordinary call has no proof, the
  original goal may be tried without those conversions. This is a
  closing alternative after both readings of the facts, not a pass on
  the residual goals. An offset only in the result of a conditional
  rewrite does not start it unless a sum occurs elsewhere in the goal,
  facts or rules. It keeps ignored assumptions out of the proof
  and does not recompile counted rewrites. For a closed universal
  clause with no arguments, standalone simplification can omit this
  closing retry if the default rules admit a countermodel. It checks
  the original clause and all sources of the default, including raw
  rewrites that changing the spelling could expose. An explicit
  extension or an unknown procedure keeps the ordinary retry.
  A supplied equation in the
  opposite direction, e.g. `ADD1`, can also close by safe simplification
  in the sum spelling before search (`preferred_sums`); failure restores
  the checkpoint.
- **Conditional predicate readings** (`with_read_conditions`). Where a
  supplied rewrite has a conditional reading at a set, a closing trial
  reads membership as application and builders as predicates throughout
  the rule, the conclusion and the available facts. This lets a premise
  meet a fact expressed in the other notation, even at the end of a
  chain. The trial uses literal facts (shared free variables stay fixed),
  and also their readings under the supplied unconditional equations.
  If that fails, a rule `D (f P) ==> E {x | P x}` can ask for the
  set `s` in `E s` before the literal reading fixes `P`. Only a guarded
  reading of the rule and a supplied unconditional `D (f s)` enable
  this trial. It generalises `P` on the original theorem (so not if
  `P` occurs free in a hypothesis) and gives the pure pass just the
  instance at `s` and its premise. It requires the builder and
  membership readings and the usual conditional subgoaler. This is a
  closing proof before ordinary simplification, not a call to user
  procedures. It needs no goal assumptions or classical steps.
  The pure simplifier uses the call's conditional depth. A final step
  to truth must be an installed rewrite. The trial uses the same share
  and checkpoint as a trial of witnessed rewrites. A failed trial gives
  the budget back and leaves no new goals or rules. Assumption controls,
  requirements, bounded rewrites and simpset limits preclude the trial.
  A side condition on a function can ask about the operator being
  rewritten at successively larger arguments. `rigid_conditions` uses
  an exact assumption directly. Where neither rules nor the context
  can act on the predicate, it leaves the condition to the solvers
  without expanding its argument. Unknown procedures, filters, user
  solvers and applicable counted rewrites keep the ordinary traversal.
  A private call on a single predicate can also leave a recursive
  question to the solvers where every rule for it just asks another
  question about the same predicate. Check the original citations,
  active rewrites and local facts, following predicate renamings. Any
  possible base case, even one on a different argument, rules this out.

  Standalone AUTO and CLARSIMP can also separate a closed recursive
  predicate from a compound goal. Check the vocabulary of declarations,
  rewrites and hypotheses. Each exposed occurrence must have a proof
  from the citations alone. An unrelated predicate may occur once,
  positively, with no occurrence in the citations. Keep the positive
  fact, including its ordinary simplification: the normalized fact can
  name a witness. Omit inserted copies of the recursive steps and leave
  the recursive condition on the base itself to the solvers. The step
  rewrites still serve nested conditions, including one in which that
  witness names the predicate. Explicit simpsets, controlled calls and
  callbacks do not use this separation.

  Where the premise calls the same operator under a different predicate,
  the `Walked` congruence used by witnessed rules can also keep arguments
  already in normal form here. It rechecks their context and dependencies
  and does not skip rewrites at the root.
- **Conditional witness subgoaler** (`witness_subgoaler`, and the
  budgeted instance a budgeted public tactic installs).  After the
  traversal's own recursion, a side condition left existentially
  closed is matched, condition by condition, against the context
  theorems and their conjuncts, with the other variables and types
  fixed.  Each condition is matched once, and then the matches are
  sought that agree on the witnesses.  The proof is built from those
  theorems; no witness is guessed.  Isabelle's solvers see whole
  premises only, so the conjunct split is stronger than Isabelle: it
  stands in for Isabelle's separate meta-premises.  A condition that is
  a strictly larger instance of an existential condition pending on the
  stack (the goal's assumption variables fixed) is simplified the first
  time, so a rule can discharge it, and not after that, which cuts a
  rule firing inside its own growing condition; it is still matched
  against the context.
- **Conjuncts in turn** (`conjuncts_in_turn`). The premises of a rewrite
  reach the simplifier as one conjunction. Try the smallest first: a
  failed base case can make simplifying a whole induction step needless.
  A part of the resulting term stays a conjunct until a rewrite of a
  conjunction takes it away. If a part cannot be taken the condition
  fails; if every part could be taken the whole condition is tried as
  usual. One arithmetic literal or a disjunction of two arithmetic
  literals can be left to the solver. The latter is a solver question,
  not a new reducer pattern. Installing just the `LINARITH` reducer
  does not request the `lin_arith` solver; removing the solver leaves
  the reducer in place.

  Look for matching operands in the simpset (including its aliases), the
  context, conversions and the bottom-up and witnessed rules. Count an
  operand kept on the right as still there. A flexible head that could
  match a conjunction can take any operand. Leave conditions intact for
  witnesses, counted rewrites, directives, unknown filters or procedures,
  unkeyed conversions, other solvers and congruences for conjunctions.
- **Conclusion stated by an assumption** (`close_by_parts_of_assumption`).
  `asm_full_simp` takes an assumption `?x. P x` apart, so it closes a
  conclusion whose witnesses its assumptions name, as above; of the other
  conjuncts it proves only equations between equal terms.
  CLARSIMP also tries the safe simplifier on those conjuncts. After one
  such goal remains unchanged it can simplify subsequent conclusions
  without simplifying the same assumptions all over again. Solvers and
  loopers still see the assumptions. A change or a possible rewrite of
  the rebuilt implication calls for the full fixpoint; counted rewrites
  and assumption controls always take the full path. The witness step
  returns a proof of the whole existential or leaves it alone.
- **Witnessed rewrites** (`witnessed_rules`).  A supplied rule whose
  right-hand side has a variable only its conditions bind is served by
  a reducer, in place of HOL4's rewrite to `T`, as Isabelle keeps it,
  unless it is cited with a bound on its uses, which HOL4 counts: at
  an instance of the left-hand side the variable is named by matching
  the conditions' conjuncts, one at a time, against the context
  theorems, each named conjunct being discharged from the context at
  once.  The type variables of the term are fixed in that.  A conjunct
  no context theorem has the shape of is simplified once, its variables
  still open.  Where the context names nothing, a
  conjunct `x = t` whose other side does not have `x` names `x` as
  `t`, and `g 0 = f 0` names `g` as `f`, as reflexivity does in
  Isabelle.  A name that makes a condition such as `!m. m < n ==> f m =
  g m` an equation of `f` with itself is not taken for the rewrite, which
  would only unfold `f`.  Ordinarily the rule rewrites only when one
  witness remains; with several, the rewrite to `T` of the whole
  equation, in either orientation, chooses.  Where that equation leaves a
  variable of the conditions open and the context names nothing for it,
  the conditions may hold for some value by simplification.  The
  right-hand side is simplified at once, and the
  rewrite is not made where the left-hand side comes back in the result,
  as it would be made again without end, nor where a variable that the
  conditions say nothing of is left in it.  If the conditions say
  nothing of the left-hand side, a larger instance of that side counts
  as the side itself: the rule would make a larger one still of it.
  Where something may end this, it does so once the call's work budget
  is spent: a conditional, a case or a connective that the rule has the
  instance under, or another rewrite that applies to a term the rule may
  still come to (`may_be_ended`).  Meanwhile the left-hand side is
  on trial and is not rewritten, and a cited rewrite with a bound on its
  uses waits until nothing is on trial.  What the rules make of a term is kept
  for the same context and side conditions, and serves again wherever the
  left-hand sides that it came to are on trial as they were.  An answer
  that a reading outside it cut short, by refusing a term that was being
  read, serves only within the same readings, and one behind a cut chain
  of readings only while chains are being cut in the same way.  A
  condition of such a
  rule counts for the simplifier's limit on nested conditions and is
  refused while the same one is being asked; an answer behind such a
  refusal serves only below the same conditions.  One that is to name a
  witness is also refused where it repeats one above it for a variable
  that is new since.
  In a reading that inserts the rule as an assumption, whose other
  rewrites are left out, the reducer still serves it.
  The first simplification of a goal is tried without these rewrites
  and made again with them, within a share of the budget, where that
  leaves a goal and one was there to be tried (`with_witnesses_last`).
  In that share, any witness can serve if it proves the whole goal.
  A witnessed fact inserted as a premise can itself use up a counted
  equation. Before the first reading, CLARSIMP may try the counted
  equations alone on the conclusion. This can only close a goal. It
  keeps the actual compiled bounds and declines if substitution could
  put an operand under a nontrivial congruence.
  Conversely, a counted rewrite can hide the name a universal premise
  supplies. Before using it, AUTO can specialize universal assumptions
  at the fresh parameter of a universal goal. It tries the supplied
  witnessed equations with a single direct condition on the goal body
  and checks for a matching premise. The eliminations used must fit
  the search depth. This private trial returns only a whole proof;
  otherwise the ordinary reading retains its budget and counted uses.
  A universal in the context need not stop an open condition being
  simplified to find one. If the choice leaves goals or spends the
  share, the ordinary pass gets back its budget and counted rewrites.
  No cached answer that depends on the choice serves that pass.
  A term that one of them makes is walked anew, and what is nested in it
  with it.  So a traversal that tries them remembers which terms it found
  in normal form, with what the finding depended on, as for an answer,
  and the congruence for `Walked` keeps it out of such a term.  A simpset
  with a limit on its rewrites, or without a subgoaler, remembers none.
- **Assumption orientation** (`assumption_orientation_ss`).  Rules with
  hypotheses, as assumptions make, are oriented as Isabelle's
  `orient_rrule` orients them: one that is not a usable rewrite as
  stated is reversed, or made a rewrite to `T` when neither direction
  is; a permutative one is kept.  An assumption turned round that states
  a rewrite the call cites does not undo that rewrite.
- **Assumed emptiness** (`assumed_emptiness_ss`).  An assumption rule
  `x IN A = F` whose item is schematic also rewrites `A` to `{}`, as
  Isabelle's `all_not_in_conv` turns the assumption into `A = {}` and
  rewrites with it; `A` is neither `{}` nor headed by a schematic
  variable.
- **Permutation instances** (`permutation_instances`).  Before unsafe
  simplification, a permutative rule among the goal's assumptions
  (where supplied facts are inserted) is instantiated at each matching
  redex of the goal, its conditions are discharged from the
  assumptions, and the instance is added bounded by the number of redex
  occurrences.
- **Bottom-up reducers** (`[iff_bottom_up]`, `[simp_bottom_up]`).  The
  declarations are installed in `srw_ss` as one low-priority
  higher-order rewrite reducer, the `clasimp-bottom-up` fragment, which
  is offered a term only after the ordinary rewrites leave it alone; the
  fragment is replaced when the declarations change. Conditional
  equations use the traversal's solver, depth limit and term order.
  They require an empty rewrite-condition stack: their operands have
  already been simplified, and retrying failed comparisons in each
  enclosing comparison can take exponential time. Supply terminating,
  unbounded equations whose left side determines all parameters.
  `normalised_subject_fragment` is the same reducer for rules supplied
  to one invocation (used by the parity benchmark recipes).
- **Layer-only rewrites** (`[clasimp_simp]`).  The declarations are
  installed in `clasimp_ss` as the `clasimp_simp` fragment, on top of
  the bottom-up layer, and never in `srw_ss`, so a plain `simp` of a
  descendant theory does not meet them.  A declaration is withheld from
  an invocation whose other rewrites undo it: normalising its right
  side with the simpset less the declarations, plus the supplied
  rewrites, gives a term with an instance of its left side, or spends a
  rule view's allowance.  The same withholding applies to aesop's
  simpset, which carries the layer too.
- **Extensionality** (`extensional_normalize`, `with_extensionality`,
  `reads_as_membership`).  A function equation at the goal boundary,
  under leading universal quantifiers and implications, is read
  pointwise: as a membership equivalence where a side is headed by a
  constant the simpset states membership facts about
  (`membership_heads_of`), otherwise with `FUN_EQ_THM`.  Each step
  strips one arrow; nested equations are not entered.  The step stands
  down where a rewrite of the invocation states the reading
  (`states_a_reading`).  AUTO and FORCE apply `extensional_normalize`
  before simplification and the pointwise step after it; FASTFORCE,
  SLOWSIMP and BESTSIMP apply only `extensional_normalize`; CLARSIMP
  and the safe cascade take neither.
- **Rewrite LHS views** (`update_lhs_view_table`,
  `make_lhs_view_cache_of_base`, `working_simpset`).  An ambient or supplied
  rewrite gains a kernel-certified view whose left-hand side arguments
  are in child-first normal form; the original stays installed.
  Unchanged, joinable, renaming-unstable, limited and unsupported
  derivations yield no view (`lhs_view_rejection`).  Only surviving
  ambient rules reduce a view; supplied rules contribute abstraction
  positions but are never reducers.  Views are derived in the
  simpset's own fragment order, so a decision procedure sees the
  rewrites added after it as context, as it does at goal time.  Tables
  are cached and updated incrementally from dependency footprints: a
  changed, added, removed or reordered rewrite makes stale the entries
  whose footprint its left-hand side reaches.  Every visited term was
  offered to the simpset's procedures with its rewrites as context, so
  a changed rewrite a procedure reads also makes stale the entries
  whose footprint reaches the terms the procedure's declared reads
  name (`declare_context_reads`; relational procedures read the
  theorems of their relation).  Where a procedure fragment declares no
  reads -- the order procedure, for now -- any change of rewrites
  rederives the whole table.  The bottom-up layer and PMATCH
  simplification read nothing.
- **Converse suspension** (`make_supplied_converse_cache`).  An
  unconditional ambient conjunct that reverses a supplied rewrite in
  one parallel step is suspended for that invocation only; its
  siblings and the supplied conditions remain.
- **Fact and rule views** (`clasetFacts`,
  `clasetLib.with_invocation_fact_env`, `fact_consumer`).  The
  invocation's fact environment keeps each original theorem, its
  support, fixed parameters and source ID.  Safe consumers insert
  literal facts; search consumers declare implications as unsafe `Dest`
  rules from lazy schematic views and insert the rest; tableau consumers
  also get a safe introduction view of plain facts with loose types.
  A claset rule's view is kept with the LHS views (`kept_transports`),
  beside the work it took, simpsets built without some rewrites
  included; each call that uses it is charged for that.  A call whose
  own rewrites or [arith] facts may change it derives it anew.
  Linarith inserts literal facts.  Order matches theorem views at
  relation sites.

## Contract

1. Congruences decide which children are visited and with which local
   assumptions; conditional branches wait for the split stage.
2. Under a clasimp tactic, permitted children are simplified before
   the parent is offered to rewrites and reducers.  A rewrite is also
   offered in its child-first LHS view, and supplied rules keep
   precedence over attached ambient views.
3. Conditional rewriting obtains witnesses only by matching context
   theorems; fixed parameters and theorem hypotheses stay support.
4. A permutative rule rewrites by the term order; a grounded instance
   whose conditions are discharged from assumptions is bounded by its
   redex occurrences.
5. Extensionality is a certified step at the goal boundary only, never
   part of a safe-only tactic.
6. Immediate ambient converses of a supplied rule are suspended.
   Longer rewrite cycles end with a typed `searchBudget.LimitReached`
   on `Normalization`; the exception propagates out of the traversal
   unchanged and is never read as a failed or finished step.
7. Public tactics run a raw pass first.  Views are requested only if it
   leaves goals open; the viewed pass continues the residual goals with
   the same budget, policy and remaining `Once`/`Ntimes` allowances,
   and a view never grants fresh rewrite uses.  If work is still open,
   facts and claset rules are transported through certified views and
   the tactic is retried with the originals installed; transported rules
   keep their declared role, and a safe consumer gains no unsafe rule.
   A view that is, up to eta, what the claset has the rule as
   (`restates`) is none.  Where no rule has a view, a call that leaves
   goals still makes the retry if a `Once`/`Ntimes` allowance is used up:
   it goes without that rewrite.

   With one goal left after the fact pass, a retry with claset views
   would have to prove the whole sequent to improve the result.
   Standalone AUTO can omit this retry for a universally quantified
   order problem with a single citation. It checks whether giving
   undeclared operators different interpretations satisfies the citation
   and falsifies the goal. For instance, a cited `P (G x)` can hold for
   every `x` when `G` is constant and `P` accepts just that value. This
   does not establish `P (H x)` for an independent `H`. Similarly, a
   projection law for `G` need not hold for `H`. The test concerns only
   the available rules, not definitions outside the tactic's inputs.

   This requires an inventory of the actual declarations and procedures.
   A conversion's input pattern does not constrain its output. Unknown
   fragments, external hypotheses, unannotated arithmetic instances and
   controlled or shared calls retain ordinary transport.
