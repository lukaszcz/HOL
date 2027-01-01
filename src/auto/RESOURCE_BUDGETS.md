# Automation work budgets

A `searchBudget.budget` (`rules/searchBudget.sig`) meters the operational
work of one tactic invocation.  It is passed explicitly to every nested
consumer, and no consumer resets it.  It is not a diagnostic meter
(`searchWork` is), and it is independent of semantic depth bounds such as
BLAST or classical search depth.

## Model

- Three kinds of work: `Candidate` (something examined: a rule, fact,
  heap entry, alternative), `Application` (a committed step), and
  `Normalization` (rewriting, conversion and kernel replay).
- Each kind has an `int option` limit: `NONE` is unbounded, `SOME 0`
  rejects the first charge, a negative limit is an error.
- `charge` happens before the work it admits and raises
  `LimitReached (kind, usage)` at the limit.  `charge_many n` is `n`
  consecutive charges.
- `child parent limits` has its own (turn) limits and charges every
  ancestor as well.  A charge is rejected before any counter is written
  if any budget on the chain is exhausted.
- A reading or turn can recover from its own refusals. A trial against
  a caller's budget can meet a limit higher up the chain as well, but
  only on charges made through that budget. An independent cutoff in
  a wrapper is not a request to resume the search or try another reading.
  Recovery scopes share a log of refused charges per observed account;
  restoring a checkpoint restores the log, not the serial used by marks.
  A resumable engine must pass through the original usage record: its
  identity, not equality of the counters, identifies a refusal.
- `extend` adds to a finite limit (an unbounded one stays unbounded).
  Usage is never reset, so a yielded session resumes with its cursors.
- `charger` / `free_charger` adapt the budget to callback-style code.

## Charges

Each consumer charges C (`Candidate`), A (`Application`) and N
(`Normalization`) as follows.

- Literal fact insertion (`clasetLib.INSERT_FACTS_TAC_BUDGETED`) and the
  fact environment (`clasetFacts.create_with_charge`).  C: subterm
  scans, head and type matches, duplicate and support checks, fact
  classification.  A: admitted assumptions.  N: theorem specialisation
  and type instances, first construction of each schematic view.
- Classical first-best and depth search
  (`classicalLib.CS_FIRST_BEST_SESSION`, `CS_DEPTH_SESSION`,
  `CS_DEPTH_SOLVE_TAC_BUDGETED`).  C: heap selections, lazy child
  pulls, forward-rule premise scans, safe steps tried.  A: node
  expansions, safe steps made.  N: each kernel replay attempt.
- FAST, SLOW, BEST and DEEPEN can read a closed polymorphic implication
  backwards with the introductions of the call. FORCE, FASTFORCE,
  SLOWSIMP and BESTSIMP share this trial on their first reading, within
  the budget of the call. A miss restores their checkpoint. Only the
  supplied rules participate in the backward search, at most four,
  with at most two premises apiece. With plain implications instead,
  an antecedent can witness a cited existential premise. This needs
  depth three and the active existential introduction. C pays for the
  live rule inventory and comparisons; A and N cover specialization
  and composition. Both paths use the same limits.
  Depth is at most four and respects FORCE's classical depth.
  The trial has at most 2,048 C, 48 A and 2,048 N. C covers term, type
  and rule scans, including each attempted introduction. A and N cover
  opening suspended binders, reading markers, setting up and expanding
  nodes, each rule attempt (including specialization), grounding,
  replay and validation. C and N reserve further walks of each term for
  its binders and shape checks. Each expansion and grounding prepays
  another N per input node for growth. No alternative is resumed.
- Safe passes (`classicalLib.CS_SAFE_TAC_BEFORE_SEARCH`,
  `CS_CLARIFY_TAC_BEFORE_SEARCH`).  C: steps tried.  A: steps made.  N: the
  growth of the goal, for these steps and for those of the searches: a
  step at a goal grown to n times its first size, or n times 100
  constants and variables if that is more, costs n - 1.
- Constructor-distinctness lookup (`clasetLib`).  C: each constructor
  pair not yet derived.  Derived pairs stay cached in the claset and
  cost nothing later.  A lookup at a rigid type variable derives no
  pair; one at a type metavariable covers every datatype.
- Aesop (`aesopLib.CS_AESOP_SESSION`, `aesopSearch`).  C: forward-rule
  premise scans, introduction/elimination-major attempts,
  rendered-tactic and multi-step alternative pulls.  A: committed safe
  rules, installed unsafe alternatives.  N: each normalisation-rule
  scan.  Work inside a rendered tactic's callback is the callback's own.
  The session applies every rule with its budget's `charger`, so rules
  from the `aesopRule` builders are charged as claset rules are; an
  unbudgeted search applies them with `free_charger`.  The rule source
  receives the budget for candidate retrieval.  After ordinary exhaustion,
  searches with choice recovery pay one C per pending goal checked, one
  per tree goal when rebuilding the queue, and one per pull of a retried
  assumption or contradiction closer. Retried eliminations pay for their
  majors as usual. The simplifications of a search are not charged to
  that budget: see "Aesop's simplifications".
- BLAST (`tableauLib.CS_BLAST_DEPTH_RESUMABLE`).  C: scan and
  unification checkpoints.  A: committed tableau transitions.  N: term
  normalisation, equality substitution.
- Order (`orderLib.ORDER_ss_budgeted`, `orderSolve.prove_using_budgeted`
  with contexts from `orderData.contexts`).  C: theorem and conjunct
  classification, relation grouping, axiom lookup, graph scans,
  reachability.  A: derived rules, chained edges, closures.  N: context
  and fact reduction, conjunct splitting, goal reduction.
- Linarith (`LINARITH_TAC_BUDGETED`, `CFG_LINARITH_TAC_BUDGETED`,
  `SIMPLE_LINARITH_TAC_BUDGETED`, `LINARITH_PROVE_BUDGETED_IN`,
  `LINARITH_REDUCER_BUDGETED`, `LINARITH_ss_budgeted`).  C: coefficient,
  atom, row, disjunction and case scans; the budgeted reducer charges its
  question and each context theorem only after the arithmetic
  applicability check.  A: row-pair eliminations, disequality branches,
  search nodes.  N: decomposition, row construction, preprocessing,
  augmentation, justification replay. Before the native component
  search a fresh query can try rows on operands hidden by a registered
  split, including an alternate comparison across a projection. This
  local proof has a ceiling of 65,536 C, 2,048 A and 4,096 N within
  the same account. That accommodates the two-carrier bounds with
  nested splits (about 50,000 C, 1,100 A and 1,700 N), while cutting
  off larger cross-products. The ceiling applies to unbudgeted calls
  too, so a failed alternative always means the same thing. A caller
  cutoff is not a failure to cache; a local cutoff goes on to the
  original search. Neither refunds work.
  After both answers of a decision or all ordinary solver attempts
  fail, the same ceiling applies per question to a negated comparison
  on hidden operands or a bound implied by one local equation on an
  augmented atom. This has separate answer tables, by registry, splits
  and reached local statements. C pays for row and support scans and N
  for replay on the current rows, including on a hit. Cutoffs are not
  stored as misses.
  Once per full arithmetic tactic invocation, on the first exhausted
  leaf outside speculative branches, two opposing bounds can transfer a
  predicate. C pays for literal, predicate and hypothesis scans, N for
  decomposition and proof replay. The ordinary arithmetic charges and
  disequality limit apply to refuting the excluded equality.
  Remaining siblings have to close during flattening, without search.
  The installed solver uses the same ceiling for a direct order test
  on normal operands. It can also try one round of atom facts after
  a miss, or to replace an answer needing extra hypotheses. In the
  latter case it stops at the remaining allowance. Only completed
  answers on statements are shared, separately from the native cache;
  the current premises pay for discharge even on a hit.
  With only order-neutral extensions and no extra splits, the budgeted
  solver and reducer can reject forests of natural variable comparisons
  during admission. With supplied facts they check the disjoint components
  separately (C per row reversed and per question and row checked).
  One native, context-free, unconditional proof can fund one instance
  check on a later miss in that installation, capped by the C it spent.
  C covers both binder-free terms, ground types, names and substitution
  lookups; a hit pays 1 A for INST and 1 N for conversion. The extra
  component and instance checks restore a checkpoint on miss or cutoff,
  before any proof or cache update. Replay cannot fund another probe.
- Clasimp child-first traversal (the `charge` of a
  `Traverse.child_first_policy`).  N: each traversal step, one of them
  for each decision procedure asked about a term.  Whether a read
  statement waits at the term is looked up in the last one's.
- Clasimp witness subgoaler (the budgeted form of
  `clasimpLib.witness_subgoaler`).  C: each context-theorem match.
  A: each proof construction.  N: each condition and its replay.
- Installed membership equations (`x IN A ==> f A = g x`). The existing
  simpset inventory flags this declaration shape. After ordinary viewed
  simplification, the optional reading spends at most one witness share
  (10000 C and 10000 N) per residual goal, including traversal. C and N:
  each declaration, fact match, active handle and name check. N also pays
  for the two guarded instances. The native solver still has to discharge
  each guard. A: validation. C: the conclusion, each hypothesis and each
  support comparison. As for other optional proofs, a miss or cutoff
  restores the checkpoint and keeps the ordinary result.

## Resumption

- Classical first-best keeps its heap, visited set and partially
  consumed child sequence across a yield; a pull cut off inside an
  expansion is not charged again on retry.  A candidate awaiting replay
  survives a `Normalization` cutoff.  The depth session keeps its lazy
  cursor and pending candidate; initial safe saturation may repeat.
  After a cutoff among later safe steps they are made again, but charged
  only once.  A cutoff inside a constructor-pair lookup keeps the pairs
  derived so far.
- Aesop resumes only a `Candidate` cutoff taken during a rule scan or
  scheduling recovered choices; other cutoffs are terminal. A change of
  the tactic-rule registry generation restarts the search under the same
  budget, so repeated work is charged again.
- BLAST: `CS_BLAST_DEPTH_RESUMABLE` keeps trail, branches, script,
  rule cache and backtracking handlers across turns.
  At each depth a second search opens the unsafe formulas in the other
  order, by turns with the first.  It charges nothing to the budget: it
  makes one step for four of the first.  When the first has failed, the
  second goes on until a branch is more than 2500 steps away, those not
  counted that closed the other branches of a safe step.
  If it finds no proof, a third search has as many steps: it opens the
  goal's own assumptions the last one first, and what comes from them as
  it comes.
- Order and linarith are one-shot: extending the budget permits a retry,
  not a resumption.

## FORCE schedule

`FORCE_TAC` interleaves classical first-best, BLAST at
`blast_depth` and staged classical depth search up to
`classical_depth` (`clasimpLib.force_schedule`, defaults 8 and 4).
`forceScheduler.run` offers one turn per round to each live engine.
Each engine runs on a `child` budget with its own slice; after a yield
the slice is added to the child's limits and doubled for the next turn.
The default slices are 100000 candidates, 500 applications and 5000
normalization for BLAST, whose steps are the cheapest, and 5000, 500 and
500 for the other two.  BLAST's budget is a child of an allowance of its
own (`tableau_limits`: 1000000 candidates, 10000 applications, 100000
normalization), one for all the goals and readings of the call, and
BLAST drops out when that is spent.  What it spends on a goal that one
of the engines proves is given back.  It is left out on a goal on which
it has failed with the same claset, since the simpset's views, with
which the goal is tried again, do not concern it.  The budgets of the
other two are children of the invocation's.  When its limit is reached,
it is extended for one last turn of the depth search (`last_depth_turn`:
5000 candidates, 50 applications, 10000 normalization, simplification
included).  Then both drop out, BLAST goes on alone, and if it finds no
proof the limit propagates as `LimitReached`.  Under
`FORCE_TAC_BUDGETED` BLAST's budget is a child of the caller's as well,
and there is no last turn.
Simplification inside the search wrappers is atomic: it charges the
invocation budget, not the slice, so a small slice cannot restart it.

## Aesop's simplifications

`clasimpLib.search_simp` meters them in `Normalization` units, with these
numbers:

- 10000 (`goal_allowance`) for a goal in the normalisation.  Where that is
  more, a goal has 44 for each of its atoms and abstractions, or twice
  what a simplification of this search that needed more than 10000 and
  changed its goal took for each.  A simplification that rewrites
  nothing takes 22 (`reading_units`) for each, measured on goals of 350
  to 3700 of them.  A goal that needs more is left as it is there.  Of
  422 simplifications on our goals that take 3000 units or more and end,
  75 take more than 10000, and no proof is lost when those are left for
  the late rule.
- 10000 alone for a goal made only of parts of one that was cut off, or
  whose simplification took more than 10000 in vain.  The same for one that
  has all parts of a goal for which 1000000 was too little in the same
  call: what it has beside them may contradict them.
- 1000000 (`normalization_limit`) at once for the first goal of a search,
  if its allowance was too little and the goals that the next safe step
  splits it into, but for those that are closed at once, would repeat the
  work: what they share needs more than 10000 alone, or one of them is
  split again.  Not where the goal has all parts of one whose
  simplification took more than 10000 in vain in the same call: that goal
  waits for the late rule.
- 1000000 for any other goal that was cut off when it is simplified
  again, once, by a rule that comes after the others, when the search
  would come to a goal of half its success (`aesopRule.RLate`).
  Where another rule made the goal from one that still waits for this rule
  too, it comes only when the search would come to a goal of a hundredth of
  its success, or once the earlier goal has had the rule and is open.  A
  goal that still has all parts of one that was cut off waits for this
  rule, unless the total below is spent.  Each of `n` goals that the rule
  makes has an `n`th of the success of the goal it was given.
  `AESOP_SAFE_TAC` and `aesopRule.simp_rule` have no such rule and do it
  at once.
- 1000000 (`whole_budgets`) for all simplifications of a call that are cut
  off or in vain: they leave their goal as it was, or make several goals of
  it that are not smaller in all.  In the normalisation only what a
  goal takes beyond the 10000 counts, and the first goal of a search is
  free.
- 125000 (`search_reserve`) of that total at least for each search of a
  call, even when those before have spent it.  Two readings of the facts
  have up to two searches each.  Eight goals `Ci`, each from `Ai \/ Bi`,
  are proved in the last one, with 66000 to 94000 for each of them, after
  simplifications into 256 goals have spent the total.
- 3000 (`spent_allowance`) in place of the 10000 once that total is spent.
- When the last search of `AESOP_TAC []` fails, including at a search
  limit, a final logical conversion may recover an existential witness
  from the original assumptions. It requires a completed beta scan of
  those same formulas. It spends at most 10000 units of the remaining
  total, one per candidate or replay application. It runs outside the
  rule tree, not in safe, configured or resumable search.

So a call spends at most 1000000 units on long simplifications that
achieve nothing, in both readings of its facts together, 125000 more in
each search after the first, and 1000000 more on the first goal, which is
not tried again.  The rest is bounded by the goals it comes to: 10000 for
each before the total is spent and 3000 after, and 1000000 for each goal
that its simplification changes.

A simplification that spends its units and met a growing term is made
again with such terms cut, for as many units again.  Both count towards
the total, so the second can overdraw it.

## Clasimp invocations

- Public tactics allocate one budget per invocation: `FORCE_TAC`
  100000 candidates, 10000 applications, 100000 normalization; AUTO,
  FASTFORCE, SLOWSIMP, BESTSIMP, CLARSIMP, `asm_full_simp` and
  its safe and cascade forms 1000000 normalization, the rest unbounded.
  Spending it fails the tactic with `HOL_ERR`, except where a tactic
  can return progress already made. In particular, if AUTO's search or
  CLARSIMP's clarification or witness step spends the call's own budget
  after simplification, it leaves the simplified goals. The retry with
  growing chains cut still takes precedence; an unchanged goal still
  fails. The steps installed by `add_simp_wrapper` and
  `add_safe_simp_wrapper` allocate one per
  application, and spending it fails that step only.
  `FORCE_TAC_BUDGETED` and `CLARSIMP_TAC_BUDGETED` take a caller-owned
  budget and propagate `LimitReached` rather than failing.  A charge
  refused inside a side condition reaches them as a failed condition;
  they raise its `LimitReached` at the end, unless the goal is proved.
  The second reading of a call's facts (`clasetLib.closing_retry`) has a
  budget of its own (`reading_limits`), since the user has not asked for
  its search and most often there is no proof to find: 70000000
  candidates, 12000000 applications and 9600000 normalizations.  Each
  limit is two to three seconds of the work that charges it.
  - After a literal conditional reading fails, an invocation with its
    own budget may try a builder rule at the set named in the goal.
    Both attempts share one checkpoint and one witnessed allowance
    (10000 C and N). C counts history, exclusion, source, rule and
    hypothesis visits, term and type scans, binder opening work and
    the final support comparisons. A and N cover opening suspensions,
    generalisation and specialisation, two discharges and acceptance.
    N also counts the pure traversal. A miss restores the checkpoint
    before ordinary simplification.
  - Candidates limit the tableau, in BLAST_TAC and in AUTO's searches.  It
    charges what it does in a turn, for all depths together.  Most proofs
    we know need less than 500000. In its own second reading BLAST_TAC
    can factor a common implication premise out of a conjunction proof.
    As for witnessed rewrites, the trial has 10000 candidates. C counts
    expanded term and type nodes, declarations, formula visits and index
    operations. A counts logical steps; N counts assumptions, eta
    conversions and step replay. A miss restores the reading checkpoint
    before ordinary search. Without factoring, the examples described
    at AUTO below took 3273570 candidates for six and 42800326 for eight.
  - Applications limit the classical engines, which have no limit where
    the user asks for them.  They charge three for each unit of work, so
    they have 4000000 units.  That is the work of each step (see below)
    and a quarter of the size of the whole state, as much each time a
    depth-first search goes back to a state for another alternative, and
    30 units for each rule tried, also where it does not apply.  A unit
    is about half a microsecond.  FAST_TAC needs 1027593 units to prove
    equiv_class_eq from itself, and 1303456 where the assumptions are six
    disjunctions.  With nine disjunctions it has not found the proof after
    30000000.
  - FASTFORCE, SLOWSIMP and BESTSIMP charge two for each unit, so they
    have 6000000.  A step costs 1000 units more, since the simplifier
    looks at the goal in each, which takes about half a millisecond also
    where it changes nothing.
  - AUTO charges two for each unit, so all goals of its reading together
    have 6000000 units.  A safe step costs four times its work, but of
    the size of the state only the 64th part of the number of its goals.
    So the reading ends also where each goal is easy and they are very
    many.  With facts (?x. P x) /\ (?x. Q x) ==> R i, one for each
    conjunct R i of the goal, AUTO needs 858444 units for five, 3629468
    for six and 17662828 for seven, which it does not prove.
  - Normalizations limit the simplifier.  One takes it some four
    microseconds and counts for at least 16, so there are 600000 of them,
    and for more where the reading could otherwise make more than half of
    those the call may make: for 192 in FORCE_TAC.  They are charged
    beside the budget of the call.  AESOP_TAC charges none: its limits
    above are for both readings together.
  - In the tactics that simplify, a goal of the reading has only 1500000
    applications and 150000 normalizations (`goal_applications`,
    `goal_normalizations`), and each goal closed gives the next as many,
    up to the limits above.  A reading that finds no proof mostly spends
    all it has on its first goal, while AUTO splits ten cited implications
    into a thousand easy goals and needs half of the applications for them
    together.  For one goal the dearest proofs we know take 609280
    applications, FASTFORCE_TAC's where the assumptions are six
    disjunctions, and 146000 normalizations: a rewrite whose condition
    names a variable of its own, tried at twelve goals each larger than
    the one before.
  A call that spends one of these limits, or its own budget, in the second
  reading loses only the proof that reading might have found: it answers
  as the first reading did, with the goals it left or with failure.  So a
  fact whose insertion is needed does not prove the goal then.  Where the
  user inserts it with ASSUME_TAC, only the call's own budget holds.
  Most calls with nothing to find end within three seconds.  The relation
  inductions take longest, since a normalization takes twice as long
  there.
  AUTO's search for a goal of that reading, tableau and classical
  stages together, has an allowance of its own, which is not charged to
  the call: 10000000 candidates, and FORCE_TAC's 10000 applications and
  100000 normalization units.  It is part of the reading's budget.
  Spending it ends the reading in the same way, as does any goal that
  stays open, so at most one allowance is spent in vain.
  A marked rule may use a hypothesis absent from the caller's goal.
  Before leaving a branch that search proved, AUTO can discharge such
  a hypothesis there, along implications between predicates applied to
  the same arguments or by a projection in the working simpset. No
  reducer is run again. All branches and views of an AUTO call share
  at most 10000 candidates, applications and normalization units apiece
  for these proofs. C pays for declarations, assumption and term scans,
  types and index lookups; A for implications and projections used;
  N for specialization, conversion and proof reconstruction. The charges
  come out of the call, or of the goal's allowance in a closing reading.
  A refusal ends the attempt without undoing completed discharges or
  returning charges. Unproved hypotheses remain on the result. A
  callback that has sliced its reading's budget retains that slice for
  ordinary search and its continuation; AUTO makes no extra cuts there.
  In an unsliced reading AUTO uses only the work left above one full
  goal's allowance, so that another goal can still have that allowance.
  When a witnessed rewrite is supplied, standalone AUTO can keep the
  last theorem its ordinary search proved. If a closing reading leaves
  just that conclusion, require the original facts to be closed: their
  insertion could otherwise add hypotheses after validation. Check the
  theorem's hypotheses against the remaining assumptions and those of
  the reconstructed proof against the inputs to that reading. Use the
  call's witness share (C for facts, hypotheses and comparisons) and
  one application for the validation. No search, rule or rewrite is
  repeated. A miss restores the checkpoint; a growth retry discards the
  proof with the work refunded. Detected counted rewrites, controls,
  wrappers and callbacks preclude this reuse.
  In the reading that can leave goals, each classical stage of AUTO uses
  DEEPEN's schedule for loose steps (`clasetSearch.depth_schedule`).
  Splitting a formula about an unknown predicate can make almost every
  rule applicable. The stage defers such steps, then tries one per path
  and finally the full search, subject to DEEPEN's work limits. All passes
  keep the stage's depth, alternative orders and the same call budget.
  The closing reading keeps its budgeted depth search.
  In the ordinary reading, where AUTO's tableau and classical stages have
  failed on a goal and the tableau was cut by its depth, the tableau goes
  on at greater depths.
  All these searches of a call share one allowance, which is not charged
  to the call: 1000000 candidates, 10000 applications and 100000
  normalization units (`deeper_allowance`).  The call has all of it after
  132000 normalization units of its own and a proportional part of it
  before.  What a search uses beyond the part earned and not spent comes
  out of a pool of the call as large as the allowance (`deeper_pool`), and
  a search has at least the part for 29040 units, 220000 candidates, as
  long as the pool lasts.  A search that proves its goal uses up nothing
  of either, so a goal that needs up to 220000 candidates is proved alone
  and beside any number of others that are proved; whether one that needs
  more is proved depends on what the call has earned and on its other
  goals.  A goal met again is searched again if the tableau at AUTO's own
  depth did something else on it than before, as it does with a rule that
  has become usable, or if the search may now go on for longer than the
  earlier one.  With the same claset and the same search statistics at
  AUTO's own depth, goals differing only by a renaming of free variables
  share a deeper search unless the next goal has a larger allowance of
  the kind that stopped the search.  The renaming fixes the variables of
  the rules' hypotheses.  A proof is instantiated for each goal whatever
  its allowance; otherwise the next turn resumes the shared search where
  its last turn ended.  AUTO's second view goes
  on with what the call has earned since.
  On a repeated depth the deeper tableau may reuse a completed cut
  without replay. It translates the input anew, requiring identical
  ordered formulas, rule lookups, poll counts and resident templates.
  A hit debits the exact C, A and N of the remaining traversal and
  reports its work, including alternate orders. On insufficient credit,
  tracing, suspension, replay, fresh names or cold templates it does not
  reuse that traversal. Uncached conversions of rules with hypotheses
  require the identical stated rule and no access to the goal variable
  map or canonical memo. At most one certificate is checked per depth;
  at most 64 are kept per call, each holding at most 256 dependencies
  and candidate entries combined.
  Before repeating ordinary search with transported facts, private AUTO
  can try introduction paths on the whole goal. The ground antecedents
  of closed transported implications are additional questions. Only
  proved answers enter forward search. An exact forward result can also
  answer an introduction premise without adding it to the vocabulary.
  This trial uses one witnessed share of C, A and N across all branches,
  including C for checking the simpset, facts and premises. Only a full
  proof is accepted; a miss restores the checkpoint and retries as usual.
  In a closing reading of the facts, standalone AUTO can also use the
  remaining allowance at a tableau depth cut. At the first such failure
  it tries introduction paths on all the goals left by simplification.
  If that fails, normal traversal continues. After the rule views have
  had their turns, AUTO tries to close the last saved list of residual
  goals, including siblings not yet reached.
  Inside `process_clasimp_args` AUTO skips both extra attempts, even
  for an empty argument list or a nested call with a different simpset.
  Closing a child can change which branch of `ORELSE` runs or how many
  goals reach `THENL`. Use `CS_AUTO_CLOSE_TAC` to opt in on a particular
  goal and require a proof. It does not rerun the callback or restore
  charges on a miss.
  Standalone AUTO with closed implications can prove siblings by
  matching. It can start after ordinary safe steps expose several
  copies of one existential. Only a proof of all but at most one goal
  is taken; with cited hypotheses, all goals must be proved. The branch
  discharger above can cut the hypotheses of the resulting proof.
  A miss restores both accounts. A hit can be reused on the same ordered
  list of sequents (C per comparison). The final trial on any remaining
  siblings after all readings draws on the same allowance. A growth
  retry rolls back the trial state together with its charges.
  This uses one witnessed share of C, A and N in total, at most half
  the remaining C for any one branch. C also pays for inspecting terms
  and the simpset. For both this and the transported-fact trial,
  goals may spell out an atomic predicate of a citation as a lambda.
  C pays for comparing against those predicates; other abstractions
  and binders in assumptions are not inspected. A and N pay for
  restating sums as successors with the installed conversions and
  discharging the actual citations. No callback or counted use is tried.
  Before a deeper tableau on each residual goal, AUTO follows matching
  introduction paths, sharing instances across branches but proving all
  premises in the current branch. Parameters local to the remaining
  premises can match the branch's assumptions together. The path search
  at each atomic goal has at most the witnessed share of candidates
  and normalizations:
  C for retrieval, premise scans, instance sizes, steps and assumptions
  examined, A per premise and for opening conjunctions, implications and
  existential premises, N for specialization, eta contraction, opening
  existential premises and replay. A path miss leaves the work charged.
  A path first grows towards the arguments of the assumptions. AUTO
  iteratively deepens on growth and equal-size moves away from those
  arguments, from the same share. It charges A per disjunct tried,
  projection or implication opened, and N for proving or discharging
  the resulting assumptions. Disjunction introduction accepts either
  kind of introduction; conjunctions and forward steps require the
  corresponding safe declarations. Opening an implication goal is
  structural. AUTO takes the direct consequences of the assumptions
  before deepening on the goal and outstanding antecedents together.
  A path through an introduction can also suggest a value for a local
  parameter, without relieving the path of any premise. Each visit to
  check a dependency of a cyclic miss costs C. Only tableau search charges
  both the goal and the deeper-search allowance. Proving
  the goal returns work only to the latter. If a sum spelling remains
  to try it goes before that tableau. The held search then charges
  its own goal for reinstating any inserted facts and their validation
  (C per fact in addition to the insertion charges).
  Siblings with the same conclusion can use a finished proof
  if they supply its hypotheses (C per lookup and assumption checked),
  but do not share continuations. As in tableau replay, the invocation's
  cited hypotheses can support proofs and rule steps.
  Before sharing, calls of the parity corpus that left goals open took
  12% to 14% longer for deepening, and any call at most some 25 ms and
  what it had earned.
  Both 132000 and 29040 count what a call is charged, so they have to
  follow a change of the charges, or the searches go less far or cost
  more.  They were 150000 and 33000 when the price above was measured.
  Then a simplification was no longer charged for the terms a procedure
  only looks at.  The parts that calls had earned at their deeper
  searches, printed before and after that change, were 0.88 of the
  former ones, so both numbers were multiplied by 0.88.
  The searches of FASTFORCE, SLOWSIMP and BESTSIMP, one for each reading
  of the goal and the facts, take turns (`searchTurns`).  There are two
  accounts, each with the normalizations of the call.  One is for the first
  reading whose search is still open: it has what the readings before it
  have left, as if the readings followed one another.  All else is
  charged to the other: the later readings, and the fair search that a
  depth-first one has beside it (`clasetSearch`).  A proof of the first
  search therefore takes no more normalizations for what is tried beside
  it, and a call makes at most twice as many.  When the second account is
  spent the first search goes on alone.  When the first is spent, its
  search goes on in turn with the others, with what the second still has.
  A search that has done less than 32768 units of work by then fails: its
  few steps are dear, and the others need what is left.  The call ends
  when both are spent.
  The first turn is 131072, and an expansion takes from it the size of the
  state and the number of the unknowns' values.  When the other readings
  have failed too, the searches stopped at the end of their turn go on
  where they were, with twice that each round.  This is for the first
  reading still open; the others have an eighth of its turns up to its turn
  of 524288.  Then they alone go on until theirs are as long, and all have
  the same from there on.  The dearest proofs known of a first reading take
  570000, all its turns together, and with equal turns they took up to 1.6
  times as long as when the readings followed one another.  A search whose
  steps have cost the same as an earlier reading's gets a quarter of each
  turn until they differ, and until then it has the normalizations back
  that the earlier reading made too, so that there is more left for what it
  does otherwise.
  An earlier search of the same goal may have spent its account within one
  expansion, mostly by one simplification that goes on for ever.  A reading
  that comes to that expansion by the same steps has a quarter of what is
  left for it.  If that is not enough, its account counts as spent, as if
  the expansion had had the rest too.  So a proof is given up in which a
  later reading needs more than a quarter there; none is known.
  The call has a second budget for the work of all its searches, 2000000
  units: safe steps need not end, and they spend no normalization.  This
  one is shared, as calls that end by it would take twice as long
  otherwise.  So a first search that needs more work than the others leave
  it is still cut short.  The work of an expansion is 50 units, the size
  of the goal it is at, the number of the unknowns' values and the number
  of goals (`classicalLib.cost_at`).  Of the safe steps in it, as many as
  the size of the state are 50 units each and take nothing from the turn;
  those after them count as an expansion does.  AUTO's and CLARSIMP's safe
  steps are not charged so.
  A rule about a set builder is also read at other sets, and its
  condition may be about a larger set each time.  A call whose own
  budget ends after it met such a chain is run once more, on a new
  budget, with the chain cut after its first larger set.
  Each goal's simplification without the simpset's views is first tried
  with such chains cut at the first larger set.  Where that cut one and
  left a goal, its charges are taken back, as are the uses it made of the
  call's counted rewrites, and it is made in full.  It is not tried where
  the simpset itself has a rewrite with a bound on its uses.
  The first simplification of such a try leaves the witnessed rewrites
  out.  Where one could have been tried and a goal is left, its charges
  and uses are taken back in the same way, and it is made with them, with
  at most 10,000 candidates and 10,000 normalizations.  Where these are
  spent, they are given back, the try goes on from the simplification
  without the rewrites, and counts as one that cut a chain.
  For a witnessed fact beside counted equations, unbudgeted CLARSIMP
  can first try the conclusion alone once, under the same 10,000 limits
  for candidates and normalizations. This trial uses the original
  counters. Only a proof commits the charges and the uses.
  Standalone simplification without controls, counted rewrites or a
  traversal limit may check for witnesses during the first pass. It
  never applies their equations in that pass. The checks together have
  the same 10,000 candidates and normalizations. If none can fire there
  is no need to repeat the pass. Otherwise the ordinary retry gets the
  work back, and may reuse misses independent of the omitted rewrites.
  If the checks crowd out the first pass, it runs again without them.
  The same limits apply when FASTFORCE, SLOWSIMP or BESTSIMP tries to
  close an existential with the witnesses its assumptions give. As for
  CLARSIMP, a remaining conjunct can be proved by safe simplification at
  the witness. That simplification comes out of the same share.
  After an unsuccessful turn (including a stopped one), FASTFORCE,
  SLOWSIMP and BESTSIMP can check a function suggested by a
  reflexive introduction. This uses the first reading's binder
  trial once, not another search. C pays for term, type and declaration
  scans. N pays for substitution and for exposing each suspended node
  (including the kernel type query at a binder). A and N pay for each
  proof operation. At most 48 applications are available. Only
  a complete proof is retained; a miss restores the checkpoint.
  Before simplifying, FORCE can try to prove a cited or assumed
  implication's existential premises from the assumptions. The first
  reading has one trial of at most 10,000 C, A and N apiece. C pays
  for term and type scans, rule lookup and premise comparisons. A and
  N pay for proof operations, including projections, specialization,
  case splits and replay. A miss restores the trial's checkpoint.
  At classical depth three or more, standalone FORCE can spend the
  balance on the last open goal after ordinary search fails. It can
  use existential premises here too, or specialize a pointwise citation
  whose premise is a declared universal introduction. C pays for live
  declarations and C and N for exposing terms and types. Only a complete
  proof supported at the root can replace the failure. No caller budget
  funds this second part of the trial.
  On a fact reading with a conditional equation, a standalone call can
  first try the branch's equations before simplifying. Each attempt has
  at most 10,000 C, A and N apiece. C pays for inspecting citations,
  matching guards, scanning terms and comparing local facts. A and N
  pay for each proof operation including the split and its replay.
  A miss restores the checkpoint; only a complete proof is retained.
  When standalone AUTO or CLARSIMP separates a recursive predicate,
  the first fact reading has one trial of at most 10,000 C, A and N
  apiece. C counts citations, term and type scans and lookup; A counts
  leaf proofs; N counts conversions and replay. Building an index of
  the ambient vocabulary costs a separate scan on the call's unbounded
  candidate account, capped at the normalization limit in nodes and
  entries. Only complete indices are cached. A miss restores the trial's
  checkpoint. A later premise reading can use the same closed proofs.
  The same limits apply when AUTO or CLARSIMP tries to refute the
  universal closure of an implication before retrying with transported
  facts. C counts variable and term scans, including specialization;
  the separate declaration scan checks for external hypotheses. N pays
  for specialization and construction, A for modus ponens. Only a
  certified counterexample can stop the retry, and only if a single
  residual remains: then only closure could improve on that result.
  For a non-equation, standalone AUTO without arguments can use the
  first root normalization for a single structural proof replay rather
  than trying a function-equation conversion. It pays the same one N at
  the same point, including on a miss. It delays that replay until the
  ordinary readings and numeric witness search have left goals. No new
  normalization is admitted then. The ordinary beta scan must already
  have covered the original sequent, at most two expanded atoms per
  candidate in a witnessed share. The trial costs at most 10,000 C and
  10,000 A. Charge C per goal, premise, declaration, attempted pairing,
  pair of source and target atoms (unpaired ones count too) and distinct
  type's nodes. Comparing sibling terms also costs C per atom unless
  they are shared. Before replay, charge A per logical operation, including
  projections, binder opening, substitution, AC, lifting and equality
  application, and per atom of each substituted body. The replay is a
  single attempt at the root, not one N per internal kernel operation.
  It neither invokes the simplifier nor borrows tableau resources.
  After its ordinary readings AUTO without arguments can also try the
  witnesses of a single remaining existential. Its own budget pays at
  most 10,000 candidates, applications and normalizations apiece, with
  no refund. The trial reserves candidate scans for opening the binders
  and ordering their conditions. It can ask linear arithmetic to prove
  natural bounds at the witnesses. Only the linear parts of the terms
  enter certificate search; the other atoms have names. The matcher
  assumes the bounds provisionally. Only when it has a whole witness
  proof does it replay the certificates, restore the atoms and discharge
  all the assumptions it added. These steps and any distribution in
  replay use the same share. The trial never uses an enclosing reading
  or a callback's budget. A miss or refusal leaves the original answer.
  When the inserted copies of facts are larger than the original goal,
  FASTFORCE, SLOWSIMP and BESTSIMP can also try safe simplification and
  safe steps without those copies, keeping the facts as rewrites. Each
  of the written and viewed rules gets one such trial per call, not per
  search turn. No trial is made with controls, counted rewrites or a
  traversal limit. Only a proof is kept; on a miss the share is returned
  and the search still has all the assumptions.
  When counted rules compete with witnessed equations, a search with
  its own budget can first use one such share to try just the equations
  once on the goal and its assumptions. A private search also tries
  this where modus ponens supplies a fact before simplification, without
  counted rules. This direct trial looks for one implied condition,
  charging C for premises, equations and each context entry tried to
  name the variables. In both trials, each modus ponens attempt and
  attempted rewrite costs a normalization. No counted rule is used;
  if the goal stays open the trial returns its charges.
  On a universal goal beside such counted rules, standalone AUTO can
  use a separate share of C, A and N to try the witnessed equations
  at the goal's parameter. C covers the rules, simpset, syntax and
  context scans. Each specialization costs A and N, even if unused;
  only the universal premises used count against the search depth.
  N also covers rewrite attempts, equality transport and generalization.
  Only a complete proof commits the charges.
  If both ordinary readings return the original goal, a single private
  commutation can instead supply its new spelling at a unique position.
  This drops the identity proofs; it does not restore a use or rerun the
  simplifier. It costs a share for the syntax, permission and source
  checks, one application and the normalizations for the law and proof.
  On a function equation, standalone AUTO can use one share before
  extensional normalization to prove a cited equation's premise
  pointwise with another citation. It requires the extensionality rule
  and an installed application law for composition. C pays for the
  term, type and inventory scans; A and N for specialization and proof.
  A miss returns the charges and leaves the ordinary readings intact.
  A marked membership rule can name a set witness before AUTO
  simplifies the set away. At depth two or more, with the tableau
  enabled, one share covers the rule and witness introductions and
  the proof of the remaining property from the installed application
  equation for set comprehension. C pays for term, type, context and
  source scans, A and N for specialization, conversion and replay.
  A miss returns the charges without committing to a witness.
  AUTO uses one such share after the first tableau fails. When a sum
  meets a successor, it tries the successor as an offset. Where a cited
  implication has loose type variables, the tableau can also take it
  backwards as an unsafe introduction. Both use the original depth,
  charging normalization for the conversion, applications for installing
  rules and the call's budget for the tableau. No subgoals escape: on
  a miss the trial returns its charges and the usual search continues
  on the original goal.
- That budget's `Normalization` charge is the child-first policy charge
  for the whole invocation: mutual simplification, search wrappers,
  extensional steps, FORCE's initial simplification and target
  restoration.  The order and linarith decision fragments of the working
  simpset are replaced by budgeted copies charging the same budget.
- Before transporting declarations on an order problem, standalone AUTO
  can test whether the original goal and a single citation admit separate
  interpretations of their operators. The test uses the same private
  trial as recursive predicate separation: 10,000 C for term and type
  scans and a separate index scan capped at 1,000,000 C. The inventory
  includes the arithmetic instances and their injections. Only complete
  inventories are cached, separately for the two tests. A miss restores
  the checkpoint; an omitted retry neither builds nor charges views.
- Rewrite LHS views and fact/rule transport have a private cap of 20000
  normalization units for each source or view.  A claset rule has the
  square of the size of its statement, if that is more and the call can
  spare it (see below).  A normalisation that ends rewrites the subterms
  and goes over what each rewrite leaves, so its cost grows that way:
  `LENGTH` of twenty numerals takes 43000 units at size 277.  The units
  are also charged to the caller's callback; exhausting the cap only
  rejects that view, while the invocation's `LimitReached` propagates.
  Every unit a rejected view spends is still charged. Once a rule has
  spent its cap, later ones have at most half as many units, with a
  floor of 20000. A small rule can expand and spend all 20000. Until a
  larger grant is exhausted, a call with its own budget can still give
  an ordinary rule its size allowance from what remains after reserving
  20000 for each later rule and half the original balance for search.
  When a call would have less than another 20000 left, the allowance
  after a cutoff drops to 1000 to leave some for search. After about
  fifty looping rules a view requiring more than 1000 may be lost.
  A rule that is itself a rewrite, or one direction of one, is
  transported in a simpset without it.  Such rules are transported last,
  as many as possible together in a simpset without the rewrites any of
  them leaves out.  One that is converted again, because a rewrite left
  out for another applied, is charged for its last conversion only.
  They leave the search half of the normalizations the call had when it
  began to transport its rules, though they may spend one source's
  allowance in any case.  Building their simpsets has an account of its
  own, of the same size but at least 50000: each costs 4 normalizations
  for each rewrite it replays, some 13000 with the default simpset, so
  FORCE builds three.  A rule for which either is too little gets no
  view, and the call goes on to search with the rules that have one.
  The budget of a `_BUDGETED` tactic's caller is charged for these
  simpsets as for the rest, with nothing kept for the search: the caller's
  number bounds all the work, and LimitReached tells that it is spent.
- The raw pass runs first; views are requested only if it leaves goals
  open, and the viewed pass shares the budget and the remaining
  `Once`/`Ntimes` allowances.  Building the cached ambient view tables
  is simpset derivation and is not charged to any invocation.
