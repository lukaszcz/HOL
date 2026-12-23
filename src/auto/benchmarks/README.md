# Automation parity benchmarks

This directory measures `src/auto`'s tactics on goals translated from
Isabelle/HOL proofs, each run under the HOL4 counterpart of the
Isabelle method that proved it.  What is measured, the definitions of
the reported categories, and the results are in the report
`genparity.exe` writes (see Running); this file describes the harness.

## The corpus

A corpus goal (`benchLib.source_goal`) records a HOL4 statement, the
Isabelle method string that proved it, its provenance (Isabelle file,
line and commit), and whether it belongs to the routine selftest subset.
The goals live in the `bench*Corpus.sml` and `bench*.sml` files; the
constants and lemmas they need are in `parityTranslationScript.sml`.
`benchClassical`, `benchSets`, `benchListMap` and `benchLinarith` are
the four families.

A goal has no recipe or exclusion field: `benchDerive.prepare` derives
both from the method string, the goal and its provenance, so a goal
cannot be handed a fact its source proof did not name.

- `benchRecipe` parses the method string.  A string it does not
  understand is an error, never a fallback to a bare tactic.
- `benchTactics` maps each Isabelle method name to a `src/auto`
  tactic; an unmapped method raises.  `linarith` stands for
  `LINARITH_TAC`.  `presburger` stands for cooper.ML's pipeline: the
  facts as antecedents in their order, `SIMP_TAC bool_ss` with the
  method's `add:` rules and without its `del:` rules, then
  `intLib.COOPER_TAC`.  `arith` is
  `LINARITH_TAC` falling back to that pipeline and takes facts only.
  An argument either method has no place for is an error.
- `benchNames` maps each cited Isabelle name to HOL4 theorems.  It is
  keyed by the citation alone, never by goal.  A citation resolved
  `[OF assms]` is supplied at the instance the goal's leading
  antecedents determine; one with `[of ...]`, `[where ... for u]` or
  `[OF rule]` at the instance its terms and rule write, its goal
  variables taken at the citing goal's types.
- `benchAmbient` supplies the ambient context an Isabelle method reads
  without naming it: the translation's definitions Isabelle's simpset
  carries, results it declares `simp`/`iff`, rules it declares
  `intro`/`elim`/`dest`, and class facts.  A class fact is what
  Isabelle holds about a type class, stated on the structure the
  translation makes the class's premise (`WeakLinearOrder le` for a
  `linorder`): a subclass inclusion (Groups.thy:293, `AbelianMonoid g
  ==> Monoid g`), or a class fact declared `simp`/`iff`/`intro`
  (Orderings.thy:208 `order_refl [iff]`, stated `WeakLinearOrder le
  ==> !x. le x x`, and Orderings.thy:228 `less_irrefl [iff]`, stated
  `StrongLinearOrder lt ==> !x. ~lt x x`).  A premise of a class whose
  facts are carried is the goal's sort: `benchLib.run_goal` fixes it
  with the goal's parameters, and a class fact is declared at each
  premise of its class the goal states, under Isabelle's attribute
  (`benchLib.at_class_premises`): `[WeakLinearOrder le] |- !x. le x x`
  as `iff`, a rewrite to true and a safe introduction headed by the
  goal's own `le`.  An `AbelianMonoid` premise is not fixed: the
  translation states it in a conjunction with `g.carrier = UNIV`
  (`set_L994_image_add_0`), and only the inclusion is carried for
  it.  Every simp knows the sort, by its form
  (`benchLib.sort_rewrites`): one that reads the goal's assumptions
  reads it there, and nothing rewrites it; one that reads none of them
  takes it as a rewrite (presburger's, and blast's pass and the
  normaliser of its facts).  Every such fact of
  the classes the premises render is carried; `benchAmbient.sml` lists
  those left out and why.  The kind was approved by the owner on
  2026-12-18 ("Ambient class facts"); declaring the facts at the sort
  is the coordinator decision of the same day, superseding their first
  form as unsafe destruction rules on the premise, which grew the
  search and slowed `list_L7752`.  Each is dated at its class
  declaration like any other ambient result.  `benchIsabelleAmbient`
  records how Isabelle introduces each translated constant and the
  theory order;
  `benchAmbient.arguments_at` cuts the context to what was in scope at
  the goal's source line (`benchIsabelleAmbient.in_scope_at`), from a
  declaration's line to a later `[simp del]` of it.  A goal stated
  before a declaration is measured without it, as Isabelle proves it:
  `product_type_L1070` precedes `mem_Sigma_iff` (Product_Type.thy:1073)
  and `auto` closes it without that rewrite, a faithful-scope change
  that costs it time against the context it had before scoping
  (coordinator ruling of 2026-12-19).  A method's own
  `simp del:` or `simp flip:` takes the rule out of that context too.
  Rewrites reach only the methods for which `benchLib.consults_simpset`
  holds, classical rules only those for which
  `benchLib.consults_claset` holds.  The context is installed as
  Isabelle installs a declaration: once, not at every call (coordinator
  ruling of 2026-12-19).  `benchLib.scope_split` takes an invocation's
  ambient rows apart.  A `simp` row, and the equivalence of an `iff`
  row for a method that reads a simpset, go into the simpset the
  invocation starts from, prepared once per scope
  (`benchLib.scope_simpset`) before the clock starts; an `iff` row's
  derived rules and the crossings of the classical rows join the
  `intro`/`elim`/`dest` rows in the claset the invocation starts from,
  each derived once.  A `simp` row is therefore not a classical search
  fact, as Isabelle's attribute does not make it one.  A class fact's
  instance at the goal's sort is such a row: it is made once for every
  goal fixing that premise (`benchLib.class_instances`) and prepared
  with the scope's rows.  The method's own arguments are handed to
  each invocation.
- A goal's parameters, Isabelle's `!!`, are the outermost `!` of its
  statement, and `benchLib.run_goal` fixes them before the recipe
  runs.  A cited rule about parameters rather than terms
  (`split_tupled_all`, listed in `benchNames.parameter_rules`) becomes
  a `benchLib.ParameterRewrite` and is applied to that prefix first,
  and to nothing else: no variable the statement fixes, and no
  quantifier inside it.
- A citation or ambient result that states the goal itself is withheld
  on that goal (`benchLib.permitted_for`); `benchDerive.self_supplied`
  names those citations for the report.  A seed rewrite annotated as
  restating a seed rule (`benchLib.restating_rewrites`) is withheld
  wherever the rule is.

A *shortfall* is a dated record of a goal the assigned tactic does not
close, or of a source result that could not be translated, with its
root cause.  `benchSetShortfalls` and `benchLibraryShortfalls` hold
them.  The selftest checks the solved set against these records in both
directions: an unexpected failure and an unrecorded success both fail.

A *restatement* (cause `Restatement`) is a goal whose Isabelle proof
is a fact it cites or reads from its simpset that states the goal,
directly or once a cited definition is unfolded, and Isabelle fails
the same way once that fact is withheld; so the goal measures no
automation.  Where HOL4 has the fact, it is withheld because it states
the goal (`benchLib.permitted_for`).  Where HOL4 lacks it, nothing is
withheld: the ambient context has no `set_map` for `list_L8642`, and
`list.pred_transfer`, cited by `list_L9013`, is not represented.  A
restatement is not run.  The report counts it neither as an
assigned-tactic limitation nor in the measured goals, the denominator
the solved count is read against, and lists it with its evidence.  The
set is pinned by identifier in `selftest.sml`, as the translation gaps
are; it is
`list_L6444_stable_sort_key_sort_key`, `list_L8167_list_all_iff`,
`list_L8642_image_set`, `list_L8660_card_set`,
`list_L8683_can_select_set_list_ex1`,
`option_L361_equal_None_code_unfold_1`, `string_L728_anon_L728` and
`list_L9013_list_all_transfer`.

## Running

From this directory:

```sh
Holmake
./selftest.exe                       # routine subset
HOLSELFTESTLEVEL=2 ./selftest.exe    # every goal, plus the battery
HOLPARITYREPORT=report.md ./genparity.exe   # writes the report
```

`HOLSELFTESTLEVEL=1` (the default) runs the goals marked
representative, a fixed subset.  Level 2 runs every executable goal and
also runs the battery: general-purpose tactics tried on each goal whose
recipe does not use them.  Battery results never decide whether the
selftest passes.  `./genparity.exe` runs the whole measurement and
writes the report to the file `HOLPARITYREPORT` names only when it is
complete.

Each goal runs under a wall-clock budget, 30 seconds unless
`HOLBENCHBUDGET` gives another number of seconds.  `Timeout.apply`
interrupts a runaway tactic asynchronously, and the selftest checks
that it does.  A tactic whose handler swallows every exception also
swallows the interrupt; it then runs until it returns on its own and is
reported as over budget.  A run that goes quiet after naming a goal is
that goal still running.

Each `Timeout.apply` wakes the event timer's thread twice, at 10-70us
of process CPU, a fifth of a fast goal.  To time a goal by repeating
it, `benchLib.run_goal_block` runs the repetitions under one budget.

A goal's time depends on where it runs within its scope.  The first
goal a scope's simpset rewrites builds the tables the simplifier finds
its rewrites through, about 0.25 seconds of CPU time, and the goals
after it reuse them, so a goal run alone or first in its scope takes
longer than the same goal run after another.

Environment variables for partial and debugging runs:

- `HOLBENCHFAMILY` (`classical`, `sets`, `listmap` or `linarith`)
  measures one family; with `HOLBENCHGOAL` (comma-separated goal ids)
  it measures only those goals.
- `HOLBENCHSHORTFALLSONLY=1` measures only goals with an execution
  shortfall record.
- `HOLBENCHNOBATTERY=1` skips the battery.
- `HOLBENCHPROGRESS=1` names each goal as it runs.
- `HOLBENCHDIAGNOSTICS=1` prints, per goal, the source method, the
  assigned recipe, the withheld ambient analogues, the outcome, the
  elapsed time, the search statistics and the shortfall classification;
  set it to a path to append the same blocks to that file.
- `HOLBENCHBLASTRESIDUAL=1` prints residual tableau goals, and
  `HOLBENCHPATTERNTRACE=1` traces restricted predicate abstraction.

`HOLBENCHGOAL` and `HOLBENCHSHORTFALLSONLY` restrict the corpus
families only, not the families the selftest builds by hand to test the
harness.  Under `HOLBENCHSHORTFALLSONLY` the selftest's exact
slice-size checks fail; read its output, not its exit status.

`./focus.exe` runs one family (`HOLBENCHFAMILY`, required) at the
current `HOLSELFTESTLEVEL`.  With `HOLBENCHOVERRIDE` set to `simp`,
`auto`, `blast`, `force`, `fastforce` or `metis`, it instead runs the
goal named by `HOLBENCHGOAL` under that tactic with the recipe's first
arguments.  `HOLBENCHBLASTTRACE`, `HOLBENCHCLASSICALTRACE` and
`HOLBENCHLINARITHTRACE` set the `blast.trace`, `classical.trace` and
`linarith.trace` levels.

## Corpus integrity detectors

`benchGuards` answers questions a corpus entry cannot be trusted to
answer about itself.  Each detector returns findings; the caller
decides whether a finding is fatal.

- **A1 recognition**: whether a supplied theorem alone closes the goal,
  by `MATCH_ACCEPT_TAC`, `REWRITE_TAC`, `REWRITE_TAC` with its `GSYM`,
  `SIMP_TAC bool_ss`, `MATCH_MP_TAC` then `SAFE_TAC`, or a
  0.5-second `METIS_TAC`.  A route counts only when it fails without
  the theorem.  The sweep covers the ambient context as well as the
  recipe's arguments.  `benchLib.theorem_is_goal` is the cheap syntactic
  pre-filter; it compares statements up to reordering of conjunctions
  and disjunctions, orientation of equations and equivalences, renaming
  of free variables and type variables, and the translation's wrapper
  definitions.  Type variables are renamed in order of first
  occurrence before free variables are, so a statement at `'b -> 'a`
  is the same goal as one at `'a -> 'b` (owner-approved 2026-12-17):
  `OPTION_MAP_EQ_SOME` is withheld from `option_L111` and
  `LIST_TO_SET_MAP` from `list_L8642`.
- **Waivers**: some A1 and A3 findings are not what the detector
  exists to catch, and the owner rules on each one
  (`benchGuards.waivers`, dated and reasoned; rulings of 2026-12-17
  and 2026-12-18):
  - a faithful translation of a fact the source method names closes
    the goal in the one step the source proof takes with it;
  - an ambient fact Isabelle also declares closes the goal in one
    faithful step, as Isabelle's simpset does;
  - a search method is closed by simplification alone, as Isabelle's
    is;
  - a search method is closed without search where Isabelle closes
    it with the same facts by simp and safe steps only, in any order
    and with no search (`clarsimp`, or `simp` followed by `safe`),
    checked in Isabelle2025-2 with the goal lemma deleted from the
    simpset (ruling of 2026-12-18, extended the same day from
    `clarsimp` alone).

  A waiver matches only its goal and its whole finding: for A1 the
  theorem, the route and the origin (cited by the method, declared in
  the ambient context the recipe carries, or seeded in the HOL4
  context).  The sweep lists a waived finding apart and does not count
  it, and reports a waiver whose swept goal lacks its finding as
  stale.  The selftest recomputes every waived finding on its own and
  fails on a waiver that no longer holds.
- **A2 provenance**: every `parityTranslation$source_X` argument must be
  named by the entry's Isabelle method, modulo a closed suffix list, or
  be a registered definition of a constant of the goal.
- **A3 search work**: a goal whose Isabelle method is a search method
  and that solves must report search work to the `searchWork` meter.
- **A4 single-use rules**: a translation lemma used by exactly one
  corpus goal must be named by that goal's method.
- **A5 alias audit**: every hand-mapped display name in
  `benchExplicit.special` is reported unless it renders a real lemma
  under a documented Isabelle attribute.
- **A6 goal-term pin**: a structural hash of the goal statements, de
  Bruijn for bound variables and theory-qualified for constants, is
  pinned per family in `selftest.sml`.  A changed hash means a goal
  statement moved.

Detector logic, thresholds and pins are owner-signed.  Widening one to
make a run green is the defect they exist to catch.

`./guards.exe` sweeps the corpus and writes the findings to
`guards-findings.md`, or to the file `HOLGUARDSOUT` names.
`HOLGUARDSSKIP` (comma-separated detectors), `HOLGUARDSFAMILY` (a
family name as the parity report spells it), `HOLGUARDSGOAL` (comma-separated
goal ids) and `HOLGUARDSLIMIT` (goals per family) restrict the sweep,
and the report header records each restriction.  `HOLGUARDSPROGRESS=1`
names each goal as it is swept.  The sweep keeps nothing between
goals -- about 100 MB of live heap after each -- but its recognition
routes allocate fast, and Poly/ML grows its heap toward whatever bound
it is given before collecting: with `--maxheap 5G` one `map_L730`
sweep peaks at 7 GB resident.  Under a memory cap, run it as
`hol --gcthreads=1 --maxheap 3G run guards`, which peaks under 5 GB
and takes the same time.
