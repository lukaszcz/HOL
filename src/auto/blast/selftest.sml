open HolKernel boolSyntax testutils blastTerm
open clasetSeedTheory pred_setTheory

fun test_valid tactic goal =
  Tactical.VALID tactic goal (Context.snapshot())
fun test_tac_proof (goal, tactic) =
  case Tactical.VALID tactic goal (Context.snapshot()) of
      ([], validation) => validation []
    | _ => raise Fail "test proof left goals"

(* Rule additions under one spec, as the tests below build clasets. *)
val add_sintros =
  clasetLib.add_rules {kind = clasetRules.Intro, safe = true, prio = NONE}
val add_intros =
  clasetLib.add_rules {kind = clasetRules.Intro, safe = false, prio = NONE}
val add_elims =
  clasetLib.add_rules {kind = clasetRules.Elim, safe = false, prio = NONE}

fun prove (proposition, tactic) =
  test_tac_proof (([], proposition), tactic)
  handle error =>
    (print ("failed local rule: " ^ Parse.term_to_string proposition ^ "\n");
     raise error)

(* Exercise a safe destruction without losing the major premise. The
   converse is available for search, but not itself a safe step. *)
fun directions iff =
  let
    val (xs, _) = boolSyntax.strip_forall (concl iff)
    val (out, back) = Thm.EQ_IMP_RULE (Drule.SPECL xs iff)
  in (Thm.GENL xs out, Thm.GENL xs back) end

fun reversible_dest iff =
  let val (out, back) = directions iff
  in [clasetLib.SDest out, clasetLib.Intro back] end

fun reversible_intro iff =
  let val (out, back) = directions iff
  in [clasetLib.SIntro out, clasetLib.Dest back] end

val REWRITE_TAC = Rewrite.REWRITE_TAC
val PROVE_TAC = BasicProvers.PROVE_TAC

infix THEN
val op THEN = Tactical.THEN

infix 9 $

(* A blast.trace level 1, read from a context. *)
val level_one =
  traceUtil.level_of blastRule.tracer
    (HOLFlags.set_flagC (traceUtil.flag blastRule.tracer, 1)
       (Context.snapshot ()))

fun test_name Name = {Thy = "blast_selftest", Name = Name}

val no_provenance =
  blastRule.Converted {instance = NONE, eigens = []}

fun blast_solves tactic goal =
  case total (test_valid tactic) goal of
      SOME ([], validation) => (ignore (validation []); true)
    | _ => false

fun blast_fails tactic goal =
  not (Option.isSome (total (test_valid tactic) goal))

(* Fixed-depth search and reconstruction as the tactics run them. *)
fun search_for_replay ctxt cs depth goal =
  blastSearch.searchGoalForReplay ctxt cs depth (blastRule.crossed_goal goal)
fun resumable_search ctxt budget cs depth goal =
  blastSearch.searchGoalResumableForReplay ctxt budget cs depth
    (blastRule.crossed_goal goal)
fun search_goal ctxt cs depth goal cont =
  #result (search_for_replay ctxt cs depth goal cont)
fun try_goal ctxt cs depth goal =
  search_goal ctxt cs depth goal (fn proof => proof)
fun reconstruct ctxt goal proof =
  blastReconstruct.reconstructWith ctxt goal proof
(* Failed reconstruction raises blastSearch.PROOF_FAILED, so the tableau
   resumes at its choice stack. *)
fun reconstructed_search ctxt cs depth goal =
  search_goal ctxt cs depth goal
    (fn proof =>
       case blastReconstruct.reconstructWith ctxt goal proof of
           SOME result => (proof, result)
         | NONE => raise blastSearch.PROOF_FAILED)

(* Every rule an acquisition offers, each converted and copied. *)
fun all_rules ({rules, copy} : blastRule.offer) =
  let
    fun walk items =
      case seq.cases items of
          NONE => []
        | SOME (template, rest) => copy template :: walk rest
  in
    walk rules
  end

fun safe_rules cache claset vars formula =
  all_rules (blastRule.safeRules cache claset vars formula)

fun unsafe_rules cache claset vars formula =
  all_rules (blastRule.unsafeRules cache claset vars formula)

fun safe_rules_measured monitor cache claset vars formula =
  all_rules (blastRule.safeRulesMeasured monitor cache claset vars formula)

fun unsafe_rules_measured monitor cache claset vars formula =
  all_rules (blastRule.unsafeRulesMeasured monitor cache claset vars formula)

fun test (name, check) =
  (tprint name;
   if check () then OK () else die "failed")

fun unassigned v =
  case !v of
      NONE => true
    | SOME _ => false

(* Untyped atoms, which the unifier assigns without a type check. *)
fun var cell = Var (cell, untyped)
fun fvar name = Fvar (name, untyped)
fun skolem (name, dependencies) = Skolem (name, dependencies, untyped)

val _ =
  test
    ("reserved and real constant heads cannot collide",
     fn () =>
       isGoal (mkGoal (fvar "p")) andalso
       not (isGoal (Const ({Thy = "x", Name = "Goal"}, []))) andalso
       not (isGoal Goal))

val _ =
  test
    ("occurs check rejects direct and indirect cycles",
     fn () =>
       let
         val state = newState ()
         val x = ref NONE
         val y = ref NONE
         val direct = not (unify state ([], var x, fvar "f" $ var x))
         val linked = unify state ([], var x, var y)
         val indirect = not (unify state ([], var y, fvar "g" $ var x))
       in
         direct andalso linked andalso indirect andalso
         trailSize state = 1 andalso unassigned y
       end)

val _ =
  test
    ("occurs check rejects dangling de Bruijn variables",
     fn () =>
       let
         val state = newState ()
         val v = ref NONE
       in
         not (unify state ([], var v, Bound 0)) andalso
         not (unify state ([], Abs ("x", var v),
                            Abs ("y", Bound 0))) andalso
         unassigned v andalso trailSize state = 0
       end)

val _ =
  test
    ("Skolem dependencies enforce the eigenvariable condition",
     fn () =>
       let
         val denied_state = newState ()
         val denied = ref NONE
         val allowed_state = newState ()
         val allowed = ref NONE
         val other = ref NONE
       in
         not (unify denied_state
                ([], var denied, skolem ("s", [denied]))) andalso
         unassigned denied andalso
         unify allowed_state
           ([], var allowed, skolem ("t", [other])) andalso
         trailSize allowed_state = 1
       end)

val _ =
  test
    ("unification decomposes abstractions, applications and type args",
     fn () =>
       let
         val state = newState ()
         val type_var = ref NONE
         val left =
           Abs ("x", Const (test_name "c", [var type_var]) $ Bound 0)
         val right =
           Abs ("y", Const (test_name "c", [fvar "ty"]) $ Bound 0)
       in
         unify state ([], left, right) andalso
         not (unify state
           ([], Const (test_name "c", [fvar "a"]),
            Const (test_name "c", []))) andalso
         not (unify state
           ([], Const (test_name "c", []), Const (test_name "d", [])))
       end)

val _ =
  test
    ("failed unification rolls all branch assignments back",
     fn () =>
       let
         val state = newState ()
         val v = ref NONE
         val left =
           (Const (test_name "f", []) $ var v) $ Const (test_name "a", [])
         val right =
           (Const (test_name "f", []) $ fvar "x") $
           Const (test_name "b", [])
       in
         not (unify state ([], left, right)) andalso
         unassigned v andalso trailSize state = 0
       end)

val _ =
  test
    ("shared application subterms leave sibling bindings and rollback intact",
     fn () =>
       let
         val state = newState ()
         val dependency = ref NONE
         val argument = ref NONE
         val combine = Const (test_name "combine", [])
         val leaf = Abs ("x", skolem ("s", [dependency]) $ Bound 0)
         fun double 0 term = term
           | double n term = double (n - 1) (combine $ term $ term)
         val shared = double 18 leaf
         val value = fvar "value"
         val left = (combine $ var argument $ shared) $ fvar "end"
         fun right last = (combine $ value $ shared) $ fvar last
         val matches =
           unify state ([], left, right "end") andalso
           trailSize state = 1 andalso
           (case !argument of
                SOME term => aconv (term, value)
              | NONE => false)
         val _ = clearTo state 0
       in
         matches andalso not (unify state ([], left, right "mismatch")) andalso
         trailSize state = 0 andalso unassigned argument andalso
         unassigned dependency
       end)

val _ =
  test
    ("clearTo restores exactly the requested trail suffix",
     fn () =>
       let
         val state = newState ()
         val x = ref NONE
         val y = ref NONE
         val first = unify state ([], var x, fvar "a")
         val mark = trailSize state
         val second = unify state ([], var y, fvar "b")
         val _ = clearTo state mark
         val x_ok =
           case !x of
               SOME (Fvar ("a", _)) => true
             | _ => false
       in
         first andalso second andalso x_ok andalso unassigned y andalso
         trailSize state = mark
       end)

val _ =
  test
    ("measured clearTo checkpoints every normal rollback item",
     fn () =>
       let
         val state = newState ()
         val x = ref NONE
         val y = ref NONE
         val polls = ref 0
         val _ = unify state ([], var x, fvar "a")
         val _ = unify state ([], var y, fvar "b")
         val _ =
           clearToMeasured (fn () => polls := !polls + 1) state 0
       in
         !polls = 2 andalso unassigned x andalso unassigned y andalso
         trailSize state = 0
       end)

val _ =
  test
    ("interrupted measured clearTo finishes emergency rollback",
     fn () =>
       let
         exception CleanupStop of int ref
         val sentinel = ref 29
         val state = newState ()
         val x = ref NONE
         val y = ref NONE
         val z = ref NONE
         val polls = ref 0
         val _ = unify state ([], var x, fvar "a")
         val _ = unify state ([], var y, fvar "b")
         val _ = unify state ([], var z, fvar "c")
         fun checkpoint () =
           (polls := !polls + 1;
            if !polls = 2 then raise CleanupStop sentinel else ())
       in
         (clearToMeasured checkpoint state 0; false)
         handle CleanupStop actual =>
                  actual = sentinel andalso !polls = 2 andalso
                  unassigned x andalso unassigned y andalso
                  unassigned z andalso trailSize state = 0
              | _ => false
       end)

val _ =
  test
    ("norm chases assignments and beta-normalizes applications",
     fn () =>
       let
         val state = newState ()
         val v = ref NONE
         val _ = unify state ([], var v, fvar "z")
         val beta = Abs ("x", Bound 0) $ var v
         val typed =
           Const (test_name "c", [Abs ("x", Bound 0) $ fvar "a"])
         val under_abs = Abs ("x", Abs ("y", Bound 0) $ fvar "a")
       in
         aconv (norm beta, fvar "z") andalso
         aconv (norm typed, Const (test_name "c", [fvar "a"])) andalso
         aconv (norm under_abs, under_abs)
       end)

val _ =
  test
    ("norm prunes assigned Skolem dependency references",
     fn () =>
       let
         val state = newState ()
         val assigned = ref NONE
         val live = ref NONE
         val _ = unify state ([], var assigned, var live)
       in
         case norm (skolem ("s", [assigned])) of
             Skolem ("s", [v], _) => v = live
           | _ => false
       end)

val _ =
  test
    ("wkNorm performs head beta and eta contraction",
     fn () =>
       let
         val beta = (Abs ("x", Bound 0) $ fvar "a") $ fvar "b"
         val eta = Abs ("x", fvar "f" $ Bound 0)
         val no_eta = Abs ("x", Bound 0 $ Bound 0)
         val nested = fvar "f" $ Abs ("y", Bound 0)
         val nested_eta = Abs ("x", nested $ Bound 0)
         val nested_no_eta =
           Abs ("x", (fvar "f" $ Abs ("y", Bound 1)) $ Bound 0)
       in
         aconv (wkNorm beta, fvar "a" $ fvar "b") andalso
         aconv (wkNorm eta, fvar "f") andalso
         aconv (wkNorm no_eta, no_eta) andalso
         aconv (wkNorm nested_eta, nested) andalso
         aconv (wkNorm nested_no_eta, nested_no_eta)
       end)

val _ =
  test
    ("de Bruijn substitution shifts arguments without capture",
     fn () =>
       let
         val body = Abs ("y", Bound 1)
       in
         aconv (subst_bound (fvar "a", body), Abs ("y", fvar "a"))
         andalso
         aconv (subst_bound (Bound 0, body), Abs ("y", Bound 1))
         andalso
         aconv (subst_bound (Bound (~1), body), Abs ("y", Bound (~1)))
         andalso
         loose_bnos_measured (fn () => ()) (Abs ("x", Bound 1)) = [0]
       end)

val _ =
  test
    ("de Bruijn substitution reuses shifts without capturing arguments",
     fn () =>
       let
         val shared = ref NONE
         val argument = Abs ("a", Bound 0 $ Bound 1 $ var shared)
         val body =
           Bound 0 $
             Abs ("x", Bound 1 $ Bound 1 $
               Abs ("y", Bound 2 $ Bound 2 $ Bound 0) $ Bound 1)
         val under_x = Abs ("a", Bound 0 $ Bound 2 $ var shared)
         val under_y = Abs ("a", Bound 0 $ Bound 3 $ var shared)
         val expected =
           argument $
             Abs ("x", under_x $ under_x $
               Abs ("y", under_y $ under_y $ Bound 0) $ under_x)
       in
         aconv (subst_bound (argument, body), expected) andalso
         aconv
           (subst_bound_measured (fn () => ()) (argument, body), expected)
       end)

val _ =
  test
    ("hot blastTerm twins have differential traversal parity",
     fn () =>
       let
         val checkpoint = fn () => ()
         val first = ref NONE
         val second = ref NONE
         val assigned = ref (SOME (var second))
         val body =
           Abs
             ("hot_x",
              Const (test_name "hot_f", []) $
                Bound 0 $ var first $ var assigned)
         val argument = Const (test_name "hot_a", [])
         fun same_vars (left, right) =
           ListPair.allEq (fn (x, y) => x = y) (left, right)
       in
         aconvMeasured checkpoint (body, body) =
           aconv (body, body) andalso
         same_vars
           (add_term_vars (body, []),
            add_term_vars_measured checkpoint (body, [])) andalso
         same_vars
           (add_terms_vars ([body, argument], []),
            add_terms_vars_measured checkpoint ([body, argument], []))
           andalso
         same_vars
           (vars_in_vars [assigned],
            vars_in_vars_measured checkpoint [assigned]) andalso
         aconv
           (incr_boundvars 1 body,
            incr_boundvars_measured checkpoint 1 body) andalso
         aconv
           (subst_bound (argument, body),
            subst_bound_measured checkpoint (argument, body)) andalso
         aconv (norm body, normMeasured checkpoint body) andalso
         varOccur second body =
           varOccurMeasured checkpoint second body
       end)

val _ =
  test
    ("occurs check follows assigned Skolem dependencies under binders",
     fn () =>
       let
         val target = ref NONE
         val alias = ref (SOME (var target))
         val binder = ref (SOME (Bound 0))
         val name = "occurs"
         val state = newState ()
       in
         not (unify state ([], var target, skolem (name, [alias])))
         andalso unassigned target andalso trailSize state = 0
         andalso varOccur target (skolem (name, [binder]))
         andalso not (varOccur target (Abs ("x", skolem (name, [binder]))))
       end)

val _ =
  test
    ("rule-local variables are assigned off-trail in preference",
     fn () =>
       let
         val state = newState ()
         val branch = ref NONE
         val rule_var = ref NONE
         val ok = unify state ([rule_var], var branch, var rule_var)
         val local_ok =
           case !rule_var of
               SOME (Var (v, _)) => v = branch
             | _ => false
       in
         ok andalso local_ok andalso unassigned branch andalso
         trailSize state = 0
       end)

val _ =
  test
    ("failed unification restores only trailed branch variables",
     fn () =>
       let
         val state = newState ()
         val rule_var = ref NONE
         val branch = ref NONE
         val left =
           Const
             (test_name "f",
              [var rule_var, var branch, Const (test_name "a", [])])
         val right =
           Const
             (test_name "f",
              [fvar "l", fvar "b", Const (test_name "c", [])])
         val failed = not (unify state ([rule_var], left, right))
         val local_ok =
           case !rule_var of
               SOME (Fvar ("l", _)) => true
             | _ => false
       in
         failed andalso local_ok andalso unassigned branch andalso
         trailSize state = 0
       end)

fun head_args term =
  case strip_comb term of
      (Const (name, args), actual) => (name, args, actual)
    | _ => raise Fail "head_args"

fun is_head name term =
  case head_args term of (head, _, _) => head = name

fun group_lengths ({premises, ...} : blastRule.tableau_rule) =
  map length premises

fun has_skolem (Skolem _) = true
  | has_skolem (Const (_, args)) = List.exists has_skolem args
  | has_skolem (Abs (_, body)) = has_skolem body
  | has_skolem (left $ right) =
      has_skolem left orelse has_skolem right
  | has_skolem _ = false

fun stored_elim ({origin, ...} : blastRule.tableau_rule) =
  case origin of
      blastRule.Stored {is_elim, ...} => is_elim
    | _ => false

val _ =
  test
    ("goal translation has faithful per-constant type arguments",
     fn () =>
       let
         val alpha = Type.mk_vartype "'a"
         val p = mk_var ("p", bool)
         val f = mk_var ("f", alpha --> bool)
         val (_, bool_args, _) =
           head_args (blastRule.fromGoalTerm (mk_eq (p, p)))
         val (_, fun_args, _) =
           head_args (blastRule.fromGoalTerm (mk_eq (f, f)))
         val fun_type =
           list_comb
             (Const ({Thy = "min", Name = "fun"}, []),
              [fvar "'a", Const ({Thy = "min", Name = "bool"}, [])])
       in
         case (bool_args, fun_args) of
             ([Const ({Thy = "min", Name = "bool"}, [])], [encoded]) =>
               aconv (encoded, fun_type)
           | _ => false
       end)

val _ =
  test
    ("goal translation separates typed names and reuses exact metadata",
     fn () =>
       let
         val alpha = Type.mk_vartype "'metadata_a"
         val bool_x = mk_var ("metadata_x", bool)
         val alpha_x = mk_var ("metadata_x", alpha)
         val proposition =
           mk_conj
             (mk_eq (bool_x, bool_x), mk_eq (alpha_x, alpha_x))
       in
         case blastRule.fromGoalTerm proposition of
             (Const ({Thy = "bool", Name = "/\\"}, []) $
                ((Const
                    ({Thy = "min", Name = "="},
                     [Const ({Thy = "min", Name = "bool"}, [])]) $
                    Skolem (bool_left, [], _)) $
                   Skolem (bool_right, [], _))) $
               ((Const
                   ({Thy = "min", Name = "="}, [Fvar ("'metadata_a", _)]) $
                   Skolem (alpha_left, [], _)) $
                  Skolem (alpha_right, [], _)) =>
               bool_left = bool_right andalso
               alpha_left = alpha_right andalso
               bool_left <> alpha_left
           | _ => false
       end)

fun polymorphic_pair term =
  case term of
      (Const ({Thy = "bool", Name = "/\\"}, []) $
         ((Const ({Thy = "min", Name = "="}, [Var (left_type, _)]) $
             Var (left_first, _)) $
            Var (left_second, _))) $
        ((Const ({Thy = "min", Name = "="}, [Var (right_type, _)]) $
             Var (right_first, _)) $
           Var (right_second, _)) =>
          SOME
            (left_type, left_first, left_second,
             right_type, right_first, right_second)
    | _ => NONE

fun polymorphic_equality term =
  case term of
      (Const ({Thy = "min", Name = "="}, [Var (equality_type, _)]) $
         Var (first, _)) $ Var (second, _) =>
        SOME (equality_type, first, second)
    | _ => NONE

val _ =
  test
    ("rule translation shares repeated types and typed term variables",
     fn () =>
       let
         val alpha = Type.mk_vartype "'metadata_rule_a"
         val beta = Type.mk_vartype "'metadata_rule_b"
         val alpha_x = mk_var ("metadata_rule_x", alpha)
         val beta_x = mk_var ("metadata_rule_x", beta)
         val proposition =
           mk_conj
             (mk_eq (alpha_x, alpha_x), mk_eq (beta_x, beta_x))
         val theorem =
           GENL [alpha_x, beta_x]
             (DISCH proposition (ASSUME proposition))
         val converted =
           blastRule.convertIntro (blastRule.newCache traceUtil.silent) []
             theorem
         val pattern = polymorphic_pair (rand (#pattern converted))
         val premise =
           case #premises converted of
               [[left], [right]] =>
                 (case (polymorphic_equality (rand left),
                        polymorphic_equality (rand right)) of
                      (SOME (alpha_type, alpha_first, alpha_second),
                       SOME (beta_type, beta_first, beta_second)) =>
                        SOME
                          (alpha_type, alpha_first, alpha_second,
                           beta_type, beta_first, beta_second)
                    | _ => NONE)
             | _ => NONE
       in
         case (pattern, premise) of
             (SOME (alpha_type, alpha_first, alpha_second,
                    beta_type, beta_first, beta_second),
              SOME (alpha_type', alpha_first', alpha_second',
                    beta_type', beta_first', beta_second')) =>
               alpha_type = alpha_type' andalso
               beta_type = beta_type' andalso
               alpha_type <> beta_type andalso
               alpha_first = alpha_second andalso
               beta_first = beta_second andalso
               alpha_first = alpha_first' andalso
               alpha_second = alpha_second' andalso
               beta_first = beta_first' andalso
               beta_second = beta_second' andalso
               alpha_first <> beta_first
           | _ => false
       end)

val _ =
  test
    ("bound lookup preserves alpha-equivalence and de Bruijn scope",
     fn () =>
       let
         fun quantified (left_name, right_name) =
           let
             val left = mk_var (left_name, bool)
             val right = mk_var (right_name, bool)
           in
             mk_forall
               (left, mk_forall (right, mk_eq (right, left)))
           end
         val first =
           blastRule.fromGoalTerm (quantified ("left", "right"))
         val renamed =
           blastRule.fromGoalTerm (quantified ("x", "y"))
       in
         aconv (first, renamed) andalso
         case first of
             Const ({Thy = "bool", Name = "!"}, _) $
               Abs (_, Const ({Thy = "bool", Name = "!"}, _) $
                 Abs (_, (Const ({Thy = "min", Name = "="}, _) $
                   Bound 0) $ Bound 1)) =>
               true
           | _ => false
       end)

val _ =
  test
    ("separate translations allocate fresh names but reuse local names",
     fn () =>
       let
         val x = mk_var ("metadata_fresh_x", bool)
         fun names () =
           case blastRule.fromGoalTerm (mk_eq (x, x)) of
               (Const ({Thy = "min", Name = "="}, _) $
                  Skolem (left, [], _)) $
                 Skolem (right, [], _) => SOME (left, right)
             | _ => NONE
       in
         case (names (), names ()) of
             (SOME (first_left, first_right),
              SOME (second_left, second_right)) =>
               first_left = first_right andalso
               second_left = second_right andalso
               first_left <> second_left
           | _ => false
       end)

val _ =
  test
    ("rule type variables are shared mutable typargs",
     fn () =>
       let
         val cache = blastRule.newCache traceUtil.silent
         val converted =
           blastRule.convertIntro cache [] boolTheory.EQ_REFL
         val converted_again =
           blastRule.convertIntro cache [] boolTheory.EQ_REFL
         val (_, equality_args, equality_terms) =
           head_args (rand (#pattern converted))
         val (_, other_args, _) =
           head_args (rand (#pattern converted_again))
       in
         case (equality_args, other_args, equality_terms) of
             ([Var (variable, _)], [Var (other, _)],
              [Var (left, _), Var (right, _)]) =>
               !variable = NONE andalso !other = NONE andalso
               variable <> other andalso left = right
           | _ => false
       end)

(* A rule derived from one of the goal's assumptions carries it as a
   hypothesis, and the variables it shares with the goal are the goal's:
   [DISJOINT s t] gives the destruction rule below about this [s] and
   [t].  Nothing else in the empty claset reaches the goal, so it closes
   only if the rule meets the goal's variables, in whichever premise or
   conclusion of the rule they occur.  The bound also catches a search
   that runs away on a renamed copy of them. *)
fun closes_by_hypothesis_rule rule goal =
  (case
     autoTestTimeout.apply (Time.fromSeconds 10)
       (clasetLib.with_claset clasetLib.empty_cs
          (fn () => test_valid (tableauLib.BLAST_TAC [rule]) goal)) ()
   of
       ([], _) => true
     | _ => false)
  handle HOL_ERR _ => false
       | autoTestTimeout.TIMEOUT _ => false

val hyp_rule_s = mk_var ("hyp_rule_s", ``:'a set``)
val hyp_rule_t = mk_var ("hyp_rule_t", ``:'a set``)
val hyp_rule_u = mk_var ("hyp_rule_u", ``:'a set``)
val hyp_rule_a = mk_var ("hyp_rule_a", alpha)
val hyp_rule_q = mk_var ("hyp_rule_q", bool)

val _ =
  test
    ("blast applies a rule whose hypotheses fix the goal's variables",
     fn () =>
       let
         val disjoint = ``DISJOINT ^hyp_rule_s ^hyp_rule_t``
         val rule =
           Drule.UNDISCH
             (prove (``^disjoint ==>
                       !x. x IN ^hyp_rule_s ==> ~(x IN ^hyp_rule_t)``,
                     REWRITE_TAC [IN_DISJOINT] THEN PROVE_TAC []))
       in
         closes_by_hypothesis_rule (clasetLib.Dest rule)
           ([disjoint, ``^hyp_rule_a IN ^hyp_rule_s``,
             ``^hyp_rule_a IN ^hyp_rule_t``], hyp_rule_q)
       end)

(* With complementary sets, the same destruction is reversible. *)
val _ =
  test
    ("blast applies a safe destruction with two fixed goal variables",
     fn () =>
       let
         val complements =
           ``!x. x IN ^hyp_rule_s <=> ~(x IN ^hyp_rule_t)``
         val rule =
           Drule.UNDISCH
             (prove (``^complements ==>
                       !x. x IN ^hyp_rule_s ==> ~(x IN ^hyp_rule_t)``,
                     PROVE_TAC []))
       in
         closes_by_hypothesis_rule (clasetLib.SDest rule)
           ([complements, ``^hyp_rule_a IN ^hyp_rule_s``,
             ``^hyp_rule_a IN ^hyp_rule_t``], hyp_rule_q)
       end)

(* The hypothesis fixes [u], which occurs in the rule only away from
   its major premise.  The union with [u DIFF u] preserves [s]. *)
val hyp_rule_fixed = ``^hyp_rule_u = ^hyp_rule_u``
fun hyp_rule_goal extra =
  ([hyp_rule_fixed, ``^hyp_rule_a IN ^hyp_rule_s``,
    ``~(^hyp_rule_a IN ^hyp_rule_s UNION ^extra)``], hyp_rule_q)

val hyp_rule_elim =
  Drule.UNDISCH
    (prove (``^hyp_rule_fixed ==>
              !s x q. x IN s ==>
                      ~(x IN s UNION (^hyp_rule_u DIFF ^hyp_rule_u)) ==> q``,
            REWRITE_TAC [IN_UNION] THEN PROVE_TAC []))

val _ =
  test
    ("blast applies a safe elimination whose minor premise has a fixed \
     \goal variable",
     fn () =>
       closes_by_hypothesis_rule (clasetLib.SElim hyp_rule_elim)
         (hyp_rule_goal ``^hyp_rule_u DIFF ^hyp_rule_u``))

val _ =
  test
    ("blast applies an unsafe elimination whose minor premise has a fixed \
     \goal variable",
     fn () =>
       closes_by_hypothesis_rule (clasetLib.Elim hyp_rule_elim)
         (hyp_rule_goal ``^hyp_rule_u DIFF ^hyp_rule_u``))

(* A rule may bind a variable that its hypothesis has free: the
   hypothesis [x IN u] fixes the goal's [x], while the rule's own [x] is
   its parameter, instantiated where the rule applies and nowhere else. *)
val _ =
  let
    val x = mk_var ("x", alpha)
    val fixed = ``^x IN ^hyp_rule_u``
    val rule =
      Drule.ADD_ASSUM fixed
        (prove (``!x:'a. x IN ^hyp_rule_s ==>
                         x IN ^hyp_rule_s UNION
                              (^hyp_rule_u DIFF ^hyp_rule_u)``,
                REWRITE_TAC [IN_UNION, IN_DIFF] THEN PROVE_TAC []))
  in
    test
      ("blast applies a rule binding a variable its hypothesis has free",
       fn () =>
         closes_by_hypothesis_rule (clasetLib.SIntro rule)
           ([fixed, ``^hyp_rule_a IN ^hyp_rule_s``],
            ``^hyp_rule_a IN ^hyp_rule_s UNION
                             (^hyp_rule_u DIFF ^hyp_rule_u)``))
  end

(* The destruction's conclusion feeds itself: [s] matches [s UNION u].
   With [u] renamed apart in each copy, every conclusion was new and the
   search did not end. *)
val _ =
  test
    ("blast applies an unsafe destruction whose conclusion has a fixed \
     \goal variable",
     fn () =>
       closes_by_hypothesis_rule
         (clasetLib.Dest
            (Drule.UNDISCH
               (prove (``^hyp_rule_fixed ==>
                         !s x. x IN s ==> x IN s UNION ^hyp_rule_u``,
                       REWRITE_TAC [IN_UNION] THEN PROVE_TAC []))))
         (hyp_rule_goal hyp_rule_u))

val _ =
  test
    ("goal intake uses conclusion then assumptions in head-first order",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val q = mk_var ("q", bool)
         val r = mk_var ("r", bool)
       in
         case blastRule.initialBranch (blastRule.newCache traceUtil.silent)
                (blastRule.crossed_goal ([p, q], r)) of
             [Goal $ Skolem (rname, [], _), Skolem (pname, [], _),
              Skolem (qname, [], _)] =>
               pname <> qname andalso pname <> rname andalso
               qname <> rname
           | _ => false
       end)

val _ =
  test
    ("intro conversion goldens cover conjunction disjunction and exists",
     fn () =>
       let
         val cache = blastRule.newCache traceUtil.silent
         val conjunction =
           blastRule.convertIntro cache [] boolTheory.AND_INTRO_THM
         val disjunction =
           blastRule.convertIntro cache [] DISJ_CINTRO_THM
         val exists =
           blastRule.convertIntro cache [] EXISTS_INTRO_THM
       in
         not (stored_elim conjunction) andalso
         group_lengths conjunction = [1, 1] andalso
         group_lengths disjunction = [2] andalso
         group_lengths exists = [1] andalso
         #hidden_assumptions conjunction = [NONE, NONE] andalso
         #hidden_assumptions disjunction = [NONE] andalso
         #hidden_assumptions exists = [NONE] andalso
         is_head {Thy = "bool", Name = "/\\"}
           (rand (#pattern conjunction)) andalso
         is_head {Thy = "bool", Name = "\\/"}
           (rand (#pattern disjunction)) andalso
         is_head {Thy = "bool", Name = "?"} (rand (#pattern exists))
       end)

val _ =
  test
    ("elim conversion goldens cover conjunction disjunction exists and iff",
     fn () =>
       let
         val cache = blastRule.newCache traceUtil.silent
         val conjunction = blastRule.convertElim cache [] CONJ_ELIM_THM
         val disjunction =
           blastRule.convertElim cache [] boolTheory.OR_ELIM_THM
         val exists = blastRule.convertElim cache [] EXISTS_ELIM_THM
         val iff = blastRule.convertElim cache [] IFF_CELIM_THM
         val p = mk_var ("hidden_golden_p", bool)
         val q = mk_var ("hidden_golden_q", bool)
         val r = mk_var ("hidden_golden_r", bool)
         val hidden_theorem =
           prove
             (list_mk_forall
                ([p, q, r],
                 mk_imp
                   (mk_conj (mk_neg p, q),
                    mk_imp (mk_imp (q, mk_imp (mk_neg r, p)), r))),
              PROVE_TAC [boolTheory.EXCLUDED_MIDDLE])
         val hidden = blastRule.convertElim cache [] hidden_theorem
       in
         case (conjunction, disjunction, exists, iff, hidden) of
             (SOME conjunction', SOME disjunction', SOME exists',
              SOME iff', SOME hidden') =>
               stored_elim conjunction' andalso
               group_lengths conjunction' = [2] andalso
               group_lengths disjunction' = [1, 1] andalso
               group_lengths exists' = [1] andalso
               group_lengths iff' = [2, 2] andalso
               #hidden_assumptions conjunction' = [NONE] andalso
               #hidden_assumptions disjunction' = [NONE, NONE] andalso
               #hidden_assumptions exists' = [NONE] andalso
               #hidden_assumptions iff' = [NONE, NONE] andalso
               #hidden_assumptions hidden' = [SOME 1] andalso
               is_head {Thy = "bool", Name = "/\\"}
                 (#pattern conjunction') andalso
               is_head {Thy = "bool", Name = "\\/"}
                 (#pattern disjunction') andalso
               is_head {Thy = "bool", Name = "?"}
                 (#pattern exists') andalso
               is_head {Thy = "min", Name = "="} (#pattern iff') andalso
               (case #premises exists' of
                    [[formula]] => has_skolem formula
                  | _ => false) andalso
               (case #premises hidden' of
                    [[goal_formula, visible]] =>
                      isGoal goal_formula andalso
                      not (isGoal visible)
                  | _ => false)
           | _ => false
       end)

(* The HOL side of a conversion -- the canonical form, the crossing and
   the translation -- is memoised on the rule's statement, so a retrieval
   has to hand back a copy: the prototerms carry the cells unification
   assigns, and a shared entry would give one branch a rule another branch
   had already decided.  The cells are collected without following
   assignments, which is what a shared entry would show. *)
fun rule_cells (rule : blastRule.tableau_rule) =
  let
    fun cells (term, collected) =
      case term of
          Const (_, arguments) => List.foldl cells collected arguments
        | Skolem (_, arguments, _) => arguments @ collected
        | Var (variable, _) => variable :: collected
        | Abs (_, body) => cells (body, collected)
        | left $ right => cells (left, cells (right, collected))
        | _ => collected
  in
    List.foldl cells []
      (#pattern rule :: List.concat (#premises rule))
  end

val _ =
  test
    ("each conversion of a rule owns the cells it hands back",
     fn () =>
       let
         fun round convert theorem =
           let
             val rule =
               convert (blastRule.newCache traceUtil.silent) [] theorem
             val cells = rule_cells rule
             val unassigned =
               List.all (fn variable => !variable = NONE) cells
           in
             List.app (fn variable => variable := SOME False) cells;
             not (List.null cells) andalso unassigned
           end
         fun elim_convert cache vars theorem =
           valOf (blastRule.convertElim cache vars theorem)
         fun rounds convert theorem =
           List.all (fn _ => round convert theorem) [1, 2, 3]
       in
         rounds blastRule.convertIntro boolTheory.AND_INTRO_THM andalso
         rounds elim_convert CONJ_ELIM_THM
       end)

fun pseudo_origin expected ({origin, ...} : blastRule.tableau_rule) =
  case (expected, origin) of
      ("imp", blastRule.ImpIntro) => true
    | ("all", blastRule.AllIntro) => true
    | _ => false

val _ =
  test
    ("goal-directed implication and universal pseudo-rules have exact shapes",
     fn () =>
       let
         val cache = blastRule.newCache traceUtil.silent
         val claset = clasetLib.empty_cs
         val p = mk_var ("p", bool)
         val q = mk_var ("q", bool)
         val alpha = Type.mk_vartype "'a"
         val x = mk_var ("x", alpha)
         val pred = mk_var ("P", alpha --> bool)
         val imp_formula =
           mkGoal (blastRule.fromGoalTerm (mk_imp (p, q)))
         val all_formula =
           mkGoal
             (blastRule.fromGoalTerm
                (mk_forall (x, mk_comb (pred, x))))
         val imp_rules = safe_rules cache claset [] imp_formula
         val all_rules = safe_rules cache claset [] all_formula
       in
         case (imp_rules, all_rules) of
             ([imp_rule], [all_rule]) =>
               pseudo_origin "imp" imp_rule andalso
               pseudo_origin "all" all_rule andalso
               #hidden_assumptions imp_rule = [NONE] andalso
               #hidden_assumptions all_rule = [NONE] andalso
               (case #premises imp_rule of
                    [[Goal $ Skolem (qname, [], _),
                      Skolem (pname, [], _)]] => pname <> qname
                  | _ => false) andalso
               (case #premises all_rule of
                    [[Goal $ (_ $ Skolem (_, [], _))]] => true
                  | _ => false)
           | _ => false
       end)

val _ =
  test
    ("weak elimination warning is verbatim and the rule is skipped",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val q = mk_var ("q", bool)
         val r = mk_var ("r", bool)
         val weak =
           GENL [p, q, r]
             (DISCH p (DISCH q (DISCH r (ASSUME r))))
         val output = ref ([] : string list)
         fun collect text = output := text :: !output
         val converted =
           Lib.with_flag (Feedback.WARNING_outstream, collect)
             (fn () =>
                blastRule.convertElim (blastRule.newCache level_one) []
                  weak) ()
         val warning = String.concat (rev (!output))
         val message =
           "Ignoring weak elimination rule\n" ^ Parse.thm_to_string weak
         val expected =
           (!Feedback.WARNING_to_string) "blastRule" "convertElim"
             message
       in
         not (Option.isSome converted) andalso warning = expected
       end)

val _ =
  test
    ("too-flexible assertions never query elimination nets",
     fn () =>
       let
         val cache = blastRule.newCache traceUtil.silent
         val variable = var (ref NONE)
         val negated = Const ({Thy = "bool", Name = "~"}, []) $ variable
         val claset = clasetLib.the_claset ()
       in
         null (safe_rules cache claset [] variable) andalso
         null (unsafe_rules cache claset [] variable) andalso
         null (safe_rules cache claset [] negated) andalso
         blastRule.templatesTaken cache = 0
       end)

val _ =
  test
    ("a shape is chosen only outside the rule's own variables",
     fn () =>
       let
         val chosen = ref NONE
         val shared = ref NONE
         val matched = ref NONE
         val other = ref NONE
         val constant = Const ({Thy = "bool", Name = "T"}, [])
         val _ = chosen := SOME constant
         val _ = shared := SOME (var other)
         val _ = matched := SOME constant
         fun guessed assigned rule_vars =
           blastSearch.guessedShape
             {assigned = assigned, rule_vars = rule_vars}
       in
         guessed [chosen] [matched] andalso
         not (guessed [matched] [matched]) andalso
         not (guessed [shared] [matched]) andalso
         not (guessed [other] [matched]) andalso
         not (guessed [] [matched])
       end)

(* A rule that leaves one of the branch's unknowns bound to a rigid term
   has chosen a shape for the formula rather than matched it, and the
   choice costs a level.  Here the only rules under IN are the two sides
   of a union, so nothing ever closes [a IN ?s]: what the search does
   with the remaining levels is enumerate unions, and the charge is what
   bounds that enumeration. *)
val _ =
  test
    ("a chosen shape costs a level and bounds the enumeration",
     fn () =>
       let
         val item = Type.mk_vartype "'a"
         val collection = item --> bool
         val x = mk_var ("x", item)
         val s = mk_var ("s", collection)
         val t = mk_var ("t", collection)
         fun mk_mem (element, set) =
           Term.list_mk_comb
             (mk_thy_const
                {Thy = "bool", Name = "IN",
                 Ty = item --> collection --> bool}, [element, set])
         fun union (left, right) =
           Term.list_mk_comb
             (mk_thy_const
                {Thy = "pred_set", Name = "UNION",
                 Ty = collection --> collection --> collection},
              [left, right])
         fun side chosen =
           prove (list_mk_forall ([x, s, t],
                    mk_imp (mk_mem (x, chosen), mk_mem (x, union (s, t)))),
                  PROVE_TAC [IN_UNION])
         val cs =
           add_intros
             [("selftest_union_left", side s),
              ("selftest_union_right", side t)] (clasetLib.the_claset ())
         val a = mk_var ("a", item)
         val q = mk_var ("q", bool)
         val goal = ([mk_forall (s, mk_imp (mk_mem (a, s), q))], q)
         fun branches depth =
           #branches_created
             (#statistics
                (search_for_replay (Context.snapshot ())
                  cs depth goal (fn p => p)))
       in
         branches 5 = 12 andalso branches 8 = 87
       end)

val _ =
  test
    ("weight-zero stored rules precede goal-directed pseudo-rules",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val double_negation =
           GEN p (#1 (EQ_IMP_RULE (SPEC p (CONJUNCT1 boolTheory.NOT_CLAUSES))))
         val claset =
           add_sintros [("double_negation", double_negation)]
             clasetLib.empty_cs
         val formula =
           mkGoal (blastRule.fromGoalTerm (mk_imp (p, p)))
         val rules =
           safe_rules (blastRule.newCache traceUtil.silent) claset []
             formula
       in
         case rules of
             {origin = blastRule.Stored _, ...} ::
             {origin = blastRule.ImpIntro, ...} :: _ => true
           | _ => false
       end)

fun rule_vars ({pattern, premises, ...} : blastRule.tableau_rule) =
  add_terms_vars (List.concat premises, add_term_vars (pattern, []))

val _ =
  test
    ("cached rule templates survive destructive unification",
     fn () =>
       let
         val cache = blastRule.newCache traceUtil.silent
         val claset = clasetLib.the_claset ()
         val formula =
           mkGoal
             (blastRule.fromGoalTerm
                (mk_conj (mk_var ("p", bool), mk_var ("q", bool))))
         val initial_count = blastRule.templatesTaken cache
         val first =
           safe_rules cache claset [] formula
         val after_first = blastRule.templatesTaken cache
         val (first_rule, first_vars) =
           case first of
               rule :: _ => (rule, rule_vars rule)
             | [] => raise Fail "no conjunction rule"
         val instantiated =
           unify (newState ())
             (first_vars, #pattern first_rule, formula)
         val contaminated =
           List.exists (fn variable => not (unassigned variable))
             first_vars
         val second = safe_rules cache claset [] formula
         val after_second = blastRule.templatesTaken cache
         val second_vars =
           case second of
               rule :: _ => rule_vars rule
             | [] => []
       in
         initial_count = 0 andalso not (null first) andalso
         after_first > initial_count andalso
         after_second = after_first andalso
         blastRule.hitCount cache = 1 andalso
         length first = length second andalso
         instantiated andalso contaminated andalso
         not (null first_vars) andalso
         List.all unassigned second_vars andalso
         List.all
           (fn variable => not (mem_var (variable, second_vars)))
           first_vars
       end)

fun skolem_dependencies term =
  case term of
      Const (_, args) => List.concat (map skolem_dependencies args)
    | Skolem (_, arguments, _) =>
        arguments @
        List.concat
          (map
             (fn variable =>
                case !variable of
                    NONE => []
                  | SOME value => skolem_dependencies value)
             arguments)
    | Var (variable, _) =>
        (case !variable of
             NONE => []
           | SOME value => skolem_dependencies value)
    | Abs (_, body) => skolem_dependencies body
    | left $ right =>
        skolem_dependencies left @ skolem_dependencies right
    | _ => []

fun rule_skolem_dependencies
      ({pattern, premises, ...} : blastRule.tableau_rule) =
  List.concat
    (map skolem_dependencies (pattern :: List.concat premises))

(* Specialising a constant argument keeps the quantified premise
   equivalent to the conclusion while still introducing a Skolem. *)
fun cache_specialization pred x =
  let val y = mk_var ("cache_y", type_of x)
  in
    prove (``!^pred ^x. (!^y. ^pred (K ^x ^y)) ==> ^pred ^x``,
           REWRITE_TAC [combinTheory.K_THM])
  end

val _ =
  test
    ("cached rules freshen locals but preserve branch dependencies",
     fn () =>
       let
         val cache = blastRule.newCache traceUtil.silent
         val branch = ref NONE
         val alpha = Type.mk_vartype "'cache_a"
         val x = mk_var ("cache_x", alpha)
         val pred = mk_var ("cache_P", alpha --> bool)
         val specializing = cache_specialization pred x
         val formula =
           mkGoal (blastRule.fromGoalTerm (mk_comb (pred, x)))
         val claset =
           add_sintros [("cache_specializing", specializing)]
             clasetLib.empty_cs
         val first =
           case safe_rules cache claset [branch] formula of
               [rule] => rule
             | _ => raise Fail "expected one specializing rule"
         val second =
           case safe_rules cache claset [branch] formula of
               [rule] => rule
             | _ => raise Fail "expected cached specializing rule"
         val first_locals =
           List.filter (fn variable => variable <> branch)
             (rule_vars first)
         val second_locals =
           List.filter (fn variable => variable <> branch)
             (rule_vars second)
         val first_dependencies = rule_skolem_dependencies first
         val second_dependencies = rule_skolem_dependencies second
       in
         not (null first_locals) andalso
         length first_locals = length second_locals andalso
         List.all
           (fn variable => not (mem_var (variable, second_locals)))
           first_locals andalso
         first_dependencies = [branch] andalso
         second_dependencies = [branch]
       end)

val _ =
  test
    ("cached large rules keep repeated Skolems shared and fresh",
     fn () =>
       let
         val count = 16
         val vars =
           List.tabulate
             (count, fn n => mk_var ("cache_y" ^ Int.toString n, bool))
         val witnesses =
           map (fn var => mk_var ("w_" ^ #1 (dest_var var), bool)) vars
         val pred_type =
           List.foldl (fn (_, ty) => bool --> (bool --> ty)) bool vars
         val pred = mk_var ("cache_pred", pred_type)
         fun apply args = list_mk_comb (pred, args @ args)
         val universal = list_mk_forall (vars, apply vars)
         val specializing =
           GENL (pred :: witnesses)
             (DISCH universal
                (CONJ (List.foldl (fn (w, th) => SPEC w th)
                         (ASSUME universal) witnesses)
                      (ASSUME universal)))
         val cs =
           add_sintros [("cache_large_specializing", specializing)]
             clasetLib.empty_cs
         val formula =
           mkGoal (blastRule.fromGoalTerm
                     (mk_conj (apply witnesses, universal)))
         val cache = blastRule.newCache traceUtil.silent
         val branch = ref NONE
         fun skolem_name (Skolem (name, [dependency], _)) =
               if dependency = branch then name
               else raise Fail "cached Skolem lost its branch dependency"
           | skolem_name _ = raise Fail "expected a Skolem argument"
         fun names () =
           case safe_rules cache cs [branch] formula of
               [{premises = [[goal]], ...}] =>
                 map skolem_name
                   (#2 (blastTerm.strip_comb (blastTerm.rand goal)))
             | _ => raise Fail "expected one specializing premise"
         val first = names ()
         val second = names ()
         val first_half = List.take (first, count)
         val second_half = List.take (second, count)
         val first_names = HOLset.fromList String.compare first_half
         val second_names = HOLset.fromList String.compare second_half
       in
         first = first_half @ first_half andalso
         second = second_half @ second_half andalso
         HOLset.numItems first_names = count andalso
         HOLset.numItems second_names = count andalso
         HOLset.isEmpty
           (HOLset.intersection (first_names, second_names)) andalso
         blastRule.hitCount cache = 1
       end)

val _ =
  test
    ("separate rule caches share no entries and no copies",
     fn () =>
       let
         val first_cache = blastRule.newCache traceUtil.silent
         val second_cache = blastRule.newCache traceUtil.silent
         val formula =
           mkGoal
             (blastRule.fromGoalTerm
                (mk_conj (mk_var ("p", bool), mk_var ("q", bool))))
         val claset = clasetLib.the_claset ()
         val first_rule =
           case safe_rules first_cache claset [] formula of
               rule :: _ => rule
             | [] => raise Fail "no first-session conjunction rule"
         val first_vars = rule_vars first_rule
         val instantiated =
           unify (newState ())
             (first_vars, #pattern first_rule, formula)
         val second_rule =
           case safe_rules second_cache claset [] formula of
               rule :: _ => rule
             | [] => raise Fail "no second-session conjunction rule"
         val second_vars = rule_vars second_rule
       in
         instantiated andalso
         blastRule.templatesTaken first_cache > 0 andalso
         blastRule.templatesTaken second_cache > 0 andalso
         blastRule.hitCount first_cache = 0 andalso
         blastRule.hitCount second_cache = 0 andalso
         List.exists
           (fn variable => not (unassigned variable)) first_vars andalso
         List.all unassigned second_vars andalso
         List.all
           (fn variable => not (mem_var (variable, second_vars)))
           first_vars
       end)

(* A formula's shape: its unassigned unknowns numbered as they first
   occur, so formulas differing only in which unknowns they hold,
   consistently, have one shape, and its atoms with their types. *)
fun reference_shape term =
  let
    val seen = ref ([] : blastTerm.var list)
    fun number variable =
      let
        fun find (_, []) =
              (seen := !seen @ [variable]; length (!seen) - 1)
          | find (index, other :: rest) =
              if other = variable then index else find (index + 1, rest)
      in
        find (0, !seen)
      end
    fun walk (Var (variable, ty)) =
          (case !variable of
               SOME assigned => walk assigned
             | NONE =>
                 "?" ^ Int.toString (number variable) ^ ":" ^ walk ty)
      | walk (Const ({Thy, Name}, args)) =
          "C(" ^ Thy ^ "$" ^ Name ^ String.concat (map walk args) ^ ")"
      | walk (Skolem (name, _, ty)) = "S(" ^ name ^ ":" ^ walk ty ^ ")"
      | walk (Fvar (name, ty)) = "F(" ^ name ^ ":" ^ walk ty ^ ")"
      | walk Goal = "G"
      | walk False = "False"
      | walk (Bound index) = "B" ^ Int.toString index
      | walk (Abs (_, body)) = "L(" ^ walk body ^ ")"
      | walk (left $ right) = "A(" ^ walk left ^ "," ^ walk right ^ ")"
  in
    walk term
  end

type reference_cache_entry = {shape : string, safe : bool, marker : int}

fun reference_cached entries safe formula =
  List.find
    (fn (entry : reference_cache_entry) =>
       #safe entry = safe andalso #shape entry = reference_shape formula)
    entries

val _ =
  test
    ("rule cache hits agree with a cache keyed by formula shape",
     fn () =>
       let
         val cache = blastRule.newCache traceUtil.silent
         val oracle = ref ([] : reference_cache_entry list)
         val next_marker = ref 0
         (* A formula no rule applies to is not cached, so every formula
            here needs one: an elimination whose major premise is a bare
            variable applies to all but a variable. *)
         val any = mk_var ("cache_any", bool)
         val result = mk_var ("cache_result", bool)
         val universal =
           GENL [any, result]
             (DISCH any (DISCH ``^any ==> ^result``
                (MP (ASSUME ``^any ==> ^result``) (ASSUME any))))
         val claset =
           clasetLib.add_selims [("cache_any_safe", universal)]
             (clasetLib.add_rules
                {kind = clasetRules.Elim, safe = false, prio = NONE}
                [("cache_any_unsafe", universal)] clasetLib.empty_cs)
         val first_var = ref NONE
         val second_var = ref NONE
         val head_var = ref NONE
         val alpha_left = Abs ("left", Bound 0)
         val alpha_right = Abs ("right", Bound 0)
         val plain = Const (test_name "cache-plain", [])
         val variable = var head_var
         val formulas =
           [alpha_left, alpha_right, plain,
            Const (test_name "cache-f", []) $ var first_var,
            Const (test_name "cache-f", []) $ var second_var,
            skolem ("cache-skolem", [first_var]),
            fvar "cache-free", Bound 3, variable]
         val variable_lists =
           [[], [first_var], [second_var],
            [first_var, second_var], [second_var, first_var]]

         fun query safe vars formula =
           let
             val expected = reference_cached (!oracle) safe formula
             val hits_before = blastRule.hitCount cache
             val rules =
               if safe then
                 safe_rules cache claset vars formula
               else unsafe_rules cache claset vars formula
             val after = blastRule.hitCount cache
             val actual_hit = after = hits_before + 1
             val expected_hit = Option.isSome expected
             val marker = !next_marker
             val _ =
               if expected_hit orelse null rules then ()
               else
                 (next_marker := marker + 1;
                  oracle :=
                    {shape = reference_shape formula, safe = safe,
                     marker = marker} :: !oracle)
           in
             actual_hit = expected_hit
           end

         fun random 0 _ = true
           | random count seed =
               let
                 val next = (seed * 17 + 11) mod 97
                 val formula =
                   List.nth (formulas, next mod length formulas)
                 val vars =
                   List.nth
                     (variable_lists,
                      (next div 3) mod length variable_lists)
                 val safe = next mod 2 = 0
               in
                 query safe vars formula andalso
                 random (count - 1) next
               end
       in
         query true [] alpha_left andalso
         query true [] alpha_right andalso
         query true [] plain andalso
         query true [first_var] plain andalso
         query true [second_var] plain andalso
         query false [] plain andalso
         query false [head_var] variable andalso
         query false [head_var] variable andalso
         random 96 7
       end)

val _ =
  test
    ("formulas that differ only in their unknowns share a cache entry",
     fn () =>
       let
         val cache = blastRule.newCache traceUtil.silent
         val left = ref NONE
         val right = ref NONE
         val vars = [left, right]
         val p = mk_var ("cache_order_p", bool)
         val q = mk_var ("cache_order_q", bool)
         val reversed =
           GENL [p, q]
             (DISCH q (DISCH p (CONJ (ASSUME p) (ASSUME q))))
         val first_cs =
           add_sintros
             [("cache_order_first", boolTheory.AND_INTRO_THM)]
             clasetLib.empty_cs
         val second_cs =
           add_sintros
             [("cache_order_second", reversed)] clasetLib.empty_cs
         val head = Const ({Thy = "bool", Name = "/\\"}, [])
         val truth = Const ({Thy = "bool", Name = "T"}, [])
         val first_formula = mkGoal ((head $ var left) $ truth)
         val second_formula = mkGoal ((head $ var right) $ truth)
         val first =
           safe_rules cache first_cs vars first_formula
         val second =
           safe_rules cache second_cs vars second_formula
         val joined = unify (newState ()) ([], var left, var right)
         val selected =
           safe_rules cache clasetLib.empty_cs vars first_formula
         fun is_first
               [{origin = blastRule.Stored {theorem, ...}, ...} :
                blastRule.tableau_rule] =
               Term.aconv (concl theorem) (concl boolTheory.AND_INTRO_THM)
           | is_first _ = false
       in
         is_first first andalso is_first second andalso joined andalso
         is_first selected andalso blastRule.hitCount cache = 2
       end)

(* As above, with the two unknowns of different types: each formula has
   its own entry. *)
val _ =
  test
    ("formulas whose unknowns differ in type have their own entries",
     fn () =>
       let
         val cache = blastRule.newCache traceUtil.silent
         val left = ref NONE
         val right = ref NONE
         val vars = [left, right]
         val p = mk_var ("cache_typed_p", bool)
         val q = mk_var ("cache_typed_q", bool)
         val reversed =
           GENL [p, q]
             (DISCH q (DISCH p (CONJ (ASSUME p) (ASSUME q))))
         val first_cs =
           add_sintros
             [("cache_typed_first", boolTheory.AND_INTRO_THM)]
             clasetLib.empty_cs
         val second_cs =
           add_sintros
             [("cache_typed_second", reversed)] clasetLib.empty_cs
         val head = Const ({Thy = "bool", Name = "/\\"}, [])
         val truth = Const ({Thy = "bool", Name = "T"}, [])
         val boolean = Const ({Thy = "min", Name = "bool"}, [])
         val number = Const ({Thy = "num", Name = "num"}, [])
         val first =
           safe_rules cache first_cs vars
             (mkGoal ((head $ Var (left, boolean)) $ truth))
         val second =
           safe_rules cache second_cs vars
             (mkGoal ((head $ Var (right, number)) $ truth))
         fun is rule
               [{origin = blastRule.Stored {theorem, ...}, ...} :
                blastRule.tableau_rule] =
               Term.aconv (concl theorem) (concl rule)
           | is _ _ = false
       in
         is boolTheory.AND_INTRO_THM first andalso is reversed second andalso
         blastRule.hitCount cache = 0
       end)

val _ =
  test
    ("a lookup reaches the entry made at the formula's current shape",
     fn () =>
       let
         val head = Const ({Thy = "bool", Name = "/\\"}, [])
         val truth = Const ({Thy = "bool", Name = "T"}, [])
         val body = (head $ truth) $ truth
         val concrete = mkGoal body
         (* Only a formula some rule applies to is cached, so the
            variable's lookups go to a claset of their own: which entry
            a lookup reaches shows in the rule it returns. *)
         val cs =
           add_sintros
             [("cache_var_head", boolTheory.AND_INTRO_THM)]
             clasetLib.empty_cs
         val truth_cs =
           add_sintros [("cache_var_truth", boolTheory.TRUTH)]
             clasetLib.empty_cs
         fun from theorem rules =
           case rules of
               [{origin = blastRule.Stored {theorem = stored, ...}, ...} :
                blastRule.tableau_rule] =>
                 Term.aconv (Thm.concl stored) (Thm.concl theorem)
             | _ => false
         val conjunction = from boolTheory.AND_INTRO_THM
         val truth_rule = from boolTheory.TRUTH

         val newest_cache = blastRule.newCache traceUtil.silent
         val newest_var = ref NONE
         val concrete_rules =
           safe_rules newest_cache cs [newest_var] concrete
         val variable_rules =
           safe_rules newest_cache truth_cs
             [newest_var] (mkGoal (var newest_var))
         val newest_bound =
           unify (newState ()) ([], var newest_var, body)
         val newest_selected =
           safe_rules newest_cache cs [newest_var] concrete

         val concrete_cache = blastRule.newCache traceUtil.silent
         val concrete_var = ref NONE
         val earlier_variable =
           safe_rules concrete_cache truth_cs
             [concrete_var] (mkGoal (var concrete_var))
         val later_concrete =
           safe_rules concrete_cache cs [concrete_var] concrete
         val concrete_bound =
           unify (newState ()) ([], var concrete_var, body)
         val concrete_selected =
           safe_rules concrete_cache truth_cs
             [concrete_var] (mkGoal (var concrete_var))

         val resolved_cache = blastRule.newCache traceUtil.silent
         val resolved_var = ref NONE
         val resolved_stored =
           safe_rules resolved_cache cs [resolved_var] concrete
         val resolved_bound =
           unify (newState ()) ([], var resolved_var, body)
         val resolved_selected =
           safe_rules resolved_cache truth_cs
             [resolved_var] (mkGoal (var resolved_var))
       in
         conjunction concrete_rules andalso truth_rule variable_rules andalso
         newest_bound andalso conjunction newest_selected andalso
         blastRule.hitCount newest_cache = 1 andalso
         truth_rule earlier_variable andalso conjunction later_concrete andalso
         concrete_bound andalso conjunction concrete_selected andalso
         blastRule.hitCount concrete_cache = 1 andalso
         conjunction resolved_stored andalso resolved_bound andalso
         conjunction resolved_selected andalso
         blastRule.hitCount resolved_cache = 1
       end)

val _ =
  test
    ("each search run starts cold and then reuses its rule cache",
     fn () =>
       let
         val p = mk_var ("cache_search_p", bool)
         val q = mk_var ("cache_search_q", bool)
         val r = mk_var ("cache_search_r", bool)
         val pq = mk_conj (p, q)
         val goal = ([pq, pq], r)
         val claset = clasetLib.the_claset ()
         fun run () =
           #statistics
             (search_for_replay
               (Context.snapshot ()) claset 0 goal
                (fn proof => proof))
         val first = run ()
         val second = run ()
       in
         #rule_cache_hits first > 0 andalso
         #rule_cache_hits second > 0 andalso
         #rule_templates_taken first > 0 andalso
         #rule_templates_taken second > 0 andalso
         #rule_cache_hits first = #rule_cache_hits second andalso
         #rule_templates_taken first = #rule_templates_taken second
       end)

val _ =
  test
    ("successful hyp-subst has exact inference statistics",
     fn () =>
       let
         val alpha = Type.mk_vartype "'instrument_subst"
         val x = mk_var ("instrument_subst_x", alpha)
         val y = mk_var ("instrument_subst_y", alpha)
         val p = mk_var ("instrument_subst_p", alpha --> bool)
         val px = mk_comb (p, x)
         val py = mk_comb (p, y)
         val report =
           search_for_replay
             (Context.snapshot ()) clasetLib.empty_cs 0
             ([mk_eq (x, y), px], py) (fn proof => proof)
         val statistics = #statistics report
       in
         (case #result report of
              SOME proof =>
                List.exists
                  (fn blastSearch.HypSubst _ => true | _ => false)
                  (#script proof)
            | NONE => false) andalso
         #configured_depth statistics = 0 andalso
         #maximum_resource_cost statistics = 0 andalso
         #inferences_performed statistics = 2 andalso
         #branches_created statistics = 1 andalso
         #branches_closed statistics = 1 andalso
         #choices_pruned statistics = 0
       end)

(* src/HOL/Set.thy:1752 @ f7e02b7e.  [vimageE] hands the branch a
   parameter [x] with [f a = x], which the search would substitute at
   once.  The rule is used with the substitution made: the search takes
   the steps [vimageE] stated as [f a IN B ==> P] takes, and substitutes
   nothing. *)
val _ =
  test
    ("an elimination's parameter equation costs the search no step",
     fn () =>
       let
         val add_selims =
           clasetLib.add_rules
             {kind = clasetRules.Elim, safe = true, prio = NONE}
         val vimageE =
           prove
             (``!a f B P. a IN PREIMAGE f B ==>
                          (!x. f a = x ==> x IN B ==> P) ==> P``,
              REWRITE_TAC [IN_PREIMAGE] THEN PROVE_TAC [])
         val substituted =
           prove
             (``!a f B P. a IN PREIMAGE f B ==> (f a IN B ==> P) ==> P``,
              REWRITE_TAC [IN_PREIMAGE] THEN PROVE_TAC [])
         val goal =
           ([``(parameter_a:'a) IN PREIMAGE (parameter_f:'a -> 'b)
                                     parameter_B``],
            ``(parameter_f:'a -> 'b) parameter_a IN parameter_B``)
         fun run rule =
           search_for_replay (Context.snapshot ())
             (add_selims [("vimageE", rule)] clasetLib.empty_cs) 0 goal
             (fn proof => proof)
         val stated = run vimageE
         val expected = #statistics (run substituted)
       in
         (case #result stated of
              SOME proof =>
                not (List.exists
                       (fn blastSearch.HypSubst _ => true | _ => false)
                       (#script proof))
            | NONE => false) andalso
         #inferences_performed (#statistics stated) =
           #inferences_performed expected andalso
         #branches_created (#statistics stated) =
           #branches_created expected andalso
         blast_solves
           (tableauLib.BLAST_TAC [clasetLib.SElim vimageE]) goal
       end)

val _ =
  test
    ("admitted pseudo-safe rule has exact inference statistics",
     fn () =>
       let
         val p = mk_var ("instrument_safe_p", bool)
         val report =
           search_for_replay
             (Context.snapshot ()) clasetLib.empty_cs 0
             ([], mk_imp (p, p)) (fn proof => proof)
         val statistics = #statistics report
       in
         (case #result report of
              SOME proof =>
                List.exists
                  (fn blastSearch.SafeRule _ => true | _ => false)
                  (#script proof)
            | NONE => false) andalso
         #configured_depth statistics = 0 andalso
         #maximum_resource_cost statistics = 0 andalso
         #inferences_performed statistics = 2 andalso
         #branches_created statistics = 1 andalso
         #branches_closed statistics = 1 andalso
         #choices_pruned statistics = 0
       end)

val _ =
  test
    ("blast budget distinguishes cutoff from exhaustive failure",
     fn () =>
       let
         val p = mk_var ("budgeted_blast_p", bool)
         val limited =
           searchBudget.create
             {candidates = SOME 0, applications = NONE,
              normalization = NONE}
         val ample =
           searchBudget.create
             {candidates = SOME 10000, applications = SOME 100,
              normalization = SOME 10000}
         val cutoff =
           resumable_search
             (Context.snapshot ()) limited clasetLib.empty_cs
             0 ([], mk_imp (p, p)) (fn proof => proof)
         val proved =
           resumable_search
             (Context.snapshot ()) ample clasetLib.empty_cs
             0 ([], mk_imp (p, p)) (fn proof => proof)
         val exhausted =
           resumable_search (Context.snapshot ())
             (searchBudget.unbounded ()) clasetLib.empty_cs
             0 ([], p) (fn proof => proof)
       in
         (case cutoff of
              blastSearch.BudgetYielded {kind, usage, ...} =>
                kind = searchBudget.Candidate andalso
                #candidates usage = 0
            | _ => false) andalso
         (case proved of
              blastSearch.BudgetFinished
                {result = SOME _, statistics} =>
                  #cooperative_checkpoints (#phase statistics) =
                    #candidates (searchBudget.usage ample) +
                    #normalization (searchBudget.usage ample)
            | _ => false) andalso
         (case exhausted of
              blastSearch.BudgetFinished {result = NONE, ...} => true
            | _ => false) andalso
         #applications (searchBudget.usage ample) > 0 andalso
         #normalization (searchBudget.usage ample) > 0
       end)

val _ =
  test
    ("blast application and normalization limits have typed outcomes",
     fn () =>
       let
         val p = mk_var ("budgeted_blast_limit_p", bool)
         val goal = ([], mk_imp (p, p))
         fun run limits =
           resumable_search (Context.snapshot ())
             (searchBudget.create limits) clasetLib.empty_cs
             0 goal (fn proof => proof)
         val application =
           run
             {candidates = NONE, applications = SOME 0,
              normalization = NONE}
         val normalization =
           run
             {candidates = NONE, applications = NONE,
              normalization = SOME 0}
       in
         (case application of
              blastSearch.BudgetYielded {kind, usage, ...} =>
                kind = searchBudget.Application andalso
                #applications usage = 0
            | _ => false) andalso
         (case normalization of
              blastSearch.BudgetYielded {kind, usage, ...} =>
                kind = searchBudget.Normalization andalso
                #normalization usage = 0
            | _ => false)
       end)

val _ =
  test
    ("resumed tableau retains its fixed-depth work and proof",
     fn () =>
       let
         val p = mk_var ("resumed_blast_p", bool)
         val q = mk_var ("interleaved_blast_q", bool)
         val goal = ([], mk_imp (p, p))
         val small =
           searchBudget.create
             {candidates = SOME 10000, applications = SOME 1,
              normalization = SOME 10000}
         val large = searchBudget.unbounded ()
         val first =
           resumable_search
             (Context.snapshot ()) small clasetLib.empty_cs
             0 goal (fn proof => proof)
         val before_other = searchBudget.usage small
         val one_shot =
           resumable_search
             (Context.snapshot ()) large clasetLib.empty_cs
             0 ([], mk_imp (q, q)) (fn proof => proof)
         val after_other = searchBudget.usage small
         fun finish 0 _ = NONE
           | finish turns outcome =
               case outcome of
                   blastSearch.BudgetFinished report => SOME report
                 | blastSearch.BudgetYielded {kind, resume, ...} =>
                     (searchBudget.extend small kind 1;
                      finish (turns - 1) (resume ()))
         val completed = finish 10 first
       in
         (case (first, completed, one_shot) of
              (blastSearch.BudgetYielded
                 {kind = searchBudget.Application, resume, ...},
               SOME {result = SOME resumed, statistics = resumed_stats},
               blastSearch.BudgetFinished
                 {result = SOME ordinary, statistics = ordinary_stats}) =>
                ((ignore (resume ()); false)
                 handle Fail _ => true) andalso
                before_other = after_other andalso
                #applications (searchBudget.usage small) =
                  #applications (searchBudget.usage large) andalso
                #inferences_performed resumed_stats =
                  #inferences_performed ordinary_stats andalso
                length (#script resumed) = length (#script ordinary)
            | _ => false)
       end)

val _ =
  test
    ("a replay refusal yields even when another order finds the proof",
     fn () =>
       let
         val ctxt = Context.snapshot ()
         val cs = clasetLib.the_claset ()
         val target = ``Q (c:num):bool``
         fun check budget other reject =
           let
             val goal = ([``!x:num. Q x``, other], target)
             val charge = #candidate (searchBudget.charger budget)
             val calls = ref 0
             fun accept proof =
               (calls := !calls + 1;
                if !calls = 1 then
                  searchBudget.with_at_most budget searchBudget.Candidate 0
                    charge ()
                else if !calls = 2 andalso reject then
                  raise blastSearch.PROOF_FAILED
                else ();
                reconstruct ctxt goal proof)
           in
             case resumable_search ctxt budget cs 1 goal accept of
                 blastSearch.BudgetYielded
                   {kind = searchBudget.Candidate, usage, resume, ...} =>
                     !calls = 1 andalso usage = searchBudget.usage budget
                     andalso
                     (case resume () of
                          blastSearch.BudgetFinished
                            {result = SOME (SOME ([], validate)), ...} =>
                              !calls = (if reject then 3 else 2) andalso
                              Term.aconv (concl (validate [])) target
                        | _ => false)
               | _ => false
           end
         (* The longer assumption keeps the first order busy while the
            other offers a proof. Reject it on retry and search on. *)
         val x = ``x:num``
         fun atom i =
           mk_comb (mk_var ("Z" ^ Int.toString i, ``:num -> bool``), x)
         val long = mk_forall (x, list_mk_conj (List.tabulate (34, atom)))
       in
         check (searchBudget.unbounded ()) ``!x:num. P x`` false andalso
         check (searchBudget.unbounded ()) long true andalso
         check (searchBudget.child (searchBudget.unbounded ())
                  {candidates = NONE, applications = NONE,
                   normalization = NONE}) long true
       end)

val _ =
  test
    ("budgeted replay omits history and preserves search across yields",
     fn () =>
       let
         val ctxt = Context.snapshot ()
         val cs =
           add_sintros
             [("andI", boolTheory.AND_INTRO_THM)] clasetLib.empty_cs
         fun identity i =
           let val p = mk_var ("replay_branch_" ^ Int.toString i, bool)
           in mk_imp (p, p) end
         val target =
           List.foldl (fn (i, right) => mk_conj (identity i, right))
             (identity 0) (List.tabulate (12, fn i => i + 1))
         val goal = ([], target)

         fun run budget =
           let
             fun finish 0 count outcome = (count, outcome)
               | finish turns count outcome =
                   case outcome of
                       blastSearch.BudgetYielded {kind, resume, ...} =>
                         (searchBudget.extend budget kind 8;
                          finish (turns - 1) (count + 1) (resume ()))
                     | _ => (count, outcome)
             val result =
               finish 20 0
                 (resumable_search ctxt budget cs 0
                    goal (fn proof => proof))
           in
             (result, searchBudget.usage budget)
           end

         val ((unbounded_yields, unbounded), unbounded_usage) =
           run (searchBudget.unbounded ())
         val ((yields, resumed), resumed_usage) =
           run (searchBudget.create
                  {candidates = NONE, applications = SOME 1,
                   normalization = NONE})
       in
         case (unbounded, resumed) of
             (blastSearch.BudgetFinished
                {result = SOME whole, statistics = whole_stats},
              blastSearch.BudgetFinished
                {result = SOME replay, statistics = replay_stats}) =>
               unbounded_yields = 0 andalso yields > 0 andalso
               null (#trace whole) andalso null (#trace replay) andalso
               length (#script whole) = length (#script replay) andalso
               #inferences_performed whole_stats =
                 #inferences_performed replay_stats andalso
               #branches_created whole_stats =
                 #branches_created replay_stats andalso
               #choices_pruned whole_stats =
                 #choices_pruned replay_stats andalso
               #choices_pruned whole = #choices_pruned replay andalso
               #applications unbounded_usage =
                 #applications resumed_usage andalso
               (case blastReconstruct.reconstructWith ctxt goal replay of
                    SOME ([], validate) =>
                      Term.aconv (concl (validate [])) target
                  | _ => false)
           | _ => false
       end)

val _ =
  test
    ("safe fanout counts one inference and one extra branch",
     fn () =>
       let
         val p = mk_var ("instrument_fanout_p", bool)
         val q = mk_var ("instrument_fanout_q", bool)
         val cs =
           add_sintros
             [("andI", boolTheory.AND_INTRO_THM)] clasetLib.empty_cs
         val report =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = true, stop = fn () => false}
             cs 0 ([], mk_conj (p, q)) (fn proof => proof)
         val statistics = #statistics report
       in
         #completion report = blastSearch.Completed andalso
         not (Option.isSome (#result report)) andalso
         length (#fullTrace report) > 1 andalso
         #configured_depth statistics = 0 andalso
         #maximum_resource_cost statistics = 0 andalso
         #inferences_performed statistics = 1 andalso
         #branches_created statistics = 2 andalso
         #branches_closed statistics = 0 andalso
         #choices_pruned statistics = 0
       end)

val _ =
  test
    ("depth-0 unsafe nonclosing rule rejection is not counted",
     fn () =>
       let
         val x = mk_var ("instrument_unsafe_bound_x", bool)
         val p = mk_var ("instrument_unsafe_bound_p", bool --> bool)
         val cs =
           add_intros
             [("exists", EXISTS_INTRO_THM)] clasetLib.empty_cs
         val report =
           search_for_replay (Context.snapshot ()) cs 0
             ([], mk_exists (x, mk_comb (p, x)))
             (fn proof => proof)
         val statistics = #statistics report
       in
         not (Option.isSome (#result report)) andalso
         #configured_depth statistics = 0 andalso
         #maximum_resource_cost statistics = 0 andalso
         #inferences_performed statistics = 0 andalso
         #branches_created statistics = 1 andalso
         #branches_closed statistics = 0 andalso
         #choices_pruned statistics = 0
       end)

fun zero_measured_work depth (statistics : blastSearch.statistics) =
  #configured_depth statistics = depth andalso
  #maximum_resource_cost statistics = 0 andalso
  #inferences_performed statistics = 0 andalso
  #branches_created statistics = 1 andalso
  #branches_closed statistics = 0 andalso
  #choices_pruned statistics = 0 andalso
  #rule_cache_hits statistics = 0 andalso
  #rule_templates_taken statistics = 0 andalso
  #emergency_cleanup_assignments (#phase statistics) = 0 andalso
  #remaining_trail_assignments statistics = 0 andalso
  #cooperative_checkpoints (#phase statistics) > 0 andalso
  #candidate_rules_enumerated (#phase statistics) = 0 andalso
  #candidate_conversions_attempted (#phase statistics) = 0 andalso
  #safe_rule_attempts (#phase statistics) = 0 andalso
  #unsafe_rule_attempts (#phase statistics) = 0 andalso
  #rule_unification_attempts (#phase statistics) = 0 andalso
  #rule_unification_successes (#phase statistics) = 0 andalso
  #equality_substitution_attempts (#phase statistics) = 0 andalso
  #equality_substitution_successes (#phase statistics) = 0 andalso
  #literal_close_attempts (#phase statistics) = 0 andalso
  #literal_close_successes (#phase statistics) = 0

val _ =
  test
    ("initial cooperative stop prevents goal search work",
     fn () =>
       let
         val p = mk_var ("instrument_initial_stop_p", bool)
         val goal = ([``(\x:bool. x) ^p``], p)

         fun goal_run debug =
           let
             val polls = ref 0
             val reconstructions = ref 0
             fun stop () = (polls := !polls + 1; true)
             val ctxt = Context.snapshot ()
             fun search () =
               blastSearch.searchGoalMeasured ctxt
                 {debug = debug, stop = stop}
                 clasetLib.empty_cs 3 goal
                 (fn proof =>
                    (reconstructions := !reconstructions + 1; proof))
             val _ = Count.counting_thms true
             val _ = Count.reset_thm_count ()
             val report = Portable.finally
               (fn () => Count.counting_thms false) search ()
           in
             #total (Count.thm_count ()) = 0 andalso !polls = 1 andalso
             #cooperative_checkpoints
               (#phase (#statistics report)) = !polls andalso
             !reconstructions = 0 andalso
             #completion report = blastSearch.Interrupted andalso
             not (Option.isSome (#result report)) andalso
             #fullTrace report = [] andalso
             zero_measured_work 3 (#statistics report)
           end

       in
         goal_run false andalso goal_run true
       end)

val _ =
  test
    ("measured goal entry point has exact completion",
     fn () =>
       let
         val goal = ([], boolSyntax.T)
         val cs =
           add_sintros [("truth", boolTheory.TRUTH)]
             clasetLib.empty_cs

         fun check debug
               (report : blastSearch.proof blastSearch.measured_result)
               reconstructions =
           let
             val statistics = #statistics report
           in
             !reconstructions = 1 andalso
             #completion report = blastSearch.Completed andalso
             Option.isSome (#result report) andalso
             (debug = not (null (#fullTrace report))) andalso
             #configured_depth statistics = 0 andalso
             #maximum_resource_cost statistics = 0 andalso
             #inferences_performed statistics = 1 andalso
             #branches_created statistics = 1 andalso
             #branches_closed statistics = 1 andalso
             #choices_pruned statistics = 0 andalso
             #rule_cache_hits statistics = 0 andalso
             #rule_templates_taken statistics = 1 andalso
             #cooperative_checkpoints (#phase statistics) > 0 andalso
             #candidate_rules_enumerated (#phase statistics) = 1 andalso
             #candidate_conversions_attempted (#phase statistics) = 1 andalso
             #safe_rule_attempts (#phase statistics) = 1 andalso
             #unsafe_rule_attempts (#phase statistics) = 0 andalso
             #rule_unification_attempts (#phase statistics) = 1 andalso
             #rule_unification_successes (#phase statistics) = 1 andalso
             #equality_substitution_attempts (#phase statistics) = 1 andalso
             #equality_substitution_successes (#phase statistics) = 0 andalso
             #literal_close_attempts (#phase statistics) = 0 andalso
             #literal_close_successes (#phase statistics) = 0
           end

         fun goal_run debug =
           let
             val reconstructions = ref 0
             val report =
               blastSearch.searchGoalMeasured (Context.snapshot ())
                 {debug = debug, stop = fn () => false}
                 cs 0 goal
                 (fn proof =>
                    (reconstructions := !reconstructions + 1; proof))
           in
             check debug report reconstructions
           end

       in
         goal_run false andalso goal_run true
       end)

val _ =
  test
    ("cooperative interruption is distinct from completed exhaustion",
     fn () =>
       let
         val p = mk_var ("instrument_interrupt_p", bool)
         val q = mk_var ("instrument_interrupt_q", bool)
         val polls = ref 0
         val cs =
           add_sintros
             [("andI", boolTheory.AND_INTRO_THM)] clasetLib.empty_cs
         fun stop () = (polls := !polls + 1; true)
         val interrupted =
           blastSearch.searchGoalMeasured
             (Context.snapshot ()) {debug = true, stop = stop}
             cs 0 ([], mk_conj (p, q)) (fn proof => proof)
         val completed =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = true, stop = fn () => false}
             cs 0 ([], mk_conj (p, q)) (fn proof => proof)
         val partial = #statistics interrupted
         val final = #statistics completed
       in
         #completion interrupted = blastSearch.Interrupted andalso
         !polls > 0 andalso
         #completion completed = blastSearch.Completed andalso
         not (Option.isSome (#result interrupted)) andalso
         not (Option.isSome (#result completed)) andalso
         #inferences_performed partial <= #inferences_performed final andalso
         #branches_created partial <= #branches_created final andalso
         #branches_closed partial <= #branches_closed final andalso
         #cooperative_checkpoints (#phase partial) = !polls andalso
         #candidate_conversions_attempted (#phase partial) <=
           #candidate_rules_enumerated (#phase partial) andalso
         length (#fullTrace completed) > 1
       end)

val _ =
  test
    ("cooperative stop exceptions preserve their exact constructors",
     fn () =>
       let
         val p = mk_var ("instrument_stop_exception_p", bool)
         exception StopSentinel of int ref
         val sentinel = ref 17
         fun raises stop expected =
           (ignore
              (blastSearch.searchGoalMeasured (Context.snapshot ())
                 {debug = false, stop = stop}
                 clasetLib.empty_cs 0 ([], p) (fn proof => proof));
            false)
           handle StopSentinel actual =>
                    expected = 1 andalso actual = sentinel
                | blastSearch.PROOF_FAILED => expected = 2
                | _ => false
       in
         raises (fn () => raise StopSentinel sentinel) 1 andalso
         raises (fn () => raise blastSearch.PROOF_FAILED) 2
       end)

fun zero_phase_statistics (statistics : blastSearch.statistics) =
  #cooperative_checkpoints (#phase statistics) = 0 andalso
  #candidate_rules_enumerated (#phase statistics) = 0 andalso
  #candidate_conversions_attempted (#phase statistics) = 0 andalso
  #safe_rule_attempts (#phase statistics) = 0 andalso
  #unsafe_rule_attempts (#phase statistics) = 0 andalso
  #rule_unification_attempts (#phase statistics) = 0 andalso
  #rule_unification_successes (#phase statistics) = 0 andalso
  #equality_substitution_attempts (#phase statistics) = 0 andalso
  #equality_substitution_successes (#phase statistics) = 0 andalso
  #literal_close_attempts (#phase statistics) = 0 andalso
  #literal_close_successes (#phase statistics) = 0

val _ =
  test
    ("statistics-only search does no measured phase monitoring",
     fn () =>
       let
         val report =
           search_for_replay
             (Context.snapshot ()) clasetLib.empty_cs 0
             ([boolSyntax.T], boolSyntax.T) (fn proof => proof)
       in
         Option.isSome (#result report) andalso
         zero_phase_statistics (#statistics report)
       end)

fun script_view (proof : blastSearch.proof) =
  let
    fun origin (blastRule.Stored {is_elim, theorem}) =
          (if is_elim then "elim:" else "intro:") ^
          Parse.term_to_string (concl theorem)
      | origin blastRule.ImpIntro = "imp"
      | origin blastRule.AllIntro = "all"
    fun option NONE = "-"
      | option (SOME position) = Int.toString position
    fun mask changed =
      String.concat (map Bool.toString changed)
    fun hidden rule =
      String.concatWith "," (map option (#hidden_assumptions rule))
    fun step (blastSearch.HypSubst {equality, changed, ...}) =
          "subst:" ^ Int.toString equality ^ ":" ^ mask changed
      | step (blastSearch.CloseAssume {assumption}) =
          "assume:" ^ Int.toString assumption
      | step (blastSearch.CloseContradiction {negative, positive}) =
          "contradiction:" ^ Int.toString negative ^ ":" ^
          Int.toString positive
      | step (blastSearch.SafeRule {rule, updated, major, ...}) =
          "safe:" ^ Bool.toString updated ^ ":" ^ origin (#origin rule) ^
          ":" ^ option major ^ ":" ^ hidden rule
      | step blastSearch.DeferGoal = "defer"
      | step
          (blastSearch.UnsafeRule
            {rule, updated, duplicate, major}) =
          "unsafe:" ^ Bool.toString updated ^ ":" ^
          Bool.toString duplicate ^ ":" ^ origin (#origin rule) ^ ":" ^
          option major ^ ":" ^ hidden rule
  in
    map step (#script proof)
  end

fun selector_view ({script, ...} : blastSearch.proof) =
  let
    fun option NONE = "-"
      | option (SOME position) = Int.toString position
    fun mask changed =
      String.concat (map Bool.toString changed)
    fun step (blastSearch.HypSubst {equality, changed, ...}) =
          "subst:" ^ Int.toString equality ^ ":" ^ mask changed
      | step (blastSearch.CloseAssume {assumption}) =
          "assume:" ^ Int.toString assumption
      | step (blastSearch.CloseContradiction {negative, positive}) =
          "contr:" ^ Int.toString negative ^ ":" ^
          Int.toString positive
      | step (blastSearch.SafeRule {major, ...}) =
          "safe:" ^ option major
      | step blastSearch.DeferGoal = "defer"
      | step (blastSearch.UnsafeRule {major, duplicate, ...}) =
          "unsafe:" ^ option major ^ ":" ^ Bool.toString duplicate
  in
    map step script
  end

fun same_proof_options
      (NONE : blastSearch.proof option, NONE : blastSearch.proof option) = true
  | same_proof_options (SOME left, SOME right) =
      script_view left = script_view right andalso
      #branches_created left = #branches_created right andalso
      #branches_closed left = #branches_closed right andalso
      #choices_pruned left = #choices_pruned right
  | same_proof_options _ = false

(* Not the conversion counts: an ordinary search converts a rule when it
   reaches it, and a measured one converts every candidate at once. *)
fun same_old_statistics
      (left : blastSearch.statistics, right : blastSearch.statistics) =
  #configured_depth left = #configured_depth right andalso
  #maximum_resource_cost left = #maximum_resource_cost right andalso
  #inferences_performed left = #inferences_performed right andalso
  #branches_created left = #branches_created right andalso
  #branches_closed left = #branches_closed right andalso
  #choices_pruned left = #choices_pruned right andalso
  #rule_cache_hits left = #rule_cache_hits right

fun same_phase_statistics
      (left : blastSearch.statistics, right : blastSearch.statistics) =
  let
    val left_phase = #phase left
    val right_phase = #phase right
  in
    #cooperative_checkpoints left_phase =
      #cooperative_checkpoints right_phase andalso
    #candidate_rules_enumerated left_phase =
      #candidate_rules_enumerated right_phase andalso
    #candidate_conversions_attempted left_phase =
      #candidate_conversions_attempted right_phase andalso
    #safe_rule_attempts left_phase = #safe_rule_attempts right_phase andalso
    #unsafe_rule_attempts left_phase =
      #unsafe_rule_attempts right_phase andalso
    #rule_unification_attempts left_phase =
      #rule_unification_attempts right_phase andalso
    #rule_unification_successes left_phase =
      #rule_unification_successes right_phase andalso
    #equality_substitution_attempts left_phase =
      #equality_substitution_attempts right_phase andalso
    #equality_substitution_successes left_phase =
      #equality_substitution_successes right_phase andalso
    #literal_close_attempts left_phase =
      #literal_close_attempts right_phase andalso
    #literal_close_successes left_phase =
      #literal_close_successes right_phase
  end

fun same_cleanup_statistics
      (left : blastSearch.statistics, right : blastSearch.statistics) =
  #emergency_cleanup_assignments (#phase left) =
    #emergency_cleanup_assignments (#phase right) andalso
  #remaining_trail_assignments left =
    #remaining_trail_assignments right

fun trace_variables trace =
  List.concat
    (map
       (fn branches =>
          List.concat
            (map (fn (branch : blastSearch.branch) => #vars branch)
               branches))
       trace)

fun trace_has_assignment trace =
  List.exists (fn variable => Option.isSome (!variable))
    (trace_variables trace)

fun trace_is_unassigned trace =
  List.all (fn variable => not (Option.isSome (!variable)))
    (trace_variables trace)

fun same_list compare ([], []) = true
  | same_list compare (left :: lefts, right :: rights) =
      compare (left, right) andalso same_list compare (lefts, rights)
  | same_list compare _ = false

type alpha_comparator =
  {term : blastTerm.term * blastTerm.term -> bool,
   variable : blastTerm.var * blastTerm.var -> bool}

fun new_alpha_comparator () : alpha_comparator =
  let
    val variables = ref ([] : (blastTerm.var * blastTerm.var) list)
    val skolems = ref ([] : (string * string) list)

    fun bijection equal table (left, right) =
      case List.find (fn (known, _) => equal (left, known)) (!table) of
          SOME (_, known) => equal (right, known)
        | NONE =>
            if List.exists
                 (fn (_, known) => equal (right, known)) (!table)
            then false
            else (table := (left, right) :: !table; true)

    fun variable (left, right) =
      bijection (op =) variables (left, right) andalso
      (case (!left, !right) of
           (NONE, NONE) => true
         | (SOME left_term, SOME right_term) =>
             term (left_term, right_term)
         | _ => false)
    and term (Const (left, left_args), Const (right, right_args)) =
          left = right andalso same_list term (left_args, right_args)
      | term (Skolem (left, left_deps, _), Skolem (right, right_deps, _)) =
          bijection (op =) skolems (left, right) andalso
          same_list variable (left_deps, right_deps)
      | term (Fvar (left, _), Fvar (right, _)) = left = right
      | term (Goal, Goal) = true
      | term (False, False) = true
      | term (Var (left, _), Var (right, _)) = variable (left, right)
      | term (Bound left, Bound right) = left = right
      | term (Abs (_, left), Abs (_, right)) = term (left, right)
      | term (left_f $ left_x, right_f $ right_x) =
          term (left_f, right_f) andalso term (left_x, right_x)
      | term _ = false
  in
    {term = term, variable = variable}
  end

fun same_rule_lists_alpha (left_rules, right_rules) =
  let
    val compare = new_alpha_comparator ()
    fun same_origin
          (blastRule.Stored {is_elim = left, theorem = left_thm},
           blastRule.Stored {is_elim = right, theorem = right_thm}) =
          left = right andalso
          Term.aconv (concl left_thm) (concl right_thm)
      | same_origin (blastRule.ImpIntro, blastRule.ImpIntro) = true
      | same_origin (blastRule.AllIntro, blastRule.AllIntro) = true
      | same_origin _ = false
    fun same_rule (left : blastRule.tableau_rule,
                   right : blastRule.tableau_rule) =
      same_origin (#origin left, #origin right) andalso
      #term compare (#pattern left, #pattern right) andalso
      #hidden_assumptions left = #hidden_assumptions right andalso
      same_list
        (fn (left_premise, right_premise) =>
           same_list (#term compare) (left_premise, right_premise))
        (#premises left, #premises right)
  in
    same_list same_rule (left_rules, right_rules)
  end

val _ =
  test
    ("mixed rule cache paths keep stored locals separate",
     fn () =>
       let
         val predicate = mk_var ("copy_scope_P", bool --> bool)
         val x = mk_var ("copy_scope_x", bool)
         val theorem = cache_specialization predicate x
         val spec = {kind = clasetRules.Intro, safe = true, prio = NONE}
         val cs = clasetLib.empty_cs
           |> clasetLib.add_derived_rule spec ("scope_first", theorem)
           |> clasetLib.add_derived_rule spec ("scope_second", theorem)
         val branch = ref NONE
         val local_cell = ref NONE
         val imp = Const ({Thy = "min", Name = "==>"}, [])
         val formula = mkGoal (imp $ var branch $ var local_cell)
         val monitor : blastRule.monitor =
           {candidate = fn () => (), conversion = fn () => (),
            checkpoint = fn () => ()}
         fun plain cache = safe_rules cache cs [branch] formula
         fun measured cache =
           safe_rules_measured monitor cache cs [branch] formula
         fun locals rule = List.filter (fn cell => cell <> branch)
           (rule_cells rule)
         fun separate left right =
           List.all (fn cell => not (mem_var (cell, right))) left
         fun check cold warm =
           let
             val cache = blastRule.newCache traceUtil.silent
             val original = cold cache
             val reused = warm cache
             fun scoped [first, second, pseudo] =
                   (case (#origin first, #origin second, #origin pseudo) of
                        (blastRule.Stored _, blastRule.Stored _,
                         blastRule.ImpIntro) =>
                          not (null (locals first)) andalso
                          not (null (locals second)) andalso
                          separate (locals first) (locals second) andalso
                          separate (locals pseudo)
                            (locals first @ locals second) andalso
                          rule_skolem_dependencies first = [branch] andalso
                          rule_skolem_dependencies second = [branch]
                      | _ => false)
               | scoped _ = false
           in
             scoped original andalso scoped reused andalso
             separate (List.concat (map locals original))
               (List.concat (map locals reused)) andalso
             same_rule_lists_alpha (original, reused) andalso
             blastRule.hitCount cache = 1
           end
       in
         check plain measured andalso check measured plain
       end)

fun same_traces_alpha (left_trace, right_trace) =
  let
    val compare = new_alpha_comparator ()
    fun same_pair ((left, left_md), (right, right_md)) =
      left_md = right_md andalso #term compare (left, right)
    fun same_level ((left_safe, left_unsafe),
                    (right_safe, right_unsafe)) =
      same_list same_pair (left_safe, right_safe) andalso
      same_list same_pair (left_unsafe, right_unsafe)
    fun same_branch
          (left : blastSearch.branch, right : blastSearch.branch) =
      #lim left = #lim right andalso
      same_list (#variable compare) (#vars left, #vars right) andalso
      same_list (#term compare) (#lits left, #lits right) andalso
      same_list same_level (#pairs left, #pairs right)
    fun same_state (left, right) =
      same_list same_branch (left, right)
  in
    same_list same_state (left_trace, right_trace)
  end

val _ =
  test
    ("ordinary Stats and measured searches are observationally equivalent",
     fn () =>
       let
         val p = mk_var ("phase_equiv_p", bool)
         val q = mk_var ("phase_equiv_q", bool)
         val disj_cs =
           add_intros
             [("left", boolTheory.OR_INTRO_THM1),
              ("right", boolTheory.OR_INTRO_THM2)]
             clasetLib.empty_cs

         fun run cs depth goal reject_first =
           let
             fun continuation attempts proof =
               (attempts := !attempts + 1;
                if reject_first andalso !attempts = 1 then
                  raise blastSearch.PROOF_FAILED
                else proof)
             val ordinary_attempts = ref 0
             val stats_attempts = ref 0
             val measured_attempts = ref 0
             val ordinary =
               search_goal (Context.snapshot ()) cs depth goal
                 (continuation ordinary_attempts)
             val stats =
               search_for_replay
                 (Context.snapshot ()) cs depth goal
                 (continuation stats_attempts)
             val measured =
               blastSearch.searchGoalMeasured (Context.snapshot ())
                 {debug = false, stop = fn () => false}
                 cs depth goal (continuation measured_attempts)
           in
             #completion measured = blastSearch.Completed andalso
             !ordinary_attempts = !stats_attempts andalso
             !stats_attempts = !measured_attempts andalso
             same_proof_options (ordinary, #result stats) andalso
             same_proof_options (#result stats, #result measured) andalso
             same_old_statistics
               (#statistics stats, #statistics measured) andalso
             #emergency_cleanup_assignments
               (#phase (#statistics stats)) = 0 andalso
             #emergency_cleanup_assignments
               (#phase (#statistics measured)) = 0
           end
       in
         run clasetLib.empty_cs 0 ([p], p) false andalso
         run clasetLib.empty_cs 0 ([], p) false andalso
         run disj_cs 1 ([p, q], mk_disj (p, q)) true
       end)

val _ =
  test
    ("deterministic generated queries preserve measured candidate order",
     fn () =>
       let
         val p = mk_var ("phase_random_p", bool)
         val q = mk_var ("phase_random_q", bool)
         val r = mk_var ("phase_random_r", bool)
         val witness = mk_var ("phase_random_witness", bool)
         val consequent = mk_var ("phase_random_consequent", bool)
         val atoms = [p, q, r]
         val cs = clasetLib.the_claset ()
         (* The intermediate product stays below a 31-bit Int.maxInt. *)
         fun next seed = (seed * 25173 + 13849) mod 32768
         fun formula 0 seed =
               (List.nth (atoms, seed mod length atoms), next seed)
           | formula depth seed =
               let
                 val seed1 = next seed
                 val (left, seed2) = formula (depth - 1) seed1
                 val (right, seed3) = formula (depth - 1) seed2
                 val result =
                   case seed mod 4 of
                       0 => mk_imp (left, right)
                     | 1 => mk_conj (left, right)
                     | 2 => mk_disj (left, right)
                     | _ => mk_neg left
               in
                 (result, seed3)
               end
         fun check 0 _ = true
           | check count seed =
               let
                 val (query, seed') = formula 3 seed
                 (* This assumption is satisfiable by setting witness true;
                    the fresh consequent can independently be false. *)
                 val goal = ([mk_disj (query, witness)], consequent)
                 val stats =
                   search_for_replay
                     (Context.snapshot ()) cs 2 goal
                     (fn proof => proof)
                 val measured =
                   blastSearch.searchGoalMeasured (Context.snapshot ())
                     {debug = true, stop = fn () => false}
                     cs 2 goal (fn proof => proof)
                 val repeated =
                   blastSearch.searchGoalMeasured (Context.snapshot ())
                     {debug = true, stop = fn () => false}
                     cs 2 goal (fn proof => proof)
                 val measured_stats = #statistics measured
                 val repeated_stats = #statistics repeated
               in
                 not (Option.isSome (#result stats)) andalso
                 #completion measured = blastSearch.Completed andalso
                 not (Option.isSome (#result measured)) andalso
                 #completion repeated = blastSearch.Completed andalso
                 not (Option.isSome (#result repeated)) andalso
                 #inferences_performed measured_stats > 0 andalso
                 #candidate_rules_enumerated
                   (#phase measured_stats) > 0 andalso
                 not (null (#fullTrace measured)) andalso
                 same_proof_options (#result stats, #result measured) andalso
                 same_proof_options
                   (#result measured, #result repeated) andalso
                 same_old_statistics
                   (#statistics stats, measured_stats) andalso
                 same_old_statistics
                   (measured_stats, repeated_stats) andalso
                 same_phase_statistics
                   (measured_stats, repeated_stats) andalso
                 same_cleanup_statistics
                   (measured_stats, repeated_stats) andalso
                 same_traces_alpha
                   (#fullTrace measured, #fullTrace repeated) andalso
                 check (count - 1) seed'
               end
       in
         check 24 1
       end)

(* A formula's first rule usually closes or splits it, so its others are
   converted only if the search comes back for them. *)
val _ =
  test
    ("a formula's rules are converted as the search reaches them",
     fn () =>
       let
         val p = mk_var ("lazy_rule_p", bool)
         val q = mk_var ("lazy_rule_q", bool)
         val formula = mkGoal (blastRule.fromGoalTerm (mk_conj (p, q)))
         val swapped_intro =
           GENL [p, q]
             (DISCH q (DISCH p (CONJ (ASSUME p) (ASSUME q))))
         val cs =
           add_sintros
             [("lazy_andI", boolTheory.AND_INTRO_THM),
              ("lazy_swapped_andI", swapped_intro)]
             clasetLib.empty_cs
         val cache = blastRule.newCache traceUtil.silent
         val rules = blastRule.safeRules cache cs [] formula
         val reached = blastRule.templatesTaken cache
         val count = length (all_rules rules)
       in
         reached = 1 andalso count = 2 andalso
         blastRule.templatesTaken cache = 2
       end)

val _ =
  test
    ("measured rule conversion and cache hits preserve ordinary outputs",
     fn () =>
       let
         val p = mk_var ("phase_rule_p", bool)
         val q = mk_var ("phase_rule_q", bool)
         val formula =
           mkGoal (blastRule.fromGoalTerm (mk_conj (p, q)))
         val cs =
           add_sintros
             [("andI", boolTheory.AND_INTRO_THM)] clasetLib.empty_cs
         val ordinary_cache = blastRule.newCache traceUtil.silent
         val measured_cache = blastRule.newCache traceUtil.silent
         val polls = ref 0
         val candidates = ref 0
         val conversions = ref 0
         val monitor : blastRule.monitor =
           {checkpoint = fn () => polls := !polls + 1,
            candidate = fn () => candidates := !candidates + 1,
            conversion = fn () => conversions := !conversions + 1}
         val ordinary =
           safe_rules ordinary_cache cs [] formula
         val ordinary_hit =
           safe_rules ordinary_cache cs [] (mkGoal (rand formula))
         val measured =
           safe_rules_measured monitor measured_cache cs [] formula
         val measured_hit =
           safe_rules_measured monitor measured_cache cs [] formula

       in
         same_rule_lists_alpha (ordinary, measured) andalso
         same_rule_lists_alpha (ordinary, ordinary_hit) andalso
         same_rule_lists_alpha (measured, measured_hit) andalso
         !polls > 0 andalso !candidates = 1 andalso !conversions = 1 andalso
         blastRule.templatesTaken ordinary_cache =
           blastRule.templatesTaken measured_cache andalso
         blastRule.hitCount ordinary_cache = 1 andalso
         blastRule.hitCount measured_cache = 1
       end)

val _ =
  test
    ("an assigned variable-head goal reaches the entry made at its shape",
     fn () =>
       let
         val monitor : blastRule.monitor =
           {checkpoint = fn () => (), candidate = fn () => (),
            conversion = fn () => ()}
         val p = mk_var ("cache_goal_p", bool)
         val body = blastRule.fromGoalTerm (mk_imp (p, p))
         val rigid = mkGoal body
         (* Only a formula some rule applies to is cached.  The goal
            variable meets TRUTH, the implication only its pseudo-rule,
            and a bare variable nothing, so the rule a lookup returns
            shows which entry it reached. *)
         val truth_cs =
           add_sintros [("cache_goal_truth", boolTheory.TRUTH)]
             clasetLib.empty_cs
         fun reached rules =
           case rules of
               [{origin = blastRule.ImpIntro, ...} : blastRule.tableau_rule] =>
                 SOME true
             | [{origin = blastRule.Stored _, ...}] => SOME false
             | _ => NONE
         fun check acquire order =
           let
             val head = ref NONE
             val root = ref NONE
             val variable_head = mkGoal (var head)
             val variable_root = var root
             val cache = blastRule.newCache traceUtil.silent
             fun lookup formula = acquire cache truth_cs [] formula
             val inputs = order (rigid, variable_head, variable_root)
             val _ = List.app (ignore o lookup) inputs
             val _ = head := SOME body
             val _ = root := SOME rigid
             val agrees =
               List.all
                 (fn formula => reached (lookup formula) = SOME true)
                 [rigid, variable_head, variable_root]
             val _ = root := NONE
             val _ = head := NONE
           in
             agrees andalso reached (lookup rigid) = SOME true andalso
             reached (lookup variable_head) = SOME false andalso
             null (lookup variable_root) andalso
             blastRule.hitCount cache = 5
           end
         val orders =
           [fn (rigid, head, root) => [head, root, rigid],
            fn (rigid, head, root) => [rigid, root, head],
            fn (rigid, head, root) => [head, rigid, root]]
       in
         List.all
           (fn order =>
             check safe_rules order andalso
             check (safe_rules_measured monitor) order)
           orders
       end)

val _ =
  test
    ("rule alpha comparison preserves sharing, types and dependencies",
     fn () =>
       let
         fun rule pattern premises : blastRule.tableau_rule =
           {origin = blastRule.ImpIntro,
            pattern = pattern, premises = premises,
            hidden_assumptions = map (fn _ => NONE) premises,
            provenance = no_provenance}
         val shared_left = ref NONE
         val shared_right = ref NONE
         val broken_right = ref NONE
         val sharing_left =
           [rule (Const (test_name "sharing", []) $ var shared_left)
              [[var shared_left]]]
         val sharing_right =
           [rule (Const (test_name "sharing", []) $ var shared_right)
              [[var broken_right]]]
         val typed_left =
           [rule (Const (test_name "typed", [fvar "'a", fvar "'b"])) []]
         val typed_swapped =
           [rule (Const (test_name "typed", [fvar "'b", fvar "'a"])) []]
         val dependency_left = ref NONE
         val dependency_right = ref NONE
         val dependency_other = ref NONE
         val dependencies =
           [rule
              (skolem ("left_skolem",
                 [dependency_left, dependency_left])) []]
         val renamed_dependencies =
           [rule
              (skolem ("right_skolem",
                 [dependency_right, dependency_right])) []]
         val wrong_identity =
           [rule
              (skolem ("right_skolem",
                 [dependency_right, dependency_other])) []]
         val wrong_count =
           [rule (skolem ("right_skolem", [dependency_right])) []]
         val hidden_left : blastRule.tableau_rule list =
           [{origin = blastRule.ImpIntro,
             pattern = Const (test_name "hidden", []), premises = [[]],
             hidden_assumptions = [NONE], provenance = no_provenance}]
         val hidden_right : blastRule.tableau_rule list =
           [{origin = blastRule.ImpIntro,
             pattern = Const (test_name "hidden", []), premises = [[]],
             hidden_assumptions = [SOME 0], provenance = no_provenance}]
       in
         same_rule_lists_alpha (dependencies, renamed_dependencies) andalso
         not (same_rule_lists_alpha (sharing_left, sharing_right)) andalso
         not (same_rule_lists_alpha (typed_left, typed_swapped)) andalso
         not (same_rule_lists_alpha (dependencies, wrong_identity)) andalso
         not (same_rule_lists_alpha (dependencies, wrong_count)) andalso
         not (same_rule_lists_alpha (hidden_left, hidden_right))
       end)

val _ =
  test
    ("hidden provenance is identical on ordinary measured and cache paths",
     fn () =>
       let
         val p = mk_var ("hidden_parity_p", bool)
         val q = mk_var ("hidden_parity_q", bool)
         val r = mk_var ("hidden_parity_r", bool)
         val theorem =
           prove
             (list_mk_forall
                ([p, q, r],
                 mk_imp
                   (mk_conj (mk_neg p, q),
                    mk_imp (mk_imp (q, mk_imp (mk_neg r, p)), r))),
              PROVE_TAC [boolTheory.EXCLUDED_MIDDLE])
         val cs =
           clasetLib.add_selims [("hidden-parity", theorem)]
             clasetLib.empty_cs
         val formula =
           blastRule.fromGoalTerm (mk_conj (mk_neg p, q))
         val ordinary_cache = blastRule.newCache traceUtil.silent
         val measured_cache = blastRule.newCache traceUtil.silent
         val monitor : blastRule.monitor =
           {checkpoint = fn () => (), candidate = fn () => (),
            conversion = fn () => ()}
         val ordinary =
           safe_rules ordinary_cache cs [] formula
         val ordinary_hit =
           safe_rules ordinary_cache cs [] formula
         val measured =
           safe_rules_measured monitor measured_cache cs [] formula
         val measured_hit =
           safe_rules_measured monitor measured_cache cs [] formula
         fun hidden (rules : blastRule.tableau_rule list) =
           map #hidden_assumptions rules
       in
         (* The rule assumes the negated conclusion itself, so the
            classical form adds none of its own and the hidden assumption
            sits where the rule's own minor premise puts it. *)
         hidden ordinary = [[SOME 1]] andalso
         hidden ordinary_hit = hidden ordinary andalso
         hidden measured = hidden ordinary andalso
         hidden measured_hit = hidden ordinary andalso
         same_rule_lists_alpha (ordinary, ordinary_hit) andalso
         same_rule_lists_alpha (ordinary, measured) andalso
         same_rule_lists_alpha (measured, measured_hit) andalso
         blastRule.hitCount ordinary_cache = 1 andalso
         blastRule.hitCount measured_cache = 1
       end)

val _ =
  test
    ("conversion/query equivalence matrix covers all rule families",
     fn () =>
       let
         val p = mk_var ("phase_matrix_p", bool)
         val q = mk_var ("phase_matrix_q", bool)
         val r = mk_var ("phase_matrix_r", bool)
         val alpha = Type.mk_vartype "'phase_matrix"
         val x = mk_var ("phase_matrix_x", alpha)
         val pred = mk_var ("phase_matrix_pred", alpha --> bool)
         val qp = mk_conj (q, p)
         val qp_assumption = ASSUME qp
         val conjunctive_intro =
           GENL [p, q]
             (DISCH qp
                (CONJ (CONJUNCT2 qp_assumption)
                   (CONJUNCT1 qp_assumption)))
         val major = mk_disj (p, q)
         val side = mk_conj (mk_imp (q, r), mk_imp (p, r))
         val conjunctive_elim =
           prove (list_mk_forall
                    ([p, q, r], mk_imp (major, mk_imp (side, r))),
                  PROVE_TAC [])
         val specializing = cache_specialization pred x
         val safe_intro_cs =
           add_sintros
             [("matrix_canonical_intro", boolTheory.AND_INTRO_THM),
              ("matrix_conjunctive_intro", conjunctive_intro)]
             clasetLib.empty_cs
         val safe_elim_cs =
           clasetLib.add_selims
             [("matrix_canonical_elim", boolTheory.OR_ELIM_THM),
              ("matrix_conjunctive_elim", conjunctive_elim)]
             clasetLib.empty_cs
         val unsafe_intro_cs =
           add_intros
             [("matrix_left", boolTheory.OR_INTRO_THM1),
              ("matrix_right", boolTheory.OR_INTRO_THM2)]
             clasetLib.empty_cs
         val quantified_cs =
           add_sintros
             [("matrix_specialize", specializing)] clasetLib.empty_cs
         val polymorphic_cs =
           add_sintros
             [("matrix_refl", boolTheory.EQ_REFL)] clasetLib.empty_cs
         val conjunction =
           mkGoal (blastRule.fromGoalTerm (mk_conj (p, q)))
         val disjunction =
           mkGoal (blastRule.fromGoalTerm (mk_disj (p, q)))
         val assertion = blastRule.fromGoalTerm major
         val equality =
           mkGoal (blastRule.fromGoalTerm (mk_eq (x, x)))
         val specialized =
           mkGoal (blastRule.fromGoalTerm (mk_comb (pred, x)))
         val implication =
           mkGoal (blastRule.fromGoalTerm (mk_imp (p, q)))
         val universal =
           mkGoal
             (blastRule.fromGoalTerm
                (mk_forall (x, mk_comb (pred, x))))

         fun origin (blastRule.Stored {is_elim, theorem}) =
               (if is_elim then "elim:" else "intro:") ^
               Parse.term_to_string (concl theorem)
           | origin blastRule.ImpIntro = "pseudo:imp"
           | origin blastRule.AllIntro = "pseudo:all"
         fun origin_kind text =
           if String.isPrefix "elim:" text then "elim"
           else if String.isPrefix "intro:" text then "intro"
           else text
         fun rule_origin
               ({origin, ...} : blastRule.tableau_rule) = origin
         fun views rules = map (origin o rule_origin) rules

         fun check
               {safe, cs, formula, candidates, rule_count,
                origin_kinds, ...} =
           let
             val ordinary_cache = blastRule.newCache traceUtil.silent
             val measured_cache = blastRule.newCache traceUtil.silent
             val polls = ref 0
             val seen_candidates = ref 0
             val seen_conversions = ref 0
             val monitor : blastRule.monitor =
               {checkpoint = fn () => polls := !polls + 1,
                candidate =
                  fn () => seen_candidates := !seen_candidates + 1,
                conversion =
                  fn () => seen_conversions := !seen_conversions + 1}
             fun ordinary () =
               if safe then
                 safe_rules ordinary_cache cs [] formula
               else unsafe_rules ordinary_cache cs [] formula
             fun measured () =
               if safe then
                 safe_rules_measured monitor measured_cache cs []
                   formula
               else
                 unsafe_rules_measured monitor measured_cache cs []
                   formula
             val ordinary_miss = ordinary ()
             val ordinary_hit = ordinary ()
             val measured_miss = measured ()
             val measured_hit = measured ()
             val expected_view = views ordinary_miss
           in
             length ordinary_miss = rule_count andalso
             views measured_miss = expected_view andalso
             views ordinary_hit = expected_view andalso
             views measured_hit = expected_view andalso
             map origin_kind expected_view = origin_kinds andalso
             same_rule_lists_alpha (ordinary_miss, measured_miss) andalso
             same_rule_lists_alpha (ordinary_hit, measured_hit) andalso
             same_rule_lists_alpha (ordinary_miss, ordinary_hit) andalso
             same_rule_lists_alpha (measured_miss, measured_hit) andalso
             !polls > 0 andalso !seen_candidates = candidates andalso
             !seen_conversions = candidates andalso
             blastRule.templatesTaken ordinary_cache = candidates andalso
             blastRule.templatesTaken measured_cache = candidates andalso
             blastRule.hitCount ordinary_cache = 1 andalso
             blastRule.hitCount measured_cache = 1
           end

         val cases =
           [{name = "safe intro canonical/noncanonical conjunction",
             safe = true, cs = safe_intro_cs, formula = conjunction,
             candidates = 2, rule_count = 2,
             origin_kinds = ["intro", "intro"]},
            {name = "safe elim canonical/noncanonical conjunction",
             safe = true, cs = safe_elim_cs, formula = assertion,
             candidates = 2, rule_count = 2,
             origin_kinds = ["elim", "elim"]},
            {name = "unsafe intro ordering", safe = false,
             cs = unsafe_intro_cs, formula = disjunction,
             candidates = 2, rule_count = 2,
             origin_kinds = ["intro", "intro"]},
            {name = "quantified specialization", safe = true,
             cs = quantified_cs, formula = specialized,
             candidates = 1, rule_count = 1,
             origin_kinds = ["intro"]},
            {name = "typed polymorphic rule", safe = true,
             cs = polymorphic_cs, formula = equality,
             candidates = 1, rule_count = 1,
             origin_kinds = ["intro"]},
            {name = "implication pseudo-rule", safe = true,
             cs = clasetLib.empty_cs, formula = implication,
             candidates = 0, rule_count = 1,
             origin_kinds = ["pseudo:imp"]},
            {name = "universal pseudo-rule", safe = true,
             cs = clasetLib.empty_cs, formula = universal,
             candidates = 0, rule_count = 1,
             origin_kinds = ["pseudo:all"]}]
       in
         List.all check cases
       end)

val _ =
  test
    ("mixed cache hits freshen local rule cells",
     fn () =>
       let
         val p = mk_var ("mixed_cache_p", bool)
         val cs =
           add_intros
             [("mixed_ground", DISCH F boolTheory.TRUTH),
              ("mixed_mutable", GEN p (DISCH p boolTheory.TRUTH))]
             clasetLib.empty_cs
         val cache = blastRule.newCache traceUtil.silent
         val formula = mkGoal (blastRule.fromGoalTerm T)
         fun fetch () = unsafe_rules cache cs [] formula
         fun mutable_cells rules =
           case List.partition (null o rule_cells) rules of
               ([_], [rule]) => rule_cells rule
             | _ => raise Fail "expected one ground and one mutable rule"
         val initial = fetch ()
         val warm = fetch ()
         val assigned = mutable_cells warm
         val _ = List.app (fn cell => cell := SOME False) assigned
         val fresh = fetch ()
         val cells = mutable_cells fresh
         val monitor : blastRule.monitor =
           {candidate = fn () => (), conversion = fn () => (),
            checkpoint = fn () => ()}
         val measured_cache = blastRule.newCache traceUtil.silent
         val measured =
           unsafe_rules_measured monitor measured_cache cs [] formula
       in
         List.all (fn cell => !cell = NONE) cells andalso
         not (List.exists (fn cell => mem_var (cell, assigned)) cells) andalso
         same_rule_lists_alpha (initial, fresh) andalso
         same_rule_lists_alpha (measured, fresh) andalso
         blastRule.hitCount cache = 2
       end)

val _ =
  test
    ("completed measured searches have exact phase counters",
     fn () =>
       let
         val p = mk_var ("phase_exact_p", bool)
         val alpha = Type.mk_vartype "'phase_exact"
         val x = mk_var ("phase_exact_x", alpha)
         val y = mk_var ("phase_exact_y", alpha)
         val pred = mk_var ("phase_exact_pred", alpha --> bool)
         val existential = mk_var ("phase_exact_ex", bool)
         val predicate = mk_var ("phase_exact_ep", bool --> bool)

         fun measured cs depth goal =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = false, stop = fn () => false}
             cs depth goal (fn proof => proof)

         val literal =
           #statistics (measured clasetLib.empty_cs 0 ([p], p))
         val equality =
           #statistics
             (measured clasetLib.empty_cs 0
                ([mk_comb (pred, x), mk_eq (x, y)],
                 mk_comb (pred, y)))
         val unsafe =
           #statistics
             (measured
                (add_intros
                   [("exists", EXISTS_INTRO_THM)] clasetLib.empty_cs)
                1 ([], mk_exists
                         (existential,
                          mk_comb (predicate, existential))))
       in
         #cooperative_checkpoints (#phase literal) > 0 andalso
         #candidate_rules_enumerated (#phase literal) = 0 andalso
         #candidate_conversions_attempted (#phase literal) = 0 andalso
         #safe_rule_attempts (#phase literal) = 0 andalso
         #unsafe_rule_attempts (#phase literal) = 0 andalso
         #rule_unification_attempts (#phase literal) = 0 andalso
         #rule_unification_successes (#phase literal) = 0 andalso
         #equality_substitution_attempts (#phase literal) = 1 andalso
         #equality_substitution_successes (#phase literal) = 0 andalso
         #literal_close_attempts (#phase literal) = 1 andalso
         #literal_close_successes (#phase literal) = 1 andalso
         #cooperative_checkpoints (#phase equality) > 0 andalso
         #equality_substitution_attempts (#phase equality) = 3 andalso
         #equality_substitution_successes (#phase equality) = 1 andalso
         #literal_close_attempts (#phase equality) = 3 andalso
         #literal_close_successes (#phase equality) = 1 andalso
         #cooperative_checkpoints (#phase unsafe) > 0 andalso
         (* Two: the existential introduction is offered to the goal
            and to the negated goal the search defers, whose rules the
            unknown the branch then gains leaves as they were.  The
            witness goal is [x IN phase_exact_ep], whose IN head the
            index discriminates on, so the introduction, whose
            conclusion could never unify with it, is not offered to
            it. *)
         #candidate_rules_enumerated (#phase unsafe) = 2 andalso
         #candidate_conversions_attempted (#phase unsafe) = 2 andalso
         #safe_rule_attempts (#phase unsafe) = 0 andalso
         #unsafe_rule_attempts (#phase unsafe) = 1 andalso
         #rule_unification_attempts (#phase unsafe) = 1 andalso
         #rule_unification_successes (#phase unsafe) = 1
       end)

val _ =
  test
    ("rule attempt counters start after the preparation checkpoint",
     fn () =>
       let
         val truth_cs =
           add_sintros
             [("truth", boolTheory.TRUTH)] clasetLib.empty_cs
         val existential = mk_var ("phase_boundary_ex", bool)
         val predicate = mk_var ("phase_boundary_pred", bool --> bool)
         val exists_cs =
           add_intros
             [("exists", EXISTS_INTRO_THM)] clasetLib.empty_cs

         fun run cutoff cs depth goal =
           let
             val polls = ref 0
             fun stop () =
               (polls := !polls + 1; !polls >= cutoff)
           in
             blastSearch.searchGoalMeasured (Context.snapshot ())
               {debug = false, stop = stop} cs depth goal
               (fn proof => proof)
           end

         fun attempts safe statistics =
           if safe then #safe_rule_attempts (#phase statistics)
           else #unsafe_rule_attempts (#phase statistics)

         (* Rules are converted once and then reused, so a first run
            polls more often than the runs after it; the boundary is
            sought on the reused rules. *)
         fun boundary safe cs depth goal =
           let
             val _ = run (valOf Int.maxInt) cs depth goal
             fun seek cutoff =
               if cutoff > 1000 then NONE
               else
                 let
                   val report = run cutoff cs depth goal
                 in
                   if attempts safe (#statistics report) > 0 then
                     SOME (cutoff, report)
                   else seek (cutoff + 1)
                 end
           in
             case seek 1 of
                 NONE => false
               | SOME (cutoff, after) =>
                   let
                     val prior = run (cutoff - 1) cs depth goal
                     val prior_stats = #statistics prior
                     val after_stats = #statistics after
                   in
                     #completion prior = blastSearch.Interrupted andalso
                     #completion after = blastSearch.Interrupted andalso
                     attempts safe prior_stats = 0 andalso
                     #rule_unification_attempts
                       (#phase prior_stats) = 0 andalso
                     attempts safe after_stats = 1 andalso
                     #rule_unification_attempts
                       (#phase after_stats) = 1 andalso
                     #rule_unification_successes (#phase after_stats) = 0
                   end
           end
       in
         boundary true truth_cs 0 ([], boolSyntax.T) andalso
         boundary false exists_cs 1
           ([], mk_exists
             (existential, mk_comb (predicate, existential)))
       end)

val _ =
  test
    ("goal interruption abandons a large engine-owned trail exactly",
     fn () =>
       let
         val trail_length = 256
         fun variables 0 = []
           | variables count =
               mk_var
                 ("owned_interrupt_" ^ Int.toString count, bool) ::
               variables (count - 1)
         val variables = variables trail_length
         val body =
           List.foldr
             (fn (variable, rest) => mk_conj (variable, rest))
             boolSyntax.T variables
         val proposition =
           List.foldr
             (fn (variable, rest) => mk_exists (variable, rest))
             body variables
         val goal = ([], proposition)
         val cs =
           add_sintros
             [("owned-and", boolTheory.AND_INTRO_THM),
              ("owned-truth", boolTheory.TRUTH)]
             (add_intros
                [("owned-exists", EXISTS_INTRO_THM)]
                clasetLib.empty_cs)
         (* A first run converts the rules, so it polls more often
            than the runs after it: the runs measured reuse them. *)
         val _ =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = false, stop = fn () => false}
             cs trail_length goal (fn proof => proof)
         val completed_polls = ref 0
         val completed_continuations = ref 0
         val completed =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = false,
              stop = fn () =>
                (completed_polls := !completed_polls + 1; false)}
             cs trail_length goal
             (fn proof =>
                (completed_continuations :=
                   !completed_continuations + 1;
                 proof))
         val cutoff = !completed_polls

         fun interrupted_run () =
           let
             val polls = ref 0
             val continuations = ref 0
             val report =
               blastSearch.searchGoalMeasured (Context.snapshot ())
                 {debug = false,
                  stop = fn () =>
                    (polls := !polls + 1; !polls >= cutoff)}
                 cs trail_length goal
                 (fn proof =>
                    (continuations := !continuations + 1; proof))
           in
             (report, !polls, !continuations)
           end

         val (interrupted, interrupted_polls,
              interrupted_continuations) = interrupted_run ()
         val completed_statistics = #statistics completed
         val interrupted_statistics = #statistics interrupted
         val repeats = List.tabulate (4, fn _ => interrupted_run ())

         fun same_run (report, polls, continuations) =
           let
             val statistics = #statistics report
           in
             #completion report = blastSearch.Interrupted andalso
             not (Option.isSome (#result report)) andalso
             #fullTrace report = [] andalso polls = cutoff andalso
             continuations = 0 andalso
             same_old_statistics
               (interrupted_statistics, statistics) andalso
             same_phase_statistics
               (interrupted_statistics, statistics) andalso
             same_cleanup_statistics
               (interrupted_statistics, statistics)
           end
       in
         #completion completed = blastSearch.Completed andalso
         Option.isSome (#result completed) andalso
         !completed_continuations = 1 andalso cutoff > 0 andalso
         #completion interrupted = blastSearch.Interrupted andalso
         not (Option.isSome (#result interrupted)) andalso
         #fullTrace interrupted = [] andalso
         interrupted_polls = cutoff andalso
         interrupted_continuations = 0 andalso
         same_old_statistics
           (completed_statistics, interrupted_statistics) andalso
         same_phase_statistics
           (completed_statistics, interrupted_statistics) andalso
         #remaining_trail_assignments interrupted_statistics =
           trail_length andalso
         #emergency_cleanup_assignments
           (#phase interrupted_statistics) = 0 andalso
         List.all same_run repeats
       end)

val _ =
  test
    ("debug goal interruption retains a coherent owned-state trace",
     fn () =>
       let
         val witness = mk_var ("owned_debug_witness", bool)
         val goal = ([], mk_exists (witness, witness))
         val cs =
           add_sintros
             [("owned-debug-truth", boolTheory.TRUTH)]
             (add_intros
                [("owned-debug-exists", EXISTS_INTRO_THM)]
                clasetLib.empty_cs)
         (* A first run converts the rules, so it polls more often
            than the runs after it: the runs measured reuse them. *)
         val _ =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = false, stop = fn () => false}
             cs 1 goal (fn proof => proof)
         val completed_polls = ref 0
         val completed =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = true,
              stop = fn () =>
                (completed_polls := !completed_polls + 1; false)}
             cs 1 goal (fn proof => proof)
         val cutoff = !completed_polls
         val interrupted_polls = ref 0
         val continuations = ref 0
         val interrupted =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = true,
              stop = fn () =>
                (interrupted_polls := !interrupted_polls + 1;
                 !interrupted_polls >= cutoff)}
             cs 1 goal
             (fn proof =>
                (continuations := !continuations + 1; proof))
         val completed_statistics = #statistics completed
         val interrupted_statistics = #statistics interrupted
       in
         #completion completed = blastSearch.Completed andalso
         Option.isSome (#result completed) andalso cutoff > 0 andalso
         #completion interrupted = blastSearch.Interrupted andalso
         not (Option.isSome (#result interrupted)) andalso
         !interrupted_polls = cutoff andalso !continuations = 0 andalso
         not (null (#fullTrace interrupted)) andalso
         trace_has_assignment (#fullTrace interrupted) andalso
         length (#fullTrace completed) =
           length (#fullTrace interrupted) + 1 andalso
         same_old_statistics
           (completed_statistics, interrupted_statistics) andalso
         same_phase_statistics
           (completed_statistics, interrupted_statistics) andalso
         #remaining_trail_assignments interrupted_statistics = 1 andalso
         #emergency_cleanup_assignments (#phase interrupted_statistics) = 0
       end)

val _ =
  test
    ("goal continuation exceptions restore reachable owned assignments",
     fn () =>
       let
         exception GoalContinuationStop of int ref
         val sentinel = ref 37
         val witness = mk_var ("owned_continuation_witness", bool)
         val goal = ([], mk_exists (witness, witness))
         val cs =
           add_sintros
             [("owned-continuation-truth", boolTheory.TRUTH)]
             (add_intros
                [("owned-continuation-exists", EXISTS_INTRO_THM)]
                clasetLib.empty_cs)
         val saved = ref NONE
         val assigned_at_entry = ref false
         fun reject proof =
           (saved := SOME proof;
            assigned_at_entry := trace_has_assignment (#trace proof);
            raise GoalContinuationStop sentinel)

         fun restored () =
           case !saved of
               SOME proof => trace_is_unassigned (#trace proof)
             | NONE => false
       in
         (ignore
            (blastSearch.searchGoalMeasured (Context.snapshot ())
               {debug = false, stop = fn () => false}
               cs 1 goal reject);
          false)
         handle GoalContinuationStop actual =>
                  actual = sentinel andalso !assigned_at_entry andalso
                  restored ()
              | _ => false
       end)

val _ =
  test
    ("goal stop exceptions at live owned state restore and rethrow",
     fn () =>
       let
         exception GoalStop of int ref
         val sentinel = ref 41
         val witness = mk_var ("owned_stop_witness", bool)
         val goal = ([], mk_exists (witness, witness))
         val cs =
           add_sintros
             [("owned-stop-truth", boolTheory.TRUTH)]
             (add_intros
                [("owned-stop-exists", EXISTS_INTRO_THM)]
                clasetLib.empty_cs)
         (* A first run converts the rules, so it polls more often
            than the runs after it: the runs measured reuse them. *)
         val _ =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = false, stop = fn () => false}
             cs 1 goal (fn proof => proof)
         val calibration_polls = ref 0
         val calibration =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = true,
              stop = fn () =>
                (calibration_polls := !calibration_polls + 1; false)}
             cs 1 goal (fn proof => proof)
         val cutoff = !calibration_polls
         val polls = ref 0
         val continuations = ref 0
         fun stop () =
           (polls := !polls + 1;
            if !polls >= cutoff then raise GoalStop sentinel else false)
       in
         #completion calibration = blastSearch.Completed andalso
         #remaining_trail_assignments (#statistics calibration) = 1 andalso
         (ignore
            (blastSearch.searchGoalMeasured (Context.snapshot ())
              {debug = true, stop = stop}
               cs 1 goal
               (fn proof =>
                  (continuations := !continuations + 1; proof)));
          false)
         handle GoalStop actual =>
                  actual = sentinel andalso !polls = cutoff andalso
                  !continuations = 0
              | _ => false
       end)

val _ =
  test
    ("PROOF_FAILED event interruption keeps a coherent snapshot",
     fn () =>
       let
         val p = mk_var ("instrument_partial_backtrack_p", bool)
         val polls = ref 0
         val attempts = ref 0
         fun stop () =
           (polls := !polls + 1; !attempts = 1)
         fun reject proof =
           (attempts := !attempts + 1;
            if !attempts = 1 then raise blastSearch.PROOF_FAILED
            else proof)
         val report =
           blastSearch.searchGoalMeasured (Context.snapshot ())
             {debug = false, stop = stop}
             clasetLib.empty_cs 0 ([p, p], p) reject
         val statistics = #statistics report
         val coherent =
           !polls = #cooperative_checkpoints (#phase statistics) andalso
           !attempts = 1 andalso
           #inferences_performed statistics >= 1 andalso
           #branches_closed statistics >= 1 andalso
           #literal_close_attempts (#phase statistics) >=
             #literal_close_successes (#phase statistics) andalso
           #literal_close_successes (#phase statistics) >= 1
       in
         coherent andalso
         #completion report = blastSearch.Interrupted andalso
         not (Option.isSome (#result report)) andalso
         #fullTrace report = [] andalso
         #configured_depth statistics = 0 andalso
         #maximum_resource_cost statistics = 0 andalso
         #branches_created statistics = 1 andalso
         #choices_pruned statistics = 0
       end)

val _ =
  test
    ("successful backtracking search has exact complete instrumentation",
     fn () =>
       let
         val p = mk_var ("instrument_backtrack_p", bool)
         val q = mk_var ("instrument_backtrack_q", bool)
         val attempts = ref 0
         val cs =
           add_intros
             [("left", boolTheory.OR_INTRO_THM1),
              ("right", boolTheory.OR_INTRO_THM2)]
             clasetLib.empty_cs
         fun accept proof =
           (attempts := !attempts + 1;
            if !attempts = 1 then raise blastSearch.PROOF_FAILED
            else proof)
         val report =
           search_for_replay (Context.snapshot ()) cs 1
             ([p, q], mk_disj (p, q)) accept
         val statistics = #statistics report
       in
         !attempts = 2 andalso Option.isSome (#result report) andalso
         #configured_depth statistics = 1 andalso
         #maximum_resource_cost statistics = 1 andalso
         #inferences_performed statistics = 4 andalso
         #branches_created statistics = 1 andalso
         #branches_closed statistics = 2 andalso
         #choices_pruned statistics = 0
       end)

val _ =
  test
    ("a tableau search says whether its depth cut it",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val q = mk_var ("q", bool)
         val cs =
           add_intros [("left", boolTheory.OR_INTRO_THM1)]
             clasetLib.empty_cs
         fun outcome depth goal =
           let
             val {result, statistics} =
               search_for_replay (Context.snapshot ()) cs
                 depth goal (fn proof => proof)
           in
             (Option.isSome result, #cut_by_depth statistics)
           end
         val goal = ([p], mk_disj (p, q))
         val budget =
           searchBudget.create
             {candidates = SOME 0, applications = NONE,
              normalization = NONE}
         fun deeper goal =
           tableauLib.CS_BLAST_DEEPER_RESUMABLE budget cs 0 goal
             (Context.snapshot ())
         fun closes (blastSearch.BudgetFinished
                       {result = SOME ([], validation), ...}) =
               Term.aconv (concl (validation [])) (#2 goal)
           | closes _ = false
         fun closes_with_more
               (blastSearch.BudgetYielded {resume, ...}) =
               (searchBudget.extend budget searchBudget.Candidate 100000;
                closes (resume ()))
           | closes_with_more _ = false
         fun ends
               (blastSearch.BudgetFinished {result = NONE, ...}) = true
           | ends _ = false
       in
         outcome 0 goal = (false, true) andalso
         outcome 1 ([q], p) = (false, false) andalso
         closes_with_more (deeper goal) andalso ends (deeper ([q], p))
       end)

val _ =
  test
    ("initial blast formulae all receive the duplication flag",
     fn () =>
       let
         val p = fvar "p"
         val q = fvar "q"
         val branch = blastSearch.initBranch ([p, q], 3)
       in
         #lim branch = 3 andalso
         case #pairs branch of
             [(safe, [])] =>
               map (fn (formula, _) => formula) safe = [p, q] andalso
               List.all (fn (_, md) => md) safe
           | _ => false
       end)

val _ =
  test
    ("blast search closes propositional golden tautologies",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val q = mk_var ("q", bool)
         val cs = clasetLib.the_claset ()
         val reflexive = ([], mk_imp (p, p))
         val projection =
           ([], mk_imp (mk_conj (p, q), p))
         val commutation =
           ([], mk_imp (mk_disj (p, q), mk_disj (q, p)))
       in
         Option.isSome (try_goal
                         (Context.snapshot ()) cs 0 reflexive) andalso
         Option.isSome (try_goal
                         (Context.snapshot ()) cs 0 projection) andalso
         Option.isSome (try_goal
                         (Context.snapshot ()) cs 0 commutation)
       end)

val _ =
  test
    ("search records the complete six-step vocabulary",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val q = mk_var ("q", bool)
         val alpha = Type.mk_vartype "'a"
         val x = mk_var ("x", alpha)
         val y = mk_var ("y", alpha)
         val pred = mk_var ("P", alpha --> bool)
         val px = mk_comb (pred, x)
         val py = mk_comb (pred, y)
         val cs = clasetLib.the_claset ()
         val safe = try_goal
                      (Context.snapshot ()) cs 0 ([], mk_imp (p, p))
         val subst =
           try_goal
             (Context.snapshot ()) cs 0 ([mk_eq (x, y), px], py)
         val contr =
           try_goal (Context.snapshot ()) cs 0 ([p, mk_neg p], q)
         val exists =
           try_goal (Context.snapshot ()) cs 1
             ([], mk_exists (x, mk_eq (x, x)))
         fun scripts (SOME proof) = #script proof
           | scripts NONE = []
         val all =
           scripts safe @ scripts subst @
           scripts contr @ scripts exists
         fun has predicate = List.exists predicate all
       in
         has (fn blastSearch.HypSubst _ => true | _ => false) andalso
         has (fn blastSearch.CloseAssume _ => true | _ => false) andalso
         has
           (fn blastSearch.CloseContradiction _ => true | _ => false)
           andalso
         has (fn blastSearch.SafeRule _ => true | _ => false) andalso
         has (fn blastSearch.DeferGoal => true | _ => false) andalso
         has (fn blastSearch.UnsafeRule _ => true | _ => false)
       end)

val _ =
  test
    ("duplicate initial occurrences survive literal-choice backtracking",
     fn () =>
       let
         val p = mk_var ("provenance_duplicate_p", bool)
         val goal = ([p, p], p)
         val views = ref ([] : string list list)
         fun accept proof =
           case reconstruct
                  (Context.snapshot ()) goal proof of
               SOME ([], validation) =>
                 (ignore (validation []);
                  views := selector_view proof :: !views;
                  if length (!views) = 1 then
                    raise blastSearch.PROOF_FAILED
                  else proof)
             | _ => raise blastSearch.PROOF_FAILED
         val result =
           search_goal
             (Context.snapshot ()) clasetLib.empty_cs 0 goal accept
       in
         Option.isSome result andalso
         (* The oldest assumption, the last in the goal, is tried first. *)
         rev (!views) = [["assume:2"], ["assume:1"]]
       end)

val _ =
  test
    ("DeferGoal gives constructed negation its exact occurrence",
     fn () =>
       let
         val x = mk_var ("provenance_defer_x", bool)
         val a = mk_var ("provenance_defer_a", bool)
         val pred = mk_var ("provenance_defer_P", bool --> bool)
         val pa = mk_comb (pred, a)
         val goal = ([pa], mk_exists (x, mk_comb (pred, x)))
       in
         case reconstructed_search (Context.snapshot ())
           (clasetLib.the_claset ()) 1 goal of
             SOME (proof, ([], validation)) =>
               selector_view proof =
                 ["defer", "unsafe:1:true", "assume:2"] andalso
               (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("tokenless branch goals cannot masquerade as assumptions",
     fn () =>
       let
         val xset = mk_var ("provenance_xset", alpha --> bool)
         val yset = mk_var ("provenance_yset", alpha --> bool)
         val zset = mk_var ("provenance_zset", alpha --> bool)
         val union = pred_setSyntax.mk_union (yset, zset)
         val subset = pred_setSyntax.mk_subset
         val vset = mk_var ("provenance_vset", alpha --> bool)
         val goal =
           mk_eq
             (mk_eq (xset, union),
              list_mk_conj
                [subset (yset, xset), subset (zset, xset),
                 mk_forall
                   (vset,
                    mk_imp
                      (mk_conj
                         (subset (yset, vset), subset (zset, vset)),
                       subset (xset, vset)))])
         val cs =
           clasetLib.add_selims
             [("provenance-tokenless-negation", NOT_ELIM_THM)]
             (clasetLib.the_claset ())
       in
         (ignore
            (reconstructed_search (Context.snapshot ())
              cs 20 ([], goal));
          true)
       end)

(* A branch that closes only by contradicting a goal it had already parked
   as a literal: one of two conjunctions is proved from an assumption
   sharing a conjunct with both.  The parked goal is negated when an
   elimination rule whose premises carry a goal fires on the branch, and a
   goal negated without being contraposed leaves that negation no
   assumption occurrence, so the contradiction it forms is refused and the
   branch stays open on a complementary pair.  The atoms are constant
   applications because a variable-headed atom matches candidate rules and
   never parks. *)
val _ =
  test
    ("a parked goal's negation can close a branch",
     fn () =>
       let
         val member =
           pred_setSyntax.mk_in
             (mk_var ("parked_goal_x", Type.alpha),
              mk_var ("parked_goal_A", Type.alpha --> bool))
         val b = mk_var ("parked_goal_b", bool)
         val c = mk_var ("parked_goal_c", bool)
         val goal =
           ([mk_conj (member, mk_disj (b, c))],
            mk_disj (mk_conj (member, b), mk_conj (member, c)))
         val cs =
           clasetLib.add_selims
             [("parked-goal-conjunction", CONJ_ELIM_THM),
              ("parked-goal-disjunction", boolTheory.OR_ELIM_THM)]
             (add_sintros
                [("parked-goal-and", boolTheory.AND_INTRO_THM),
                 ("parked-goal-or", DISJ_CINTRO_THM)]
                clasetLib.empty_cs)
       in
         case reconstructed_search (Context.snapshot ()) cs 5 goal of
             SOME (_, ([], validation)) => (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("hidden elimination antecedent shifts exact child selectors",
     fn () =>
       let
         val p = mk_var ("provenance_hidden_p", bool)
         val q = mk_var ("provenance_hidden_q", bool)
         val r = mk_var ("provenance_hidden_r", bool)
         val theorem =
           prove
             (list_mk_forall
                ([p, q, r],
                 mk_imp
                   (mk_conj (mk_neg p, q),
                    mk_imp (mk_imp (q, mk_imp (mk_neg r, p)), r))),
              PROVE_TAC [boolTheory.EXCLUDED_MIDDLE])
         val cs =
           clasetLib.add_selims [("provenance-hidden", theorem)]
             (clasetLib.the_claset ())
         val goal = ([p, mk_conj (mk_neg p, q)], r)
       in
         case reconstructed_search (Context.snapshot ()) cs 0 goal of
             SOME (proof, ([], validation)) =>
               (* One hidden antecedent, not two: the rule assumes the
                  negated conclusion itself, so the classical form adds
                  none of its own. *)
               selector_view proof =
                 ["defer", "safe:3", "assume:4"] andalso
               (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("nonduplicate elimination deletes and renumbers its major",
     fn () =>
       let
         val p = mk_var ("provenance_delete_p", bool)
         val q = mk_var ("provenance_delete_q", bool)
         val r = mk_var ("provenance_delete_r", bool)
         val goal = ([r, mk_conj (p, q)], p)
         val cs =
           clasetLib.add_selims [("provenance-and", CONJ_ELIM_THM)]
             clasetLib.empty_cs
       in
         case reconstructed_search (Context.snapshot ()) cs 0 goal of
             SOME (proof, ([], validation)) =>
               selector_view proof = ["safe:2", "assume:2"] andalso
               (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("multi-child elimination clones tokens in stable child order",
     fn () =>
       let
         val p = mk_var ("provenance_children_p", bool)
         val q = mk_var ("provenance_children_q", bool)
         val r = mk_var ("provenance_children_r", bool)
         val goal =
           ([mk_disj (p, q), mk_imp (p, r), mk_imp (q, r)], r)
       in
         case reconstructed_search (Context.snapshot ())
           (clasetLib.the_claset ()) 0 goal of
             SOME (proof, ([], validation)) =>
               selector_view proof =
                 ["safe:3", "safe:3", "safe:3", "contr:2:1", "contr:3:1",
                  "assume:1", "assume:1"] andalso
               #branches_created proof > 1 andalso
               (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("duplicate elimination retains and moves back its exact major",
     fn () =>
       let
         val x = mk_var ("provenance_gamma_x", bool)
         val a = mk_var ("provenance_gamma_a", bool)
         val pred = mk_var ("provenance_gamma_P", bool --> bool)
         val universal = mk_forall (x, mk_comb (pred, x))
         val goal = ([universal], mk_comb (pred, a))
         val cs =
           add_elims
             [("provenance-all", FORALL_ELIM_THM)]
             clasetLib.empty_cs
       in
         case reconstructed_search (Context.snapshot ()) cs 1 goal of
             SOME (proof, ([], validation)) =>
               selector_view proof =
                 ["unsafe:1:true", "assume:1"] andalso
               (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("literal polarity records exact negative and positive representatives",
     fn () =>
       let
         val p = mk_var ("provenance_polarity_p", bool)
         val q = mk_var ("provenance_polarity_q", bool)
         val goal = ([p, mk_neg p], q)
       in
         case reconstructed_search (Context.snapshot ())
           clasetLib.empty_cs 0 goal of
             SOME (proof, ([], validation)) =>
               selector_view proof = ["contr:2:1"] andalso
               (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("unsafe depth and the deepening cap have exact accounting",
     fn () =>
       let
         val x = mk_var ("x", bool)
         val y = mk_var ("y", bool)
         val body = mk_conj (mk_eq (x, x), mk_eq (y, y))
         val goal = ([], mk_exists (x, mk_exists (y, body)))
         val cs = clasetLib.the_claset ()
         fun deepen limit =
           Lib.with_flag (tableauLib.depth_limit, limit)
             (fn () => blast_solves (tableauLib.BLAST_TAC []) goal) ()
       in
         !blastSearch.depth_limit = 20 andalso
         not (Option.isSome (try_goal
                              (Context.snapshot ()) cs 0 goal)) andalso
         not (Option.isSome (try_goal
                              (Context.snapshot ()) cs 1 goal)) andalso
         (case try_goal (Context.snapshot ()) cs 2 goal of
              SOME proof => #depth proof = 2
            | NONE => false) andalso
         not (deepen 1) andalso deepen 2
       end)

val _ =
  test
    ("gamma retention is requeued at the back of its level",
     fn () =>
       let
         val h = fvar "H"
         val first = (fvar "A", false)
         val second = (fvar "B", true)
       in
         blastSearch.requeueGamma (h, true) [first, second] true =
           [first, second, (h, true)] andalso
         blastSearch.requeueGamma (h, true) [first, second] false =
           [first, second]
       end)

val _ =
  test
    ("gamma requeue lets the next deferred formula run first",
     fn () =>
       let
         val x = mk_var ("x", bool)
         val b = mk_var ("b", bool)
         val p = mk_var ("P", bool --> bool)
         val q = mk_var ("Q", bool --> bool)
         val r = mk_var ("R", bool --> bool)
         val allp = mk_forall (x, mk_comb (p, x))
         val allq = mk_forall (x, mk_comb (q, x))
         val allr = mk_forall (x, mk_comb (r, x))
         val qb = mk_comb (q, b)
         val cs =
           add_elims
             [("allE", FORALL_ELIM_THM)] clasetLib.empty_cs
         (* Second in either order. *)
         val goal = ([allr, allq, allp], qb)
         fun isUnsafe (blastSearch.UnsafeRule _) = true
           | isUnsafe _ = false
       in
         not (Option.isSome (try_goal (Context.snapshot ()) cs 1 goal)) andalso
         (case try_goal (Context.snapshot ()) cs 2 goal of
              SOME proof =>
                #depth proof = 2 andalso
                length (List.filter isUnsafe (#script proof)) = 2
            | NONE => false)
       end)

val _ =
  test
    ("recursive premises share a level and nonrecursive ones do not",
     fn () =>
       let
         val pattern = Const (test_name "R", []) $ var (ref NONE)
       in
         blastSearch.recursivePremise pattern
           [Const (test_name "R", []) $ fvar "a"] andalso
         not (blastSearch.recursivePremise pattern
           [Const (test_name "S", []) $ fvar "a"])
       end)

val _ =
  test
    ("prune fires without a next-branch clash and stops on a clash",
     fn () =>
       let
         val changed = ref NONE
         val barrier = ref NONE
         val unrelated = ref NONE
         val choices = [(8, 3), (5, 3), (2, 2)]
         val trail = [changed, ref NONE, barrier, ref NONE,
                      ref NONE, ref NONE, ref NONE, ref NONE]
         fun plan branches next_vars =
           blastSearch.prunePlan
             {branches = branches, next_vars = next_vars,
              trail_mark = 10, trail = trail,
              choices = choices}
         val indirect = ref (SOME (var changed))
       in
         plan 3 [unrelated] = [(2, 2)] andalso
         plan 3 [changed] = choices andalso
         plan 3 [indirect] = choices andalso
         plan 3 [barrier] = [(5, 3), (2, 2)] andalso
         plan 1 [unrelated] = choices
       end)

val _ =
  test
    ("mayUndo and kill-all obey the crafted branch boundary",
     fn () =>
       let
         val old = [ref NONE]
         val newer = old @ [ref NONE]
         fun undo other updated vars =
           blastSearch.mayUndo
             {other_rules = other, updated = updated,
              old_vars = old, new_vars = vars}
       in
         blastSearch.instantiationPenalty 1 = 1 andalso
         blastSearch.instantiationPenalty 3 = 1 andalso
         blastSearch.instantiationPenalty 4 = 2 andalso
         blastSearch.instantiationPenalty 16 = 3 andalso
         undo true false newer andalso
         undo false true newer andalso
         undo false false old andalso
         not (undo false false newer) andalso
         blastSearch.killsAllAlternatives ~1 [[fvar "child"]] andalso
         not (blastSearch.killsAllAlternatives ~1 []) andalso
         not (blastSearch.killsAllAlternatives 0 [[fvar "child"]])
       end)

val _ =
  test
    ("mayUndo retries an unsafe alternative after PROOF_FAILED",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val q = mk_var ("q", bool)
         val attempts = ref 0
         val cs =
           add_intros
             [("left", boolTheory.OR_INTRO_THM1),
              ("right", boolTheory.OR_INTRO_THM2)]
             clasetLib.empty_cs
         fun accept proof =
           (attempts := !attempts + 1;
            if !attempts = 1 then raise blastSearch.PROOF_FAILED
            else proof)
         val result =
           search_goal (Context.snapshot ()) cs 1
             ([p, q], mk_disj (p, q)) accept
       in
         !attempts = 2 andalso Option.isSome result
       end)

val _ =
  test
    ("resumed tableau backtracks after failed reconstruction",
     fn () =>
       let
         val p = mk_var ("resumed_choice_p", bool)
         val q = mk_var ("resumed_choice_q", bool)
         val goal = ([p, q], mk_disj (p, q))
         val cs =
           add_intros
             [("left", boolTheory.OR_INTRO_THM1),
              ("right", boolTheory.OR_INTRO_THM2)]
             clasetLib.empty_cs
         val small =
           searchBudget.create
             {candidates = SOME 10000, applications = SOME 1,
              normalization = SOME 10000}
         val attempts = ref 0
         fun accept proof =
           (attempts := !attempts + 1;
            if !attempts = 1 then raise blastSearch.PROOF_FAILED
            else proof)
         val first =
           resumable_search
             (Context.snapshot ()) small cs 1 goal accept
         fun finish 0 _ = NONE
           | finish turns outcome =
               case outcome of
                   blastSearch.BudgetFinished {result, ...} => result
                 | blastSearch.BudgetYielded {kind, resume, ...} =>
                     (searchBudget.extend small kind 1;
                      finish (turns - 1) (resume ()))
         val resumed = finish 100 first
         val ordinary_attempts = ref 0
         fun ordinary_accept proof =
           (ordinary_attempts := !ordinary_attempts + 1;
            if !ordinary_attempts = 1 then
              raise blastSearch.PROOF_FAILED
            else proof)
         val ordinary = search_goal (Context.snapshot ())
           cs 1 goal ordinary_accept
       in
         (case first of
              blastSearch.BudgetYielded _ => true
            | _ => false) andalso
         !attempts = 2 andalso !ordinary_attempts = 2 andalso
         same_proof_options (resumed, ordinary)
       end)

val _ =
  test
    ("a yielded owned trail survives an interleaved tableau",
     fn () =>
       let
         val witness = mk_var ("resumed_owned_witness", bool)
         val goal = ([], mk_exists (witness, witness))
         val cs =
           add_sintros
             [("resumed-owned-truth", boolTheory.TRUTH)]
             (add_intros
                [("resumed-owned-exists", EXISTS_INTRO_THM)]
                clasetLib.empty_cs)
         val budget =
           searchBudget.create
             {candidates = SOME 10000, applications = SOME 1,
              normalization = SOME 10000}
         val first =
           resumable_search
             (Context.snapshot ()) budget cs 1 goal
             (fn proof => proof)
         val other =
           search_goal (Context.snapshot ()) clasetLib.empty_cs 0
             ([], ``resumed_other_p ==> resumed_other_p``)
             (fn proof => proof)
         fun finish 0 _ = NONE
           | finish turns outcome =
               case outcome of
                   blastSearch.BudgetFinished {result, ...} => result
                 | blastSearch.BudgetYielded {kind, resume, ...} =>
                     (searchBudget.extend budget kind 1;
                      finish (turns - 1) (resume ()))
         val resumed = finish 20 first
         val ordinary =
           search_goal
             (Context.snapshot ()) cs 1 goal (fn proof => proof)
       in
         (case first of
              blastSearch.BudgetYielded
                {trail_assignments, ...} => trail_assignments > 0
            | _ => false) andalso
         Option.isSome other andalso
         same_proof_options (resumed, ordinary)
       end)

val _ =
  test
    ("a sole pure gamma inference is not retried after PROOF_FAILED",
     fn () =>
       let
         val x = mk_var ("x", bool)
         val b = mk_var ("b", bool)
         val pred = mk_var ("P", bool --> bool)
         val pb = mk_comb (pred, b)
         val attempts = ref 0
         val cs =
           add_intros
             [("exists", EXISTS_INTRO_THM)]
             clasetLib.empty_cs
         fun reject _ =
           (attempts := !attempts + 1;
            raise blastSearch.PROOF_FAILED)
         val result =
           search_goal (Context.snapshot ()) cs 1
             ([pb], mk_exists (x, mk_comb (pred, x))) reject
       in
         !attempts = 1 andalso not (Option.isSome result)
       end)

val _ =
  test
    ("PROOF_FAILED re-enters the final literal choice point",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val attempts = ref 0
         fun accept proof =
           (attempts := !attempts + 1;
            if !attempts = 1 then raise blastSearch.PROOF_FAILED
            else proof)
         val result =
           search_goal
             (Context.snapshot ()) (clasetLib.the_claset ()) 0
             ([p, p], p) accept
       in
         !attempts = 2 andalso Option.isSome result
       end)

fun reconstructed cs depth goal =
  case reconstructed_search (Context.snapshot ()) cs depth goal of
      SOME (_, ([], validation)) =>
        SOME (validation [])
    | _ => NONE

fun has_step predicate ({script, ...} : blastSearch.proof) =
  List.exists predicate script

val _ =
  test
    ("Blast exact reconstruction rejects a corrupted assumption selector",
     fn () =>
       let
         val p = mk_var ("corrupt_assume_p", bool)
         val q = mk_var ("corrupt_assume_q", bool)
         val goal = ([q, p, p], p)
         fun corrupt_step (blastSearch.CloseAssume _) =
               blastSearch.CloseAssume {assumption = 1}
           | corrupt_step step = step
         fun corrupt (proof : blastSearch.proof) : blastSearch.proof =
           {script = map corrupt_step (#script proof),
            trace = #trace proof, depth = #depth proof,
            branches_created = #branches_created proof,
            branches_closed = #branches_closed proof,
            choices_pruned = #choices_pruned proof,
            goal_frees = #goal_frees proof}
       in
         case try_goal
                (Context.snapshot ()) clasetLib.empty_cs 0 goal of
             SOME (proof : blastSearch.proof) =>
               let
                 val corrupted = corrupt proof
                 val exact_script =
                   case #script proof of
                       [blastSearch.CloseAssume {assumption = 3}] => true
                     | _ => false
                 val original = reconstruct
                                  (Context.snapshot ())
                   goal proof
                 val rejected =
                   reconstruct
                     (Context.snapshot ()) goal corrupted
                 val reentry_attempts = ref 0
                 val reentry_views = ref ([] : string list list)
                 fun reject candidate =
                   let
                     val bad = corrupt candidate
                     val ordinary =
                       reconstruct
                         (Context.snapshot ()) goal bad
                     val _ = reentry_attempts := !reentry_attempts + 1
                     val _ =
                       reentry_views :=
                         selector_view candidate :: !reentry_views
                     val _ =
                       if not (Option.isSome ordinary)
                       then ()
                       else raise Fail "corrupt selector replay recovered"
                   in
                     raise blastSearch.PROOF_FAILED
                   end
                 val reentered =
                   search_goal (Context.snapshot ())
                     clasetLib.empty_cs 0 goal reject
               in
                 exact_script andalso
                 (case original of
                      SOME ([], validation) =>
                        (ignore (validation []); true)
                    | _ => false) andalso
                 not (Option.isSome rejected) andalso
                 not (Option.isSome reentered) andalso
                 !reentry_attempts = 4 andalso
                 rev (!reentry_views) =
                   [["assume:3"], ["assume:2"],
                    ["assume:3"], ["assume:2"]]
               end
           | NONE => false
       end)

fun reconstruction_succeeds result =
  case result of
      SOME ([], validation) => (ignore (validation []); true)
    | _ => false

val _ =
  test
    ("static-prefix tableau has all reconstruction API parity",
     fn () =>
       let
         val p = mk_var ("static_reconstruct_p", bool)
         val x = mk_var ("static_reconstruct_x", bool)
         val c = mk_var ("static_reconstruct_C", bool --> bool)
         val g = mk_var ("static_reconstruct_G", bool --> bool)
         val structured =
           mk_forall
             (x, mk_imp (mk_comb (c, x), mk_comb (g, x)))
         val goal = ([p, structured], mk_conj (p, structured))
         val proof =
           case try_goal (Context.snapshot ())
             (clasetLib.the_claset ()) 1 goal of
               SOME value => value
             | NONE => raise Fail "static-prefix tableau"
       in
         length (#script proof) = 3 andalso
         reconstruction_succeeds
           (blastReconstruct.reconstructWith (Context.snapshot ())
              goal proof) andalso
         reconstruction_succeeds
           (reconstruct (Context.snapshot ()) goal proof)
       end)

val _ =
  test
    ("quantified stored major reaches production reconstruction",
     fn () =>
       let
         val outer = mk_var ("quantified_reconstruct_x", Type.ind)
         val inner = mk_var ("quantified_reconstruct_y", Type.ind)
         val predicate =
           mk_var
             ("quantified_reconstruct_R",
              Type.ind --> Type.ind --> bool)
         val marker =
           mk_var
             ("quantified_reconstruct_S", Type.ind --> bool)
         val nested =
           mk_forall
             (inner,
              Term.list_mk_comb (predicate, [outer, inner]))
         val source =
           mk_forall
             (outer, mk_conj (nested, mk_comb (marker, outer)))
         val target = mk_forall (inner, mk_comb (marker, inner))
         val goal = ([source], target)
         val cs = clasetLib.the_claset ()
         val proof =
           case try_goal (Context.snapshot ()) cs 3 goal of
               SOME result => result
             | NONE => raise Fail "quantified reconstruction tableau"
       in
         case blastReconstruct.reconstructWith (Context.snapshot ())
                goal proof of
             SOME ([], validation) =>
               let val theorem = validation []
               in
                 (* Four: in the membership spelling the goal after the
                    delta step is the first-order literal
                    [sk IN quantified_reconstruct_S], which closes against
                    the derived assumption directly, with no deferral. *)
                 length (#script proof) = 4 andalso
                 Term.aconv (concl theorem) target andalso
                 HOLset.equal
                   (Thm.hypset theorem,
                    HOLset.fromList Term.compare [source])
               end
           | _ => false
       end)

val _ =
  test
    ("reconstruction goldens cover T2 and T3 under Tactical.VALID",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val q = mk_var ("q", bool)
         val assume_goal = ([p], p)
         val contradiction_goal = ([p, mk_neg p], q)
       in
         Option.isSome
           (reconstructed clasetLib.empty_cs 0 assume_goal) andalso
         Option.isSome
           (reconstructed clasetLib.empty_cs 0 contradiction_goal)
       end)

val _ =
  test
    ("measured close-contradiction has exact kernel-valid parity",
     fn () =>
       let
         val alpha = Type.mk_vartype "'measured_contradiction"
         val x = mk_var ("measured_contradiction_x", alpha)
         val a = mk_var ("measured_contradiction_a", alpha)
         val z = mk_var ("measured_contradiction_z", alpha)
         val f =
           mk_var
             ("measured_contradiction_f", alpha --> bool)
         val p = mk_var ("measured_contradiction_p", bool)
         val eta = mk_abs (x, mk_comb (f, x))
         val q = mk_eq (eta, f)
         val target = mk_comb (mk_abs (z, q), a)
         val goal = ([p, mk_neg p], target)
         fun exact theorem =
           Term.term_eq (concl theorem) (#2 goal) andalso
           HOLset.equal
             (Thm.hypset theorem,
              HOLset.fromList Term.compare (#1 goal))
       in
         case try_goal
                (Context.snapshot ()) clasetLib.empty_cs 0 goal of
             NONE => false
           | SOME proof =>
               (case reconstruct
                       (Context.snapshot ()) goal proof of
                    SOME ([], validation) =>
                      has_step
                        (fn blastSearch.CloseContradiction _ => true
                          | _ => false) proof andalso
                      exact (validation [])
                  | _ => false)
       end)

val _ =
  test
    ("stored and pseudo safe rules reconstruct with prefix stripping",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val q = mk_var ("q", bool)
         val x = mk_var ("x", bool)
         val cs =
           clasetLib.add_selims
             [("andE", CONJ_ELIM_THM)] clasetLib.empty_cs
         val stored = ([mk_conj (p, q)], p)
         val pseudo =
           ([], mk_forall (x, mk_imp (x, x)))
       in
         Option.isSome (reconstructed cs 0 stored) andalso
         Option.isSome
           (reconstructed clasetLib.empty_cs 0 pseudo)
       end)

val _ =
  test
    ("detailed stored replay has exact completed parity and counters",
     fn () =>
       let
         val p = mk_var ("measured_detailed_p", bool)
         val q = mk_var ("measured_detailed_q", bool)
         val goal = ([mk_conj (p, q)], p)
         val cs =
           clasetLib.add_selims
             [("andE", CONJ_ELIM_THM)] clasetLib.empty_cs
       in
         case try_goal (Context.snapshot ()) cs 0 goal of
             NONE => false
           | SOME proof =>
               has_step
                 (fn blastSearch.SafeRule _ => true
                   | _ => false) proof andalso
               reconstruction_succeeds
                 (blastReconstruct.reconstructWith (Context.snapshot ())
                    goal proof)
       end)

val _ =
  test
    ("timed-v2 reconstruction is exclusive bounded and API-equivalent",
     fn () =>
       let
         val p = mk_var ("timed_v2_reconstruct_p", bool)
         val q = mk_var ("timed_v2_reconstruct_q", bool)
         val r = mk_var ("timed_v2_reconstruct_r", bool)
         val goal = ([r, mk_conj (p, q)], p)
         val cs =
           clasetLib.add_selims
             [("timed-v2-reconstruct-andE", CONJ_ELIM_THM)]
             clasetLib.empty_cs
       in
         case try_goal (Context.snapshot ()) cs 0 goal of
             NONE => false
           | SOME proof =>
               reconstruction_succeeds
                 (blastReconstruct.reconstructWith (Context.snapshot ())
                    goal proof)
       end)


val _ =
  test
    ("T5 and T6 reconstruct a witness fixed by a later T2 close",
     fn () =>
       let
         val x = mk_var ("x", bool)
         val p = mk_var ("P", bool --> bool)
         val a = mk_var ("a", bool)
         val pa = mk_comb (p, a)
         val goal = ([pa], mk_exists (x, mk_comb (p, x)))
         val cs =
           add_intros
             [("existsI", EXISTS_INTRO_THM)] clasetLib.empty_cs
       in
         case reconstructed_search (Context.snapshot ()) cs 1 goal of
             SOME (proof, ([], validation)) =>
               has_step
                 (fn blastSearch.DeferGoal => true | _ => false)
                 proof andalso
               has_step
                 (fn blastSearch.UnsafeRule _ => true | _ => false)
                 proof andalso
               (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("gamma duplication moves the repeated major behind old assumptions",
     fn () =>
       let
         val x = mk_var ("x", bool)
         val a = mk_var ("a", bool)
         val p = mk_var ("P", bool --> bool)
         val q = mk_var ("Q", bool --> bool)
         val allp = mk_forall (x, mk_comb (p, x))
         val allq = mk_forall (x, mk_comb (q, x))
         val goal = ([allp, allq], mk_comb (q, a))
         val cs =
           add_elims
             [("allE", FORALL_ELIM_THM)] clasetLib.empty_cs
       in
         case reconstructed_search (Context.snapshot ()) cs 2 goal of
             SOME (proof, ([], validation)) =>
               has_step
                 (fn blastSearch.UnsafeRule {duplicate = true, ...} =>
                       true
                   | _ => false) proof andalso
               (ignore (validation []); true)
           | _ => false
       end)

(* blast.ML:749--755 substitutes a metavariable away on neither side, so
   a metavariable equated with a skolem parameter is eliminated on the
   right.  The replay sees that equation only once the metavariable is
   bound, when both sides can be substitutable, and the recorded side is
   the only record of which one the search removed; what the replay then
   does with it is pinned in clasetReplay's own tests. *)
val _ =
  test
    ("blast records the side a metavariable equation substitutes away",
     fn () =>
       let
         val alpha = Type.mk_vartype "'a"
         val x = mk_var ("recorded_side_x", alpha)
         val y = mk_var ("recorded_side_y", alpha)
         val c = mk_var ("recorded_side_c", alpha)
         val p = mk_var ("recorded_side_P", alpha --> bool)
         val goal =
           ([mk_forall
               (x,
                mk_exists
                  (y, mk_conj (mk_eq (x, y), mk_comb (p, y))))],
            mk_comb (p, c))
       in
         case reconstructed_search (Context.snapshot ())
           (clasetLib.the_claset ()) 1 goal of
             SOME (proof, ([], validation)) =>
               has_step
                 (fn blastSearch.HypSubst
                       {side = clasetStep.EliminateRight, ...} => true
                   | _ => false)
                 proof andalso
               (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("blast hyp-subst reorders affected assumptions before replay",
     fn () =>
       let
         val alpha = Type.mk_vartype "'a"
         val x = mk_var ("x", alpha)
         val y = mk_var ("y", alpha)
         val a = mk_var ("a", alpha)
         val p = mk_var ("P", alpha --> bool)
         val q = mk_var ("Q", alpha --> bool)
         val unchanged =
           mk_conj (mk_comb (p, a), mk_comb (q, a))
         val affected =
           mk_conj (mk_comb (p, x), mk_comb (q, y))
         val goal =
           ([affected, unchanged, mk_eq (x, y)], mk_comb (p, y))
         val cs =
           clasetLib.add_selims
             [("andE", CONJ_ELIM_THM)] clasetLib.empty_cs
       in
         case reconstructed_search (Context.snapshot ()) cs 0 goal of
             SOME (proof, ([], validation)) =>
               has_step
                 (fn blastSearch.HypSubst
                       {equality = 3, changed = [true, false], ...} => true
                   | _ => false)
                 proof andalso
               (case #script proof of
                    blastSearch.HypSubst
                      {equality = 3, changed = [true, false], ...} :: _ =>
                      true
                  | _ => false) andalso
               (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("hyp-subst affectedness preserves beta-redex branch order",
     fn () =>
       let
         val alpha = Type.mk_vartype "'a"
         val x = mk_var ("x", alpha)
         val y = mk_var ("y", alpha)
         val a = mk_var ("a", alpha)
         val c = mk_var ("c", alpha)
         val u = mk_var ("u", alpha)
         val z = mk_var ("z", alpha)
         val p = mk_var ("P", alpha --> alpha --> bool)
         fun pu left right =
           mk_comb (mk_comb (p, left), right)
         val constant_all = mk_forall (u, pu c u)
         val beta_assumption =
           mk_comb (mk_abs (z, constant_all), x)
         val affected_all = mk_forall (u, pu x u)
         val goal =
           ([mk_eq (x, y), beta_assumption, affected_all], pu c a)
         val cs =
           add_elims
             [("allE", FORALL_ELIM_THM)] clasetLib.empty_cs
       in
         Option.isSome (try_goal
                         (Context.snapshot ()) cs 2 goal) andalso
         Option.isSome (reconstructed cs 2 goal)
       end)

val _ =
  test
    ("hyp-subst reconstructs an equality with a beta-redex side",
     fn () =>
       let
         val alpha = Type.mk_vartype "'beta_subst"
         val x = mk_var ("beta_subst_x", alpha)
         val y = mk_var ("beta_subst_y", alpha)
         val a = mk_var ("beta_subst_a", alpha)
         val z = mk_var ("beta_subst_z", alpha)
         val p = mk_var ("beta_subst_P", alpha --> bool)
         val redex = mk_comb (mk_abs (z, x), a)
         val goal =
           ([mk_eq (redex, y), mk_comb (p, y)], mk_comb (p, redex))
         fun exact theorem =
           Term.term_eq (concl theorem) (#2 goal) andalso
           HOLset.equal
             (Thm.hypset theorem,
              HOLset.fromList Term.compare (#1 goal))
       in
         case try_goal
                (Context.snapshot ()) clasetLib.empty_cs 0 goal of
             NONE => false
           | SOME proof =>
               (case reconstruct
                       (Context.snapshot ()) goal proof of
                    SOME ([], validation) =>
                      has_step
                        (fn blastSearch.HypSubst _ => true | _ => false)
                        proof andalso
                      has_step
                        (fn blastSearch.CloseAssume _ => true | _ => false)
                        proof andalso
                      exact (validation [])
                  | _ => false)
       end)

val _ =
  test
    ("real reconstruction failure backtracks to a valid tableau rule",
     fn () =>
       let
         val alpha = Type.mk_vartype "'a"
         val x = mk_var ("backtrack_x", alpha)
         val y = mk_var ("backtrack_y", alpha)
         val pred = mk_var ("backtrack_P", alpha --> bool)
         val p = mk_comb (pred, x)
         val py = mk_comb (pred, y)
         val q = mk_var ("backtrack_q", bool)
         val r = mk_var ("backtrack_r", bool)
         val bad = Drule.ADD_ASSUM r boolTheory.OR_INTRO_THM1
         val goal = ([mk_eq (x, y), p, q], mk_disj (py, q))
         val cs =
           add_intros
             [("good-right", boolTheory.OR_INTRO_THM2),
              ("bad-left", bad)] clasetLib.empty_cs
         val attempts = ref 0
         val messages = ref ([] : string list)
         val old_trace = HOLFlags.current_trace "blast.trace"
         fun accept proof =
           let
             val _ = attempts := !attempts + 1
           in
             case reconstruct
                    (Context.snapshot ()) goal proof of
                 SOME result => (proof, result)
               | NONE => raise blastSearch.PROOF_FAILED
           end
         val _ = HOLFlags.set_trace "blast.trace" 1
         val result =
           Lib.with_flag (Feedback.MESG_outstream,
             fn message => messages := message :: !messages)
             (fn () => search_goal
                         (Context.snapshot ()) cs 1 goal accept) ()
         val _ = HOLFlags.set_trace "blast.trace" old_trace
         val traced =
           List.exists
             (String.isSubstring "PROOF FAILED for depth 1")
             (!messages)
       in
         !attempts = 2 andalso traced andalso
         case result of
             SOME (proof, ([], validation)) =>
               has_step
                 (fn blastSearch.HypSubst _ => true | _ => false)
                 proof andalso
               (ignore (validation []); true)
           | _ => false
       end)

val _ =
  test
    ("a tableau with only an unreconstructible rule fails cleanly",
     fn () =>
       let
         val p = mk_var ("p", bool)
         val q = mk_var ("q", bool)
         val r = mk_var ("r", bool)
         val bad = Drule.ADD_ASSUM r boolTheory.OR_INTRO_THM1
         val goal = ([p], mk_disj (p, q))
         val cs =
           add_intros
             [("bad-left", bad)] clasetLib.empty_cs
       in
         case try_goal (Context.snapshot ()) cs 1 goal of
             NONE => false
           | SOME proof =>
               not (Option.isSome
                 (blastReconstruct.reconstructWith (Context.snapshot ())
                    goal proof)) andalso
               not (Option.isSome
                 (reconstructed_search (Context.snapshot ()) cs 1 goal))
       end)

fun blast_error_message action =
  (action (); NONE)
  handle HOL_ERR error => SOME (Feedback.message_of error)

(* A supplied fact whose type variables no goal variable fixes reaches
   the search with fresh ones, which [Type.gen_tyvar] names.  Querying
   the rule nets decodes those names again: no user wrote them, so
   nothing warns. *)
val _ =
  test
    ("BLAST_DEPTH_TAC raises no warning for a fact's fresh type variables",
     fn () =>
       let
         val output = ref ([] : string list)
         fun collect text = output := text :: !output
         val goal =
           ([], ``!R A B XS YS.
                    (!x. x IN A ==> ?y. y IN B /\ R x y) ==>
                    (!xs. xs IN XS ==>
                          ?ys. ys IN YS /\ LIST_REL R xs ys) ==>
                    !z. (?h t. h IN A /\ t IN XS /\ z = h::t) ==>
                        ?w. (?h t. h IN B /\ t IN YS /\ w = h::t) /\
                            LIST_REL R z w``)
         val _ =
           Lib.with_flag (Feedback.WARNING_outstream, collect)
             (fn () =>
                blast_error_message
                  (fn () =>
                     test_valid
                       (tableauLib.BLAST_DEPTH_TAC 1
                          [listTheory.LIST_REL_CONS1]) goal)) ()
       in
         null (!output)
       end)

(* An assumed implication whose premise is headed by a bound variable
   applies to every literal, so the search explodes long before the
   largest bound.  As in Isabelle, only the bound or an interrupt ends it,
   and the interrupt must take effect promptly.  The implication is not
   cited: a citation has a second reading, and that one has a budget. *)
val _ =
  test
    ("BLAST_TAC yields an exploding search to a time limit",
     fn () =>
       let
         val goal =
           ([``!P (x:'a). P x ==> P (f x)``], ``(p:'a -> bool) a ==> q b``)
         val timer = Timer.startRealTimer ()
         val timed_out =
           autoTestTimeout.preempt (Time.fromSeconds 2)
             (fn () =>
                (test_valid (tableauLib.BLAST_TAC []) goal; false))
             ()
           handle autoTestTimeout.TIMEOUT _ => true
       in
         timed_out andalso
         Time.< (Timer.checkRealTimer timer, Time.fromSeconds 5)
       end)

(* A swapped introduction's minor premise keeps its own quantified
   conclusion, which the replay goal leaves standing rather than
   discharging.  The duplicated major must still arrive as that goal's
   first assumption: the engine moves it to the back to match the
   tableau's own branch order, and moving anything else there puts every
   recorded assumption position below it out by one. *)
val _ =
  test
    ("a duplicating elim replays a quantified premise in order",
     fn () =>
       let
         val alpha = Type.mk_vartype "'a"
         val beta = Type.mk_vartype "'b"
         val f = mk_var ("dup_order_f", alpha --> beta)
         val h = mk_var ("dup_order_h", alpha --> beta)
         val x1 = mk_var ("dup_order_x1", alpha)
         val x2 = mk_var ("dup_order_x2", alpha)
         val one_one =
           Drule.GEN_ALL
             (Conv.CONV_RULE (Conv.RHS_CONV Thm.BETA_CONV)
               (Thm.AP_THM boolTheory.ONE_ONE_DEF h))
         val injective =
           list_mk_forall ([x1, x2],
             mk_imp
               (mk_eq (mk_comb (f, x1), mk_comb (f, x2)), mk_eq (x1, x2)))
         val goal = ([injective], boolSyntax.mk_icomb (``ONE_ONE``, f))
         val cs =
           List.foldl
             (fn ((spec, named), claset) =>
                 clasetLib.add_rule
                   {kind = #kind spec, safe = false, prio = NONE}
                   named claset)
             clasetLib.empty_cs
             (clasetLib.iff_rules "dup_order" one_one)
       in
         (case try_goal (Context.snapshot ()) cs 1 goal of
              NONE => false
            | SOME proof =>
                Option.isSome
                  (blastReconstruct.reconstructWith (Context.snapshot ())
                     goal proof)) andalso
         blast_solves (tableauLib.CS_BLAST_DEPTH_TAC cs 1) goal
       end)

val _ =
  test
    ("blast entry points clearly reject Simp and Iff markers",
     fn () =>
       let
         val goal = ([], boolSyntax.T)
         fun rejected (marker, expected) =
           let
             val actions =
               [fn () =>
                  ignore (tableauLib.BLAST_TAC [marker] goal
                    (Context.snapshot())),
                fn () =>
                  ignore (tableauLib.BLAST_DEPTH_TAC 0 [marker] goal
                    (Context.snapshot())),
                fn () => ignore (tableauLib.tryIt 0 [marker] goal)]
           in
             List.all
               (fn action => blast_error_message action = SOME expected)
               actions
           end
       in
         rejected
           (clasetLib.Simp boolTheory.TRUTH,
            "Simp marker requires a tactic with a simpset") andalso
         rejected
           (clasetLib.Iff boolTheory.TRUTH,
            "Iff marker requires a tactic with a simpset")
       end)

(* True when the tactic does not close the goal within the budget --
   whether it fails outright or simply runs over.  Expected-failure
   entries assert this, so a search that becomes fast enough turns the
   suite red rather than passing silently. *)
fun blast_exceeds budget tactic goal =
  let
    val started = Time.now ()
    val solved =
      autoTestTimeout.apply budget (fn () => not (blast_fails tactic goal)) ()
      handle autoTestTimeout.TIMEOUT _ => false
  in
    not (solved andalso Time.< (Time.- (Time.now (), started), budget))
  end

val _ =
  test
    ("public BLAST tactics solve golden goals under Tactical.VALID",
     fn () =>
       let
         val p = mk_var ("public_p", bool)
         val x = mk_var ("public_x", bool)
         val y = mk_var ("public_y", bool)
         val body = mk_conj (mk_eq (x, x), mk_eq (y, y))
         val nested =
           ([], mk_exists (x, mk_exists (y, body)))
       in
         blast_solves (tableauLib.BLAST_TAC [])
           ([], mk_imp (p, p)) andalso
         blast_fails (tableauLib.BLAST_DEPTH_TAC 1 []) nested andalso
         blast_solves (tableauLib.BLAST_DEPTH_TAC 2 []) nested
       end)

val _ =
  test
    ("CS_BLAST_DEPTH_TAC searches exactly the supplied bound",
     fn () =>
       let
         val x = mk_var ("raw_depth_x", bool)
         val y = mk_var ("raw_depth_y", bool)
         val body = mk_conj (mk_eq (x, x), mk_eq (y, y))
         val goal = ([], mk_exists (x, mk_exists (y, body)))
         val cs = clasetLib.the_claset ()
       in
         blast_fails (tableauLib.CS_BLAST_DEPTH_TAC cs 1) goal andalso
         Lib.with_flag (tableauLib.depth_limit, ~1)
           (fn () =>
              blast_solves
                (tableauLib.CS_BLAST_DEPTH_TAC cs 2) goal) ()
       end)

(* Blast holds the goal's [v b] as the membership [b IN v], and the rule's
   [~P b] meets it.  As they stand the two give [P := $IN b] and [b := v],
   which puts a set where the rule wants a boolean; only the membership
   unfolded, [P := v] and [b := b], is a proof the kernel can replay. *)
val _ =
  test
    ("a rule's applied unknowns meet a membership at their types",
     fn () =>
       let
         val swapped_cases =
           prove (``!P b r. ~P b ==> (~r ==> P T) ==> (~r ==> P F) ==> r``,
                  PROVE_TAC [boolTheory.bool_INDUCT])
         val cs =
           add_elims [("swapped_bool_cases", swapped_cases)]
             clasetLib.empty_cs
         val v = mk_var ("typed_cases_v", bool --> bool)
         val b = mk_var ("typed_cases_b", bool)
         val goal =
           ([mk_neg (mk_comb (v, b)), mk_comb (v, T), mk_comb (v, F)], F)
       in
         blast_solves (tableauLib.CS_BLAST_DEPTH_TAC cs 1) goal
       end)

(* A rule's [?P v] instantiated with the goal's predicate [p] builds
   [p v], where blast holds the goal's own [p v] as [v IN p].  The two
   are one proposition and close the branch, as in Isabelle, where both
   are [p v].  The rules are a destruction about [OPTION_ALL] and an
   elimination about [EVERY]; the goal's [p] is a free variable, a bound
   one, and a set written as one. *)
val _ =
  test
    ("a rule's instance of a goal's bare predicate meets its membership",
     fn () =>
       let
         val option_all_d =
           prove (``!P x v. OPTION_ALL P x ==> x = SOME (v : 'a) ==> P v``,
                  PROVE_TAC [optionTheory.OPTION_ALL_def])
         val every_cons_e =
           prove (``!P h t R. EVERY P (h :: t) ==>
                              (P (h : 'a) ==> EVERY P t ==> R) ==> R``,
                  REWRITE_TAC [listTheory.EVERY_DEF] THEN PROVE_TAC [])
         val rules =
           [clasetLib.Dest option_all_d, clasetLib.Elim every_cons_e]
       in
         List.all
           (fn goal =>
              blast_solves (tableauLib.BLAST_DEPTH_TAC 4 rules) ([], goal))
           [``OPTION_ALL p x ==> x = SOME (v : 'a) ==> p v``,
            ``OPTION_ALL p x ==> x = SOME (v : 'a) ==> v IN p``,
            ``!p. OPTION_ALL p x ==> x = SOME (v : 'a) ==> p v``,
            ``EVERY (p : 'a -> bool) (h :: t) ==>
              (p h ==> EVERY p t ==> r) ==> r``,
            ``!p. EVERY (p : 'a -> bool) (h :: t) ==>
                  (p h ==> EVERY p t ==> r) ==> r``]
       end)

(* An instance of [!s x. x IN s ==> r] holds [?x IN ?s], whose unknowns
   head nothing in the elimination that made them and carry no type.
   Unfolded, the membership is [?s ?x], which as an untyped head meets
   [a SUBSET b] as [?s := $SUBSET a] and [?x := b], an instance the
   kernel cannot replay; at the membership's item type it meets only a
   predicate on that type, such as [f a]. *)
val _ =
  test
    ("an instance's unknown set meets an application at its type",
     fn () =>
       let
         val cs =
           clasetLib.add_rules
             {kind = clasetRules.Elim, safe = true, prio = NONE}
             [("impE", IMP_CELIM_THM)]
             (add_elims [("allE", FORALL_ELIM_THM)] clasetLib.empty_cs)
         val members = ``!(s:'a set) (x:'a). x IN s ==> typed_set_r``
         fun goal fact = ([members, fact], ``typed_set_r:bool``)
         val ctxt = Context.snapshot ()
         val subset = goal ``(typed_set_a:'a set) SUBSET typed_set_b``
         val applied = goal ``(typed_set_f:'a -> bool) typed_set_c``
       in
         not (isSome (try_goal ctxt cs 4 subset)) andalso
         (case try_goal ctxt cs 4 applied of
              SOME proof => isSome (reconstruct ctxt applied proof)
            | NONE => false)
       end)

(* A safe rule's weight orders it among blast's safe rules in place of
   its subgoal count.  EVERY_MEM's introduction, one subgoal, comes before
   the cons view's two and leaves [MEM e (h :: t)], which no rule here
   takes apart; weighted 3, it comes after them, and the hypotheses close
   what the view leaves: [h] at once, [t] through the introduction. *)
val _ =
  test
    ("blast tries a weighted safe rule after the lighter ones",
     fn () =>
       let
         val every_mem_intro =
           prove (``!P (l : 'a list). (!e. MEM e l ==> P e) ==> EVERY P l``,
                  REWRITE_TAC [listTheory.EVERY_MEM])
         val every_cons_intro =
           prove (``!P (h : 'a) t. P h ==> EVERY P t ==> EVERY P (h :: t)``,
                  REWRITE_TAC [listTheory.EVERY_DEF] THEN PROVE_TAC [])
         fun claset weight =
           clasetLib.add_rules
             {kind = clasetRules.Intro, safe = true, prio = weight}
             [("every_mem_intro", every_mem_intro)]
             (add_sintros [("every_cons_intro", every_cons_intro)]
                (clasetLib.the_claset ()))
         val goal =
           ([], ``every_view_p (h : 'a) /\
                  (!e. MEM e t ==> every_view_p e) ==>
                  EVERY every_view_p (h :: t)``)
         fun solves weight =
           blast_solves (tableauLib.CS_BLAST_DEPTH_TAC (claset weight) 4) goal
       in
         not (solves NONE) andalso solves (SOME 3)
        end)

(* Instantiating [!P x. P x ==> r] leaves [~(?x IN ?P)], which only an
   introduction rule, swapped, can close: read as the application
   [?P ?x] it is, the membership is closed by [FINITE {}]. *)
val _ =
  test
    ("a negated membership in an unknown set meets an introduction",
     fn () =>
       let
         fun claset add =
           clasetLib.add_rules
             {kind = clasetRules.Elim, safe = true, prio = NONE}
             [("impE", IMP_CELIM_THM)]
             (add [("finite_empty", FINITE_EMPTY)]
                (add_elims [("allE", FORALL_ELIM_THM)] clasetLib.empty_cs))
         val goal =
           ([``!(P:'a set -> bool) x. P x ==> unknown_set_r``],
            ``unknown_set_r:bool``)
       in
         isSome (reconstructed (claset add_intros) 4 goal) andalso
         isSome (reconstructed (claset add_sintros) 4 goal)
       end)

(* [exI] leaves the goal [{} IN ?P], read as the application [?P {}]
   that [FINITE {}] proves. *)
val _ =
  test
    ("a membership in an unknown set meets an introduction",
     fn () =>
       let
         val cs =
           add_intros [("finite_empty", FINITE_EMPTY)]
             (clasetLib.the_claset ())
         val goal = ([], ``?(P:'a set -> bool). P {}``)
       in
         isSome (reconstructed cs 4 goal)
       end)

(* Isabelle's blast proves [kA] from [!P x. P x ==> kA] and the
   introduction [kB c0], closing [~(?P ?x)] by the introduction,
   swapped. *)
val _ =
  test
    ("BLAST closes an unknown predicate's application by an introduction",
     fn () =>
       blast_solves (tableauLib.BLAST_TAC [clasetLib.Intro FINITE_EMPTY])
         ([``!(P:'a set -> bool) x. P x ==> unknown_set_r``],
          ``unknown_set_r:bool``))

(* [allI] applies the unknown predicate of a rule's premise [!x. ?Q x],
   read [$! ?Q], to an eigenvariable [S]; at its type, [?Q S] meets no
   rule of the claset, so the search finds no closure for the kernel to
   reject. *)
val _ =
  test
    ("a rule's unknown predicate keeps its type once applied",
     fn () =>
       let
         val q = mk_var ("Q", ``:num -> bool``)
         val x = mk_var ("x", ``:num``)
         val r = mk_var ("applied_predicate_r", bool)
         val rule =
           ASSUME (mk_forall (q, mk_imp (mk_forall (x, mk_comb (q, x)), r)))
         val cs =
           add_intros [("applied_predicate", rule)] (clasetLib.the_claset ())
       in
         not (isSome (try_goal (Context.snapshot ()) cs 4 ([], r)))
       end)

val _ =
  test
    ("budgeted blast entry returns a validated proof or a typed yield",
     fn () =>
       let
         val p = mk_var ("budgeted_public_blast_p", bool)
         val target = mk_imp (p, p)
         val goal = ([], target)
         val ctxt = Context.snapshot ()
         fun run candidates =
           tableauLib.CS_BLAST_DEPTH_RESUMABLE
             (searchBudget.create
               {candidates = SOME candidates,
                applications = NONE, normalization = NONE})
             clasetLib.empty_cs 0 goal ctxt
       in
         (case run 0 of
              blastSearch.BudgetYielded {kind, ...} =>
                kind = searchBudget.Candidate
            | _ => false) andalso
         (case run 10000 of
              blastSearch.BudgetFinished
                {result = SOME (remaining, validate), ...} =>
                  null remaining andalso
                  Term.aconv (Thm.concl (validate [])) target
            | _ => false)
       end)

(* Wherever a slice of a budget ends -- between a rule's unification and
   the search of its premises, or while a split is retried -- the search
   goes on from there with the unknowns it had. *)
val _ =
  test
    ("a search cut into slices takes the steps of an uncut one",
     fn () =>
       let
         val goal =
           ([],
            “(?y:'a. y IN A /\ c IN A ==> R y z ==> f c = c) ==>
             (!y. y IN B /\ z IN A <=> y IN B) ==> c IN B ==>
             ?x. (c = x \/ z IN A) /\ (x IN A \/ c IN A)”)
         val ctxt = Context.snapshot ()
         val cs = clasetLib.the_claset_of ctxt
         fun search slice =
           let
             val budget =
               searchBudget.create
                 {candidates = slice, applications = NONE,
                  normalization = NONE}
             fun finish run =
               case run of
                   blastSearch.BudgetFinished {result, statistics} =>
                     (isSome result, #inferences_performed statistics,
                      #branches_created statistics,
                      #branches_closed statistics)
                 | blastSearch.BudgetYielded {kind, resume, ...} =>
                     (searchBudget.extend budget kind (valOf slice);
                      finish (resume ()))
           in
             finish
               (tableauLib.CS_BLAST_DEPTH_RESUMABLE budget cs 3 goal ctxt)
           end
         val uncut = search NONE
       in
         #1 uncut andalso
         List.all (fn n => search (SOME (2500 + 250 * n)) = uncut)
           (List.tabulate (20, fn n => n))
       end)

val _ =
  test
    ("resumed public tableau validates in its explicit context",
     fn () =>
       let
         val p = mk_var ("resumed_public_blast_p", bool)
         val target = mk_imp (p, p)
         val goal = ([], target)
         val budget =
           searchBudget.create
             {candidates = SOME 10000, applications = SOME 1,
              normalization = SOME 10000}
         val first =
           tableauLib.CS_BLAST_DEPTH_RESUMABLE budget
             clasetLib.empty_cs 0 goal (Context.snapshot ())
         fun finish 0 _ = NONE
           | finish turns outcome =
               case outcome of
                   blastSearch.BudgetFinished {result, ...} => result
                 | blastSearch.BudgetYielded {kind, resume, ...} =>
                     (searchBudget.extend budget kind 1;
                      finish (turns - 1) (resume ()))
       in
         (case (first, finish 10 first) of
              (blastSearch.BudgetYielded _,
               SOME (remaining, validate)) =>
                 null remaining andalso
                 Term.aconv (Thm.concl (validate [])) target
            | _ => false)
       end)

val _ =
  test
    ("explicit-context blast reconstruction validates a tableau",
     fn () =>
       let
         val p = mk_var ("explicit_blast_p", bool)
         val target = mk_imp (p, p)
         val goal = ([], target)
         val ctxt = Context.snapshot ()
         val cs = clasetLib.empty_cs
       in
         case try_goal ctxt cs 0 goal of
             NONE => false
           | SOME proof =>
               (case blastReconstruct.reconstructWith
                       ctxt goal proof of
                    SOME ([], validation) =>
                      Term.aconv (Thm.concl (validation [])) target
                  | _ => false)
       end)

(* This binary starts with no theory segment at all, and the tests from
   here on declare constants and read the current theory back, which is
   the state anything doing either is called in anyway. *)
val _ = Theory.new_theory "blastSelftest"

(* A shared antecedent need only be proved once. Splitting on every
   implication before choosing the witnesses exhausts the reading. *)
val _ =
  let
    val _ = Theory.new_constant ("left_pred", ``:num -> bool``)
    val _ = Theory.new_constant ("right_pred", ``:num -> bool``)
    val result = Definition.new_definition
      ("joint_result_def",
       ``joint_result (i:num) <=> ($? left_pred) /\ ($? right_pred)``)
    fun fact n = #2 (EQ_IMP_RULE (SPEC (numSyntax.term_of_int n) result))
    val facts = List.tabulate (12, fact)
    val goal = list_mk_conj (map (snd o dest_imp_only o concl) facts)
  in
    test ("BLAST_TAC shares a proof between implications",
          fn () => blast_solves (tableauLib.BLAST_TAC facts)
                     ([``left_pred 3 /\ right_pred 4``], goal));
    test ("BLAST_TAC needs witnesses for both conjuncts",
          fn () => blast_fails (tableauLib.BLAST_TAC (List.take (facts, 2)))
                     ([``left_pred 3``],
                      ``joint_result 0 /\ joint_result 1``))
  end

(* What a branch opens first leaves less depth for the others, and is
   searched first.  In the first goal only the [order_need] opened first
   leaves the depth to use its instance, and the proof wants the second of
   them.  In the second goal an [order_need] opened first brings 2 ** 9
   formulas that say nothing of the goal, too many for the budget.  With
   many conclusions the one order fails in the first of them, and the other
   has all of them to prove.
     The last goals have no proof.  The search fails in the usual order,
   and in the other one it never ends: in the second goal it proves the
   first conclusion, and then the rule for [order_rel 2] splits off one
   branch with a proof after the other. *)
val _ =
  let
    fun holds (name, tm) = Definition.new_definition (name, tm)
    val definitions =
      [holds ("order_need_def", ``order_need (x:num) = T``),
       holds ("order_rel_def", ``order_rel (x:num) (y:num) = T``),
       holds ("order_tree_def", ``order_tree (n:num) (x:num) = T``),
       holds ("order_ready_def", ``order_ready (x:num) = T``),
       holds ("order_end_def", ``order_end (x:num) = T``)]
    fun fact tm = prove (tm, REWRITE_TAC definitions)
    fun named th = (Parse.term_to_string (concl th), th)
    fun add safe =
      clasetLib.add_rules {kind = clasetRules.Dest, safe = safe, prio = NONE}
    fun dests terms = add false (map (named o fact) terms)
    fun splits terms =
      let val (out, back) = ListPair.unzip (map (directions o fact) terms)
      in add true (map named out) o add_intros (map named back) end
    fun split n =
      let val [this, next] = map numSyntax.term_of_int [n, n + 1]
      in
        ``!x. order_tree ^this x <=>
              order_tree ^next (2 * x) /\ order_tree ^next (2 * x + 1)``
      end
    val depth_goal =
      ("that the depth allows in one order", 3,
       dests [``!x. order_need x ==> ?y. order_rel x y``],
       [``order_need 0``, ``order_need 1``,
        ``!y. order_rel 1 y ==> order_end y``])
    val long_goal =
      ("that one order proves only after a long search", 4,
       dests [``!x. order_need x ==> order_tree 0 x``,
              ``!x. order_ready x ==> order_end x``] o
       splits (List.tabulate (9, split)),
       [``order_ready 0``, ``order_need 1``])
    val endless_rule =
      splits [``!y. order_rel 1 y <=> ?z. order_rel 1 z``]
    fun both_orders assumptions =
      [("as given", assumptions), ("reversed", List.rev assumptions)]
    val (_, depth, depth_rules, needs) = depth_goal
    val wanted = ``?x. order_end x``
    val endless_goal =
      ("the search never ends", 1, endless_rule,
       [``!x. order_need x ==> order_rel 1 x``,
        ``!x. order_ready x ==> order_tree 0 x``,
        ``order_need 0``, ``order_ready 0``],
       ``order_end 0``)
    val endless_part =
      ("it closes branches for ever", depth,
       depth_rules o
       splits
         [``!y. order_rel 2 y <=>
                (?z. order_rel 2 z) \/ (^wanted ==> order_ready 0)``],
       needs, ``^wanted /\ (order_rel 2 0 ==> order_ready 0)``)
    fun proves claset depth (goal : Abbrev.goal) () =
      let
        val budget =
          searchBudget.create
            {candidates = SOME 100000, applications = NONE,
             normalization = NONE}
      in
        case tableauLib.CS_BLAST_DEPTH_RESUMABLE budget claset depth goal
               (Context.snapshot ()) of
            blastSearch.BudgetFinished {result = SOME ([], validation), ...} =>
              Term.aconv (concl (validation [])) (#2 goal)
          | _ => false
      end
    fun solves rules depth goal =
      autoTestTimeout.apply (Time.fromSeconds 10)
        (clasetLib.with_claset (rules (clasetLib.the_claset ()))
           (blast_solves (tableauLib.BLAST_DEPTH_TAC depth []))) goal
  in
    List.app
      (fn (name, depth, rules, assumptions) =>
         List.app
           (fn (order, assumptions) =>
              let
                val claset = rules (clasetLib.the_claset ())
              in
                test
                  ("BLAST proves a goal " ^ name ^ ", " ^ order,
                   proves claset depth (assumptions, wanted));
                test
                  ("BLAST proves a goal " ^ name ^ ", curried, " ^ order,
                   proves claset depth
                     ([], boolSyntax.list_mk_imp (assumptions, wanted)))
              end)
           (both_orders assumptions))
      [depth_goal, long_goal];
    List.app
      (fn (order, assumptions) =>
         test
           ("BLAST proves 400 conclusions in one order, " ^ order,
            fn () =>
              solves depth_rules depth
                (assumptions,
                 boolSyntax.list_mk_conj (List.tabulate (400, K wanted)))))
      (both_orders needs);
    List.app
      (fn (name, depth, rules, assumptions, conclusion) =>
         test
           ("BLAST ends where " ^ name ^ " in the other order",
            fn () =>
              not (solves rules depth (assumptions, conclusion))
              handle autoTestTimeout.TIMEOUT _ => false))
      [endless_goal, endless_part]
  end

(* A rule is copied for unification only if its pattern could unify with
   the formula.  A membership whose set is an unknown could become
   anything once a sibling argument has assigned the set: below, [?S]
   meets [\y. screen_c] first, and [a IN ?S] then reduces to the rule's
   [screen_c]. *)
val _ = Theory.new_constant ("screen_c", bool)
val _ = Theory.new_constant ("screen_pair", ``:('a -> bool) -> bool -> bool``)
val screen_holds_def =
  Definition.new_definition ("screen_holds_def", ``screen_holds (b:bool) = T``)

val _ =
  test
    ("a membership in an unknown set can meet a rigid term",
     fn () =>
       let
         val rule =
           prove (``screen_holds (screen_pair (\y:'a. screen_c) screen_c)``,
                  REWRITE_TAC [screen_holds_def])
         val cs =
           add_sintros [("screen_rule", rule)]
             (add_intros [("screen_ex", EXISTS_INTRO_THM)]
                clasetLib.empty_cs)
       in
         blast_solves (tableauLib.CS_BLAST_DEPTH_TAC cs 4)
           ([], ``?s. screen_holds (screen_pair s ((a:'a) IN s))``)
       end)

(* A rule declared [notableau] stays in the claset, for the classical
   tactics, but the tableau searches without it. *)
val _ = Theory.new_constant ("notableau_q", ``:'a -> bool``)
val notableau_p_def =
  Definition.new_definition
    ("notableau_p_def", ``notableau_p (x:'a) <=> notableau_q x``)
val _ =
  boolLib.save_thm
    ("notableau_rule[sintro,notableau]",
     prove (``!x:'a. notableau_q x ==> notableau_p x``,
            REWRITE_TAC [notableau_p_def]))

val _ =
  test
    ("a rule declared notableau is not offered to the tableau",
     fn () =>
       let
         val cs = clasetLib.the_claset ()
         val goal = ([], ``notableau_q (a:'a) ==> notableau_p a``)
       in
         List.exists
           (fn (_, (name, _)) => name = "blastSelftest$notableau_rule")
           (clasetLib.rules_of cs) andalso
         blast_fails (tableauLib.CS_BLAST_DEPTH_TAC cs 2) goal
       end)

(* Given as an argument, such a rule is the tactic's like any other. *)
val _ =
  test
    ("a rule declared notableau is offered when given as an argument",
     fn () =>
       blast_solves
         (tableauLib.BLAST_TAC
            [clasetLib.Intro (DB.fetch "blastSelftest" "notableau_rule")])
         ([], ``notableau_q (a:'a) ==> notableau_p a``))

val _ = Datatype.Datatype
  `blast_clash_narrow =
   BlastClashN0 | BlastClashN1 | BlastClashN2 | BlastClashN3 |
   BlastClashN4 | BlastClashN5 | BlastClashN6 | BlastClashN7 |
   BlastClashN8 | BlastClashN9 | BlastClashN10 | BlastClashN11 |
   BlastClashN12 | BlastClashN13 | BlastClashN14`

val _ = Datatype.Datatype
  `blast_clash_wide =
   BlastClashW0 | BlastClashW1 | BlastClashW2 | BlastClashW3 |
   BlastClashW4 | BlastClashW5 | BlastClashW6 | BlastClashW7 |
   BlastClashW8 | BlastClashW9 | BlastClashW10 | BlastClashW11 |
   BlastClashW12 | BlastClashW13 | BlastClashW14 | BlastClashW15 num`

val _ = Datatype.Datatype
  `blast_clash_enum =
   BlastClashE0 | BlastClashE1 | BlastClashE2 | BlastClashE3 |
   BlastClashE4 | BlastClashE5 | BlastClashE6 | BlastClashE7 |
   BlastClashE8 | BlastClashE9 | BlastClashE10 | BlastClashE11 |
   BlastClashE12 | BlastClashE13 | BlastClashE14 | BlastClashE15`

val _ =
  test
    ("BLAST retrieves clashes for distinct applications of one meta",
     fn () =>
       let
         val (equality, _) = blastTerm.strip_comb
           (blastRule.fromGoalTerm ``BlastClashN0 = BlastClashN1``)
         val f = ref NONE
         val g = ref NONE
         val left = var f $ fvar "a"
         val right = var f $ fvar "b"
         val independent = var g $ fvar "b"
         val cs = clasetLib.the_claset ()
         val head = ref (SOME equality)
         fun count head vars rhs =
           length
             (safe_rules (blastRule.newCache traceUtil.silent) cs
                vars (blastTerm.list_comb (head, [left, rhs])))
         val direct = count equality [f, g]
         val bound_head = count (var head) [head, f, g]
         val different_apps = direct right
       in
         different_apps = direct independent andalso
         different_apps > direct left andalso
         bound_head right > bound_head left
       end)

val _ =
  test
    ("BLAST finds constructor witnesses through schematic clashes",
     fn () => List.all (fn target =>
       let
         val (residues, validation) =
           test_valid (tableauLib.BLAST_TAC []) ([], target)
       in
         null residues andalso Term.aconv (concl (validation [])) target
       end)
       [``?x:blast_clash_wide. BlastClashW0 = x ==> p``,
        ``?x y:blast_clash_wide. x = y ==> p``,
        ``?f:num -> blast_clash_wide. BlastClashW0 = f 0 ==> p``,
        ``?f:num -> blast_clash_wide. f 0 = BlastClashW0 ==> p``])

val _ =
  test
    ("BLAST refutes narrow and wide constructor clashes without hints",
     fn () => List.all (fn equality =>
       let
         val (residues, validation) = test_valid
           (tableauLib.BLAST_TAC []) ([equality], ``p:bool``)
       in
         null residues andalso Term.aconv (concl (validation [])) ``p:bool``
       end)
       [``BlastClashN0 = BlastClashN14``,
        ``BlastClashW0 = BlastClashW15 n``,
        ``BlastClashW15 n = BlastClashW0``,
        ``BlastClashE0 = BlastClashE15``])


(* The kernel typechecks every term it hands out, so the goal the
   translator cannot translate is one that has gone out of date: a
   deleted constant survives in a retained term, and the translator's
   constant encoding fails when it looks the constant's generic type up
   again.  The message check keeps the test on that failure rather than
   on the ordinary exhausted-search failure of a depth-0 run. *)
val _ =
  test
    ("CS_BLAST_DEPTH_TAC translation errors are ordinary failures",
     fn () =>
       let
         val name = "blast_deleted_constant"
         val _ = Theory.new_constant (name, bool)
         val stale =
           Term.prim_mk_const {Thy = Theory.current_theory (), Name = name}
         val _ = Theory.delete_const name
         val tactic =
           tableauLib.CS_BLAST_DEPTH_TAC clasetLib.empty_cs 0
         val message =
           blast_error_message
             (fn () => ignore (tactic ([], stale) (Context.snapshot())))
       in
         not (Term.uptodate_term stale) andalso
         (case message of
              NONE => false
            | SOME text => String.isSubstring name text)
       end)

val _ =
  test
    ("CS_BLAST_DEPTH_TAC requires inserted facts and ignores markers",
     fn () =>
       let
         val x = mk_var ("raw_marker_x", bool)
         val y = mk_var ("raw_marker_y", bool)
         val body = mk_conj (mk_eq (x, x), mk_eq (y, y))
         val conclusion = mk_exists (x, mk_exists (y, body))
         val goal = ([], conclusion)
         val theorem =
           test_tac_proof
             (goal, tableauLib.BLAST_DEPTH_TAC 2 [])
         val wrapped = clasetLib.SIntro theorem
         val raw =
           tableauLib.CS_BLAST_DEPTH_TAC clasetLib.empty_cs 0
       in
         blast_fails raw goal andalso
         blast_solves raw ([concl theorem], conclusion) andalso
         blast_fails raw ([concl wrapped], conclusion)
       end)

val _ =
  test
    ("kernel replay preserves transition-established rule instances",
     fn () =>
       blast_solves (tableauLib.BLAST_DEPTH_TAC 4 [])
         ([],
          “(!x:'a y.
               relation x y <=> (label x <=> label y)) ==>
            !x y. relation x y <=> relation y x”))

val _ =
  test
    ("public blast tactics read configuration when they run",
     fn () =>
       let
         val x = mk_var ("late_x", bool)
         val y = mk_var ("late_y", bool)
         val body = mk_conj (mk_eq (x, x), mk_eq (y, y))
         val goal = ([], mk_exists (x, mk_exists (y, body)))
         val theorem =
           test_tac_proof
             (goal, tableauLib.BLAST_DEPTH_TAC 2 [])
         val delayed_deepen = tableauLib.BLAST_TAC []
         val delayed_fixed = tableauLib.BLAST_DEPTH_TAC 0 []
         val scoped =
           add_sintros
             [("late-blast-rule", theorem)]
             (clasetLib.the_claset ())
         val depth_is_late =
           Lib.with_flag (tableauLib.depth_limit, 1)
             (fn () => blast_fails delayed_deepen goal) ()
         val claset_is_late =
           clasetLib.with_claset scoped
             (fn () => blast_solves delayed_fixed goal) ()
       in
         depth_is_late andalso claset_is_late
       end)

val _ =
  test
    ("negative depth fails outright while zero runs depth zero",
     fn () =>
       let
         val p = mk_var ("depth_limit_p", bool)
         val goal = ([], mk_imp (p, p))
         val negative =
           Lib.with_flag (tableauLib.depth_limit, ~1)
             (fn () => blast_fails (tableauLib.BLAST_TAC []) goal) ()
         val zero =
           Lib.with_flag (tableauLib.depth_limit, 0)
             (fn () => blast_solves (tableauLib.BLAST_TAC []) goal) ()
       in
         negative andalso zero
       end)

val _ =
  test
    ("public deepening explores bounds lazily",
     fn () =>
       case Int.maxInt of
           NONE => true
         | SOME maximum =>
             let
               val p = mk_var ("lazy_depth_p", bool)
             in
               Lib.with_flag (tableauLib.depth_limit, maximum)
                 (fn () =>
                    blast_solves (tableauLib.BLAST_TAC [])
                      ([], mk_imp (p, p))) ()
             end)

(* Generate legal free variables with the spellings the next universal
   introductions would choose without freshening. *)
local
  fun names () =
    let
      val name =
        case blastRule.fromGoalTerm ``p:bool`` of
            Skolem (name, _, _) => name
          | _ => raise Fail "expected a free variable"
      val prefix = String.size "*Free*"
      val next = valOf (Int.fromString (String.extract (name, prefix, NONE)))
    in fn n => mk_var ("%S" ^ Int.toString (next + n), bool) end
in
val _ =
  test
    ("a universal can be introduced beside a similarly named assumption",
     fn () =>
       let val p = names () 3
       in
         blast_solves (tableauLib.BLAST_DEPTH_TAC 0 [])
           ([p], ``!x:bool. x ==> ^p``)
       end)

val _ =
  test
    ("a universal keeps the free variables of a cited implication",
     fn () =>
       let
         val free = names ()
         val equation = mk_eq (free 8, free 12)
         val fact = DISCH equation (SYM (ASSUME equation))
         val goal = ([], ``!x:bool. x ==> ^(concl fact)``)
       in
         Lib.with_flag (tableauLib.depth_limit, 1)
           (blast_solves (tableauLib.CS_BLAST_TAC clasetLib.empty_cs [fact]))
           goal
       end)
end

val _ =
  test
    ("BLAST_TAC finishes an exhausted literal search at any depth limit",
     fn () =>
       case Int.maxInt of
           NONE => true
         | SOME maximum =>
             let
               val goal = ([``p:bool``], ``q:bool``)
               fun exhausted () =
                 (test_valid (tableauLib.BLAST_TAC []) goal; false)
                 handle Feedback.HOL_ERR _ => true
             in
               Lib.with_flag (tableauLib.depth_limit, maximum)
                 (autoTestTimeout.preempt (Time.fromSeconds 3) exhausted) ()
               handle autoTestTimeout.TIMEOUT _ => false
             end)

(* [wkNorm] eta-contracts under a binder, so an assumption whose body
   applies a constant to the bound variable reaches the search already
   contracted: [!z. p ==> z] is [$! ($==> p)].  The elimination that takes
   a universal apart is stored under its [!y. P y] major premise, and the
   net has to offer it for that shape too. *)
val _ =
  test
    ("an eta-contracted universal assumption is still eliminated",
     fn () =>
       let
         val bound = mk_var ("eta_assumption_z", bool)
         val premise = mk_var ("eta_assumption_p", bool)
         val target = mk_var ("eta_assumption_q", bool)
         val source = mk_forall (bound, mk_imp (premise, bound))
       in
         blast_solves (tableauLib.BLAST_TAC [])
           ([source, premise], target)
       end)

val _ =
  test
    ("plain extra lemmas are inserted and markers are processed",
     fn () =>
       let
         val x = mk_var ("extra_x", bool)
         val y = mk_var ("extra_y", bool)
         val body = mk_conj (mk_eq (x, x), mk_eq (y, y))
         val conclusion = mk_exists (x, mk_exists (y, body))
         val goal = ([], conclusion)
         val theorem =
           test_tac_proof
             (goal, tableauLib.BLAST_DEPTH_TAC 2 [])
         val generic =
           [markerLib.Cong boolTheory.TRUTH,
            markerLib.Excl "not-a-blast-rule",
            markerLib.ExclSF "not-a-blast-fragment"]
       in
         blast_fails (tableauLib.BLAST_DEPTH_TAC 1 []) goal andalso
         blast_solves
           (tableauLib.BLAST_DEPTH_TAC 1 [theorem]) goal andalso
         blast_solves
           (tableauLib.BLAST_DEPTH_TAC 0
             [clasetLib.SIntro theorem]) goal andalso
         blast_solves (tableauLib.BLAST_TAC generic)
           ([], mk_imp (conclusion, conclusion))
       end)

(* An inserted fact's type variables are fixed by the assumption list,
   where a claset rule at the same statement is instantiated freely and
   Isabelle's [using] leaves them schematic.  A supplied rule whose
   statement carries a type variable the goal does not -- [bijI] relates
   three sets at [:'a] and [:'b] where a goal about one function needs
   them equal -- must still apply at the goal's types. *)
val _ =
  test
    ("a supplied fact applies at the types the goal fixes",
     fn () =>
       let
         val bijI =
           prove
             (``!function source target.
                  INJ function source target ==>
                  SURJ function source target ==>
                  BIJ function source target``,
              REWRITE_TAC [pred_setTheory.BIJ_DEF] THEN PROVE_TAC [])
         val goal =
           ([] : Term.term list,
            ``INJ (fixed : 'a -> 'a) UNIV UNIV ==>
              SURJ fixed UNIV UNIV ==> BIJ fixed UNIV UNIV``)
       in
         blast_solves (tableauLib.BLAST_DEPTH_TAC 3 [bijI]) goal
       end)

val blast_poly_p_def =
  new_definition
    ("blast_poly_p_def", ``blast_poly_p (x:'a) <=> T``)
val blast_poly_q_def =
  new_definition
    ("blast_poly_q_def", ``blast_poly_q (x:'a) <=> T``)
val blast_poly_fact =
  prove
    (``!x:'a. blast_poly_p x ==> blast_poly_q x``,
     REWRITE_TAC [blast_poly_q_def])

val _ =
  test
    ("one supplied rule serves two types in a tableau proof",
     fn () =>
       let
         val goal =
           ([],
            ``blast_poly_p (0:num) /\ blast_poly_p T ==>
              blast_poly_q (0:num) /\ blast_poly_q T``)
       in
         blast_fails (tableauLib.BLAST_DEPTH_TAC 5 []) goal andalso
         blast_solves
           (tableauLib.BLAST_DEPTH_TAC 5 [blast_poly_fact]) goal
       end)

val blast_late_p_def =
  new_definition
    ("blast_late_p_def", ``blast_late_p (x:'a) <=> T``)
val blast_late_bridge_def =
  new_definition
    ("blast_late_bridge_def", ``blast_late_bridge (n:num) <=> T``)
val blast_late_p_fact =
  prove
    (``!x:'a. blast_late_p x``,
     REWRITE_TAC [blast_late_p_def])
val blast_late_bridge_fact =
  prove
    (``!n:num. blast_late_p T ==> blast_late_bridge n``,
     REWRITE_TAC [blast_late_bridge_def])

val _ =
  test
    ("a late-type tableau fixture needs both cited facts",
     fn () =>
       let
         val goal = ([], ``blast_late_bridge 0``)
       in
         blast_fails
           (tableauLib.BLAST_DEPTH_TAC 5
             [clasetLib.Intro blast_late_bridge_fact]) goal andalso
         blast_fails
           (tableauLib.BLAST_DEPTH_TAC 5 [blast_late_p_fact]) goal andalso
         blast_solves
           (tableauLib.BLAST_DEPTH_TAC 5
             [clasetLib.Intro blast_late_bridge_fact,
              clasetLib.SIntro blast_late_p_fact]) goal
       end)

val _ =
  test
    ("a plain tableau fact works at a type exposed during search",
     fn () =>
       let
         val goal = ([], ``blast_late_bridge 0``)
       in
         blast_solves
           (tableauLib.BLAST_DEPTH_TAC 5
             [clasetLib.Intro blast_late_bridge_fact,
              blast_late_p_fact]) goal
       end)

val _ =
  test
    ("a late-type tableau fact cannot discard its hypothesis",
     fn () =>
       let
         val guard = ``blast_late_guard:bool``
         val guarded = Drule.ADD_ASSUM guard blast_late_p_fact
         val facts =
           [clasetLib.Intro blast_late_bridge_fact, guarded]
         val target = ``blast_late_bridge 0``
       in
         blast_fails (tableauLib.BLAST_DEPTH_TAC 5 facts)
           ([], target)
       end)

val _ =
  test
    ("a late-type tableau fact uses a proved hypothesis",
     fn () =>
       let
         val guard = ``blast_late_guard:bool``
         val guarded = Drule.ADD_ASSUM guard blast_late_p_fact
         val facts =
           [clasetLib.Intro blast_late_bridge_fact, guarded]
         val target = ``blast_late_bridge 0``
       in
         blast_solves (tableauLib.BLAST_DEPTH_TAC 5 facts)
           ([guard], target)
       end)

val _ =
  test
    ("a supplied tableau rule retains its theorem hypothesis",
     fn () =>
       let
         val guard = ``blast_poly_guard:bool``
         val guarded = Drule.ADD_ASSUM guard blast_poly_fact
         val conclusion =
           ``blast_poly_p (0:num) /\ blast_poly_p T ==>
             blast_poly_q (0:num) /\ blast_poly_q T``
       in
         blast_solves
           (tableauLib.BLAST_DEPTH_TAC 5 [guarded])
           ([], boolSyntax.mk_imp (guard, conclusion)) andalso
         blast_fails
           (tableauLib.BLAST_DEPTH_TAC 5 [guarded])
           ([], conclusion)
       end)

(* [body] with the ambient claset extended by [rules], the last tried
   first. *)
fun with_intros rules body =
  clasetLib.with_claset (add_intros rules (clasetLib.the_claset ())) body ()

(* A claset rule whose hypothesis [r] neither the goal nor a theorem the
   invocation was given assumes: no proof through it is reconstructed. *)
fun unreconstructible r =
  ("bad-left", Drule.ADD_ASSUM r boolTheory.OR_INTRO_THM1)

val _ =
  test
    ("tryIt records full search and skips reconstruction",
     fn () =>
       let
         val p = mk_var ("debug_p", bool)
         val q = mk_var ("debug_q", bool)
         val r = mk_var ("debug_r", bool)
         val goal = ([p], mk_disj (p, q))
         val rules = [clasetLib.Del "clasetSeed$DISJ_CINTRO_THM"]
       in
         with_intros [unreconstructible r]
           (fn () =>
             let val debug = tableauLib.tryIt 1 rules goal
             in
               not (null (#fullTrace debug)) andalso
               (case #result debug of
                    SOME proof => not (null (#script proof))
                  | NONE => false) andalso
               blast_fails (tableauLib.BLAST_DEPTH_TAC 1 rules) goal
             end)
       end)

fun blast_trace_messages level tactic goal =
  let
    val old_trace = HOLFlags.current_trace "blast.trace"
    val messages = ref ([] : string list)
    val _ = HOLFlags.set_trace "blast.trace" level
    val result =
      Lib.with_flag (Feedback.MESG_outstream,
        fn message => messages := message :: !messages)
        (fn () => blast_solves tactic goal) ()
    val _ = HOLFlags.set_trace "blast.trace" old_trace
  in
    (result, !messages)
  end

val _ =
  test
    ("blast trace levels report reconstruction failure stats and states",
     fn () =>
       let
         val p = mk_var ("trace_p", bool)
         val q = mk_var ("trace_q", bool)
         val r = mk_var ("trace_r", bool)
         val goal = ([p, q], mk_disj (p, q))
         val rules = [clasetLib.Del "clasetSeed$DISJ_CINTRO_THM"]
         fun at level =
           with_intros
             [("good-right", boolTheory.OR_INTRO_THM2), unreconstructible r]
             (fn () =>
               blast_trace_messages level
                 (tableauLib.BLAST_DEPTH_TAC 1 rules) goal)
         val (level1_ok, level1) = at 1
         val (level2_ok, level2) = at 2
         val (level3_ok, level3) = at 3
         fun contains text =
           List.exists (String.isSubstring text)
       in
         level1_ok andalso level2_ok andalso level3_ok andalso
         contains "PROOF FAILED" level1 andalso
         contains "Blast stats:" level2 andalso
         contains "Blast trace at depth" level3
       end)

(* A proof's blast.trace setting is that of the context its tactic is
   applied in, which here differs from the ambient one both ways. *)
val _ =
  test
    ("blast traces at the level of the context it is applied in",
     fn () =>
       let
         val p = mk_var ("context_trace_p", bool)
         val q = mk_var ("context_trace_q", bool)
         val r = mk_var ("context_trace_r", bool)
         val goal = ([p, q], mk_disj (p, q))
         val rules = [clasetLib.Del "clasetSeed$DISJ_CINTRO_THM"]
         fun messages_at ambient level =
           let
             val messages = ref ([] : string list)
             val ctxt =
               HOLFlags.set_flagC (traceUtil.flag blastRule.tracer, level)
                 (Context.snapshot ())
             fun run () =
               Tactical.VALID
                 (tableauLib.BLAST_DEPTH_TAC 1 rules) goal ctxt
             val (residues, _) =
               HOLFlags.with_flags
                 [(traceUtil.flag blastRule.tracer, ambient)]
                 (Lib.with_flag (Feedback.MESG_outstream,
                    fn message => messages := message :: !messages)
                    (Context.in_proof run)) ()
           in
             null residues andalso
             List.exists (String.isSubstring "Blast trace at depth")
               (!messages) = (level >= 3) andalso
             List.exists (String.isSubstring "Blast stats:")
               (!messages) = (level >= 2) andalso
             List.exists (String.isSubstring "PROOF FAILED")
               (!messages) = (level >= 1)
           end
       in
         with_intros
           [("good-right", boolTheory.OR_INTRO_THM2), unreconstructible r]
           (fn () => messages_at 0 3 andalso messages_at 3 0)
       end)

val _ =
  test
    ("fixed-depth trace separates final and cumulative counters",
     fn () =>
       let
         val p = mk_var ("failed_stats_p", bool)
         val (solved, messages) =
           blast_trace_messages 2
             (tableauLib.BLAST_DEPTH_TAC 0 []) ([], p)
         fun contains text =
           List.exists (String.isSubstring text) messages
       in
         not solved andalso contains "Blast stats: no proof" andalso
         contains "fixed-depth runs 1" andalso
         contains "final fixed-depth configured depth 0" andalso
         contains "final fixed-depth maximum resource cost 0" andalso
         contains "final fixed-depth inferences performed 0" andalso
         contains "final fixed-depth branches created 1" andalso
         contains "final fixed-depth branches closed 0" andalso
         contains "cumulative inferences performed 0" andalso
         contains "cumulative branches created 1" andalso
         contains "cumulative branches closed 0" andalso
         contains "search " andalso contains "reconstruction "
       end)

val _ =
  test
    ("iterative trace labels final depth and cumulative aggregation",
     fn () =>
       let
         (* A real cut at zero: the second run tries the left disjunct. *)
         val p = mk_var ("iterative_stats_p", bool)
         val q = mk_var ("iterative_stats_q", bool)
         val cs = add_intros [("left", boolTheory.OR_INTRO_THM1)]
           clasetLib.empty_cs
         val (solved, messages) =
           Lib.with_flag (tableauLib.depth_limit, 1)
             (fn () =>
                blast_trace_messages 2 (tableauLib.CS_BLAST_TAC cs [])
                  ([], mk_disj (p, q))) ()
         fun contains text =
           List.exists (String.isSubstring text) messages
       in
         not solved andalso contains "Blast stats: no proof" andalso
         contains "fixed-depth runs 2" andalso
         contains "final fixed-depth configured depth 1" andalso
         contains "final fixed-depth maximum resource cost 1" andalso
         contains "final fixed-depth inferences performed 1" andalso
         contains "final fixed-depth branches created 1" andalso
         contains "final fixed-depth branches closed 0" andalso
         contains "cumulative inferences performed 1" andalso
         contains "cumulative branches created 2" andalso
         contains "cumulative branches closed 0" andalso
         contains "cumulative choices pruned 0"
       end)

(* The steps that take a goal's leading universals and implications apart
   cost no depth.  They queue the premises the latest first, and the
   search goes on as on the goal assuming them. *)
val _ =
  test
    ("BLAST_TAC searches a goal's premises as the goal assuming them",
     fn () =>
       let
         val x = mk_var ("premise_x", Type.alpha)
         fun pred name = mk_var (name, Type.alpha --> bool)
         val p = mk_comb (pred "premise_p", x)
         val q = mk_comb (pred "premise_q", x)
         val r = mk_comb (pred "premise_r", x)
         val both = mk_conj (p, q)
         val use = mk_imp (p, mk_imp (q, r))
         val stated = mk_forall (x, mk_imp (both, mk_imp (use, r)))
         fun counts goal =
           let
             val (solved, messages) =
               blast_trace_messages 2 (tableauLib.BLAST_TAC []) goal
             fun counters message =
               List.filter
                 (fn field =>
                    not (List.exists (fn text => String.isSubstring text field)
                           ["search ", "reconstruction ",
                            "inferences performed"]))
                 (String.fields (fn c => c = #";") message)
           in
             (solved,
              map counters
                (List.filter (String.isSubstring "Blast stats:") messages))
           end
         val (stated_solved, stated_counts) = counts ([], stated)
         val (posed_solved, posed_counts) = counts ([both, use], r)
       in
         stated_solved andalso posed_solved andalso
         not (null posed_counts) andalso stated_counts = posed_counts
       end)

(* A safe rule can conclude a universal, which the search must then not
   have taken apart before it looks for the rules of the goal. *)
val _ = Theory.new_constant ("whole_p", “:'a -> bool”)
(* The guard must hold for the guarded universal to imply its premise. *)
val whole_o_def = Definition.new_definition ("whole_o_def", “whole_o = T”)
val whole_rel_def =
  Definition.new_definition
    ("whole_rel_def",
     “whole_rel (w:'b) (z:'a) <=> whole_p z”)

val _ =
  let
    fun rules statement =
      reversible_intro (Tactical.prove
        (statement, Rewrite.REWRITE_TAC [whole_o_def, whole_rel_def] THEN
                    PROVE_TAC []))
    val universal =
      rules “!z:'a. whole_p z <=> !w:'b. whole_rel w z”
    val guarded =
      rules “!z:'a. whole_p z <=> !w:'b. whole_o ==> whole_rel w z”
  in
    List.app
      (fn (name, rules, goal) =>
         test
           ("BLAST_TAC applies a safe rule to " ^ name,
            fn () =>
              blast_solves (tableauLib.BLAST_TAC rules)
                ([“whole_p (a:'a)”], goal)))
      [("a leading universal", universal, “!w:'b. whole_rel w (a:'a)”),
       ("a universal under leading ones", universal,
        “!v:'c. whole_o ==> !w:'b. whole_rel w (a:'a)”),
       ("a universal implication", guarded,
        “!w:'b. whole_o ==> whole_rel w (a:'a)”)]
  end

(* Such a rule may ask for an equivalent premise for which the search
   has no rule.  Its own step for the universal can still find a proof. *)
val _ =
  let
    val whole_all_def =
      Definition.new_definition
        ("whole_all_def", “whole_all (p:'a -> bool) <=> !w. p w”)
    val whole_t_def =
      Definition.new_definition ("whole_t_def", “whole_t (x:'a) <=> T”)
    fun asks_for_all p = reversible_intro (Thm.SPEC p whole_all_def)
    val rules = asks_for_all “whole_p:'a -> bool”
    val assumptions = [“!x:'a. whole_o ==> whole_p x”, “whole_o”]
  in
    List.app
      (fn (name, rules, goal) =>
         test
           ("BLAST_TAC takes a universal apart where a safe rule fails: " ^
            name,
            fn () => blast_solves (tableauLib.BLAST_TAC rules) goal))
      [("assumptions", rules, (assumptions, “!w:'a. whole_p w”)),
       ("first conjunct", rules,
        (assumptions, “(!w:'a. whole_p w) /\ whole_o”)),
       ("second conjunct", rules,
        (assumptions, “whole_o /\ !w:'a. whole_p w”)),
       ("equivalence", rules,
        (assumptions, “whole_o <=> !w:'a. whole_p w”)),
       ("both conjuncts", rules,
        (assumptions, “(!v:'a. whole_p v) /\ !w:'a. whole_p w”)),
       ("a witness after deepening",
        reversible_intro (Conv.BETA_RULE
          (Thm.SPEC “λx:'a. ?y. y = x” whole_all_def)),
        ([“whole_o”], “(!x:'a. ?y. y = x) /\ whole_o”)),
       ("a rule",
        asks_for_all “whole_t:'a -> bool” @
        [clasetLib.Intro
           (prove (“!x:'a. whole_t x”, REWRITE_TAC [whole_t_def]))],
        ([], “!w:'a. whole_t w”))]
  end

(* A premise that applies a constant to its bound variable is contracted
   where the replay applies the rule: its binder is still one the search
   has opened, and stays apart from the goal's variable of that name. *)
val _ =
  let
    val whole_every_def =
      Definition.new_definition
        ("whole_every_def",
         “whole_every (x:'c) <=>
            (whole_o ==> !v:'c w:'c. whole_rel v w)”)
    fun rules premise =
      reversible_intro (Tactical.prove
        (boolSyntax.mk_forall
           (“x:'c”, boolSyntax.mk_eq (premise, “whole_every (x:'c)”)),
         Rewrite.REWRITE_TAC [whole_every_def, whole_rel_def, whole_o_def]
         THEN PROVE_TAC []))
  in
    List.app
      (fn (name, premise) =>
         test
           ("BLAST_TAC replays a safe rule whose premise binds " ^ name,
            fn () =>
              blast_solves (tableauLib.BLAST_TAC (rules premise))
                ([boolSyntax.mk_forall (“x:'c”, premise)],
                 “!w:'c. whole_every w”)))
      [("a constant's argument", “!w:'c. whole_p w”),
       ("a constant's last argument", “!w:'c. whole_rel (x:'c) w”),
       ("a constant's two arguments", “!v:'c w:'c. whole_rel v w”),
       ("a variable below another's premise",
        “!v:'c. whole_o ==> !w:'c. whole_rel v w”)]
  end

(* A universal or an implication closes with an equal one, however much
   search its parts would need. *)
val _ =
  let
    val universal =
      “!w:'a. whole_p w <=> (whole_q w <=> (whole_o <=> whole_s w w))”
    val implication = mk_imp (“whole_o”, universal)
  in
    List.app
      (fn (name, goal) =>
         test
           ("BLAST_DEPTH_TAC closes at depth 0 " ^ name,
            fn () => blast_solves (tableauLib.BLAST_DEPTH_TAC 0 []) goal))
      [("a universal with an equal assumption", ([universal], universal)),
       ("an implication of equal universals",
        ([], mk_imp (universal, universal))),
       ("an implication with an equal assumption",
        ([implication], implication))]
  end

(* Isabelle's blast keys a free variable as an atom, so an application
   of one meets only the rules with a variable, or that free, at its
   head.  Blast reads it so, and proves a goal about a free relation as
   it proves the goal about a constant no rule mentions. *)
val _ = Theory.new_constant ("rigid_rel", ``:'a -> 'a -> bool``)

val _ =
  test
    ("BLAST_TAC proves a goal about a free relation as about a constant",
     fn () =>
       let
         val stated =
           ``P (f a b) (f b c) /\ P (f b c) (f a c) /\
             (!x y z. P x y /\ P y z ==> P x z) ==> P (f a b) (f a c)``
         val relation =
           valOf
             (List.find (fn v => #1 (dest_var v) = "P") (free_vars stated))
         val constant =
           mk_thy_const
             {Thy = "blastSelftest", Name = "rigid_rel",
              Ty = type_of relation}
         fun inferences goal =
           let
             val _ = Count.counting_thms true
             val _ = Count.reset_thm_count ()
             val solved = blast_solves (tableauLib.BLAST_TAC []) goal
             val total = #total (Count.thm_count ())
             val _ = Count.counting_thms false
           in
             (solved, total)
           end
         val posed = ([], subst [relation |-> constant] stated)
         (* The first proof in a session also prepares the claset. *)
         val _ = inferences posed
         val free = inferences ([], stated)
       in
         #1 free andalso free = inferences posed
       end)

(* An application of a free variable or a Skolem also meets a rule about
   a membership in an abstraction, which the unifier unfolds: [h a b]
   meets [x IN (\y. R y c)] as [R x c]. *)
val lam_holds_def =
  new_definition
    ("lam_holds_def",
     ``lam_holds (R:num -> num -> bool) x c <=> R x c``)

val _ =
  test
    ("BLAST_TAC meets a free application with a rule on an abstraction",
     fn () =>
       let
         fun rule statement =
           Tactical.prove
             (statement,
              Rewrite.REWRITE_TAC [SPECIFICATION, lam_holds_def] THEN
              Tactical.TRY Tactic.BETA_TAC THEN Rewrite.REWRITE_TAC [])
         val destruction =
           rule ``!R c (x:num). x IN (\y. R y c) ==> lam_holds R x c``
         val introduction =
           rule ``!R c (x:num). lam_holds R x c ==> x IN (\y. R y c)``
       in
         blast_solves (tableauLib.BLAST_TAC [clasetLib.Dest destruction])
           ([], ``(h:num -> num -> bool) a b ==> lam_holds h a b``) andalso
         blast_solves (tableauLib.BLAST_TAC [clasetLib.Intro introduction])
           ([], ``lam_holds (h:num -> num -> bool) a b ==> h a b``) andalso
         blast_solves (tableauLib.BLAST_TAC [clasetLib.Dest destruction])
           ([], ``~?h:num -> num -> bool. h a b /\ ~lam_holds h a b``)
       end)

(* A goal's membership in an unknown set, deferred as [~(a IN ?S)], meets
   the swapped rule's [~(x IN (\y. B y))] as a membership, the abstraction
   for the set, as Isabelle's blast meets [a : ?S] with [x : {y. B y}].
   Unfolded, the two would meet only where the unknown applied to [a]
   matches the abstraction's body. *)
val _ = Theory.new_constant ("abs_set_q", ``:num -> bool``)
val abs_set_r_def =
  new_definition ("abs_set_r_def", ``abs_set_r (x:num) <=> T``)

val _ =
  test
    ("BLAST_TAC instantiates an unknown set with a rule's abstraction",
     fn () =>
       let
         val rule =
           Tactical.prove
             (``!x:num.
                  abs_set_q x ==> x IN (\y. abs_set_r y /\ abs_set_q y)``,
              Rewrite.REWRITE_TAC [SPECIFICATION] THEN
              Tactical.TRY Tactic.BETA_TAC THEN
              Rewrite.REWRITE_TAC [abs_set_r_def])
       in
         autoTestTimeout.apply (Time.fromSeconds 10)
           (fn () =>
              blast_solves (tableauLib.BLAST_TAC [clasetLib.Intro rule])
                ([], ``abs_set_q a ==>
                       ?S. (a:num) IN S /\ !y. y IN S ==> abs_set_r y``))
           ()
         handle autoTestTimeout.TIMEOUT _ => false
       end)

(* The same where the abstraction's body is a membership itself: reduced,
   [x IN (\y. g y IN B)] shares no rigid structure with [a IN ?S], and
   only as they are stated do the two meet. *)
val _ = Theory.new_constant ("abs_set_rel", ``:num -> num -> bool``)
val _ = Theory.new_constant ("abs_set_g", ``:num -> num``)
val abs_set_b_def =
  new_definition ("abs_set_b_def", ``abs_set_b = (\x:num. T)``)
val abs_set_p_def =
  new_definition
    ("abs_set_p_def", ``abs_set_p (s:num -> bool) (q:bool) <=> T``)

val _ =
  test
    ("BLAST_TAC instantiates an unknown set with an abstraction \
     \over a membership",
     fn () =>
       let
         val rule =
           Tactical.prove
             (``!x:num.
                  abs_set_rel x x ==> x IN (\y. abs_set_g y IN abs_set_b)``,
              Rewrite.REWRITE_TAC [SPECIFICATION, abs_set_b_def] THEN
              Tactical.TRY Tactic.BETA_TAC THEN Rewrite.REWRITE_TAC [])
       in
         blast_solves (tableauLib.BLAST_DEPTH_TAC 4 [clasetLib.Intro rule])
           ([], ``~(abs_set_g b IN abs_set_b) ==>
                  ?S. (!x. abs_set_rel x x ==> x IN S) /\ ~((b:num) IN S)``)
       end)

(* The set has its value from the rule's first argument when the
   membership in the second is met, and reduces to another one. *)
val _ =
  test
    ("BLAST_TAC meets a membership in a set an earlier argument gives",
     fn () =>
       let
         val rule =
           Tactical.prove
             (``!x. abs_set_p (\y. abs_set_g y IN abs_set_b)
                      (abs_set_g x IN abs_set_b)``,
              Rewrite.REWRITE_TAC [abs_set_p_def])
       in
         blast_solves (tableauLib.BLAST_DEPTH_TAC 4 [clasetLib.Intro rule])
           ([], ``?S. abs_set_p S ((a:num) IN S)``)
       end)

(* Once the first arguments give the unknown functions the identity, the
   abstraction contracts to the constant the rule states. *)
val _ = Theory.new_constant ("contract_p", ``:num -> bool``)
val _ = Theory.new_constant ("contract_r", ``:num -> num -> bool``)
val contract_one_def =
  new_definition
    ("contract_one_def",
     ``contract_one (h:num -> num) (p:num -> bool) <=> T``)
val contract_two_def =
  new_definition
    ("contract_two_def",
     ``contract_two (h:num -> num) (k:num -> num) (r:num -> num -> bool) <=>
         T``)

val _ =
  List.app
    (fn (name, statement, goal) =>
       test
         ("BLAST_TAC meets a constant with " ^ name,
          fn () =>
            let
              val rule =
                Tactical.prove
                  (statement,
                   Rewrite.REWRITE_TAC [contract_one_def, contract_two_def])
            in
              blast_solves (tableauLib.BLAST_TAC [clasetLib.Intro rule])
                ([], goal)
            end))
    [("an abstraction that contracts to it",
      ``contract_one (\z. z) contract_p``,
      ``?h. contract_one h (\z. contract_p (h z))``),
     ("two abstractions that contract to it",
      ``contract_two (\z. z) (\z. z) contract_r``,
      ``?h k. contract_two h k (\z w. contract_r (h z) (k w))``)]

(* A goal closes against an assumption that gives its unknown set a
   value, an abstraction over a membership.  Before the value is given,
   the memberships in the second arguments share no rigid structure.
   They close in the leader of a split that shares [u]. *)
val _ =
  test
    ("BLAST_TAC closes against an assumption that gives a set inside a split",
     fn () =>
       blast_solves (tableauLib.BLAST_DEPTH_TAC 4 [])
         ([], ``r (\y:'a. g y IN (B:'b -> bool)) (g a IN B) ==>
                ~p c ==> ~q c ==>
                ?s u:'c. (r s (a IN s) /\ ~p u) /\ ~q u``))

val _ =
  test
    ("public blast calls do not leak claset theory or depth state",
     fn () =>
       let
         fun rule_names () =
           map (fn (_, (name, _)) => name)
             (clasetLib.rules_of (clasetLib.the_claset ()))
         val p = mk_var ("state_p", bool)
         val q = mk_var ("state_q", bool)
         val before_rules = rule_names ()
         val before_theory = Theory.current_theory ()
         val before_depth = !tableauLib.depth_limit
         val success =
           blast_solves (tableauLib.BLAST_TAC [])
             ([], mk_imp (p, p))
         val failure =
           blast_fails (tableauLib.BLAST_DEPTH_TAC 0 [])
             ([], mk_disj (p, q))
       in
         success andalso failure andalso
         before_rules = rule_names () andalso
         before_theory = Theory.current_theory () andalso
         before_depth = !tableauLib.depth_limit andalso
         before_depth = 20
       end)

(* A universal assumption expands into a metavariable, and an equivalence
   elimination then hands the same metavariable to both of its branches:
   whichever branch is attempted first decides the variable and the other
   inherits that decision.  Neither order dominates -- the two goals below
   are mirror images and each is closed only by the order that loses the
   other -- so the order is a choice the search has to be able to revisit.
   Neither goal is a benchmark entry. *)
val shared_metavariable_splits =
  [("a universal equivalence over a disjunction",
    “(!y:'a. y IN A \/ y IN B <=> y = c) ==> z IN A ==> c IN A”),
   ("its mirror image",
    “(!y:'a. y NOTIN A /\ y NOTIN B <=> y <> c) ==>
      z IN A ==> c IN A”)]

val _ =
  List.app
    (fn (name, proposition) =>
      test
        ("blast retries a shared-metavariable split: " ^ name,
         fn () =>
           blast_solves (tableauLib.BLAST_DEPTH_TAC 2 [])
             ([], proposition)))
    shared_metavariable_splits

(* A split is retried with a follower leading when a value of the shared
   unknown could have served the leader better than the unknown open.  In
   most goals below, [?x = c] in the leader [?x = c ==> c IN A] needs the
   value [z] to be substituted, and a follower that reaches [?x IN A], by
   whatever rules, gives it.  In "a substitution", the leader's branch
   substitutes [z] for [c] with the unknown open, which then can no longer
   be given the value [c] that its sibling needs.  In "a split in the
   follower", the leader fails before the second split is reached, which
   then needs a retry of its own while the first is retried.  Isabelle's
   blast, retrying no split, proves none of these goals. *)
fun solves_soon tactic goal =
  autoTestTimeout.apply (Time.fromSeconds 10)
    (fn () => blast_solves tactic goal) ()
  handle autoTestTimeout.TIMEOUT _ => false

val _ =
  List.app
    (fn (name, depth, goal) =>
       test
         ("blast retries a split whose leader a value serves: " ^ name,
          fn () =>
            solves_soon (tableauLib.BLAST_DEPTH_TAC depth []) ([], goal)))
    [("a literal follower", 2,
      “(z:'a) IN A ==> ?x. (x = c ==> c IN A) /\ x IN A”),
     ("a conjunction", 2,
      “(z:'a) IN A ==> ?x. (x = c ==> c IN A) /\ x IN A /\ x IN A”),
     ("an implication", 2,
      “(d:'a) IN A ==> ?x. (x = c ==> c IN A) /\ (~(x = c) ==> x = d)”),
     ("a disjunction", 3,
      “(z:'a) IN A ==> ?x. (x = c ==> c IN A) /\ (x IN A \/ x IN B)”),
     ("a double negation", 3,
      “(z:'a) IN A ==> ?x. (x = c ==> c IN A) /\ ~~(x IN A)”),
     ("an equivalence", 3,
      “(z:'a) IN A ==> ?x. (x = c ==> c IN A) /\ (x IN A <=> T)”),
     ("a quantifier", 3,
      “(z:'a) IN A ==> ?x. (x = c ==> c IN A) /\ !y:'b. x IN A”),
     ("an instantiation", 4,
      “(z:'a) IN A ==>
       ?x. (x = c ==> c IN A) /\ ?y. y IN A /\ x = y”),
     ("an unknown inside an equation", 2,
      “(c:'a) IN A ==> ?x. (c = f x ==> f x IN A) /\ x = z”),
     ("a substitution", 3,
      “(!y:'a. ((f c:'b) = f y <=> c = z) <=> y IN A ==> R y c) ==>
       c IN A ==> z IN A ==>
       ?x. (c = x ==> x IN A) /\ (R x x <=> z = x)”),
     ("a split in the follower", 4,
      “r (d:'a) ==> q d ==>
       ?x y. (x = c ==> r c) /\ ((y = c ==> r c) /\ q y) /\ q x”)]

(* The step that needs the value can be hidden: a cited rule or a
   definition opens [split_guard c ?x] to the equation, and a rule gives
   the leader a [P ?x], which closes against [?x IN P] only once [?x] has a
   value. *)
val split_guard_def =
  Definition.new_definition
    ("split_guard_def",
     “split_guard r (c:'a) x <=> (x = c ==> r c)”)
val split_app_def =
  Definition.new_definition
    ("split_app_def", “split_app (p:'a -> bool) x <=> p x”)
val split_at_def =
  Definition.new_definition
    ("split_at_def", “split_at (e:'a) x <=> (x = e)”)
val _ = Theory.new_constant ("split_r", “:'a -> bool”)

val _ =
  let
    val (unfold, guard) = directions split_guard_def
    val guarded = [clasetLib.SIntro guard, clasetLib.Dest unfold]
    val app = reversible_dest split_app_def
    val goal_split = “r (d:'a) ==> ?x. split_guard r c x /\ x = d”
    (* The rule leads back to the split, now with a hypothesis that gives
       [?x] its value. *)
    val again =
      prove
        (“(split_at e e ==> (x = c ==> split_r (c:'a)) /\ split_at e x) ==>
          split_at e x”,
         Rewrite.REWRITE_TAC [split_at_def] THEN
         Thm_cont.DISCH_THEN (Tactic.ACCEPT_TAC o Thm.CONJUNCT2))
    val elimination_split =
      “r (d:'a) ==>
       (!x. split_guard r c x ==> x = d ==> q x) ==> q d”
  in
    List.app
      (fn (name, depth, rules, goal) =>
         test
           ("blast retries a split whose leader needs a value in " ^ name,
            fn () =>
              solves_soon (tableauLib.BLAST_DEPTH_TAC depth rules)
                ([], goal) andalso
              solves_soon (tableauLib.BLAST_TAC rules) ([], goal)))
      [("an unsafe rule's premise", 3, [clasetLib.Intro guard], goal_split),
       ("a safe rule's premise", 3, guarded, goal_split),
       ("a definition", 5, [split_guard_def], goal_split),
       ("an elimination's premise", 3, [clasetLib.Intro guard],
        elimination_split),
       ("a split with a hypothesis more", 4, [clasetLib.Intro again],
        “split_r (e:'a) ==> ?x. (x = c ==> split_r c) /\ split_at e x”),
       ("a closing", 2, app,
        “?x:'a. (split_app P x ==> x IN P) /\ z = x”),
       ("a closing after an elimination", 2, app,
        “(!x:'a. (split_app P x ==> x IN P) ==> z = x ==> q x) ==> q z”)]
  end

(* A split is not retried to search a hopeless follower again under every
   split nested in it: each existential instance below splits
   [split_sp ?n /\ split_sp (?n + 1)], and no step of the leader needs a
   value of [?n].  Isabelle's blast fails the goal at depth 16 in
   0.6 s.  The bytecode interpreter is some thirty times slower on this
   search and on the next tests'. *)
val split_budget_seconds =
  if Systeml.ML_SYSNAME = "mosml" then 120 else 5
val _ = Theory.new_constant ("split_sp", ``:num -> bool``)
val _ = Theory.new_constant ("split_k", ``:bool``)

val _ =
  test
    ("blast does not retry a split whose leader no value serves",
     fn () =>
       autoTestTimeout.apply
         (Time.fromSeconds (Int.toLarge split_budget_seconds))
         (fn () =>
            blast_fails (tableauLib.BLAST_DEPTH_TAC 16 [])
              ([], “((?n. split_sp n /\ split_sp (n + 1)) ==> split_k) ==>
                    split_sp 3 ==> split_k”))
         ()
       handle autoTestTimeout.TIMEOUT _ => false)

(* A split is not retried to repeat its first attempt.  In the first goal
   below, each instance of the assumption splits [?y IN A] from
   [?y = c ==> c IN B].  [?y IN A] closes against [z IN A]; when [z = c]
   then fails, it is searched on with [?y] open, which covers the [c IN A]
   that a retry would search.  [?x IN B /\ ?x = c] splits alike.  Retrying
   either grew the search by more than 2 a depth, to 55 s for BLAST_TAC;
   Isabelle's blast fails the goal in 0.2 s.  In the second, a retry with
   [split_z ?x] leading, which nothing decides, would search it again under
   every split nested in it. *)
val _ =
  List.app
    (fn (name, goal) =>
       test
         ("blast does not retry a split to repeat its first attempt" ^ name,
          fn () =>
            autoTestTimeout.apply
              (Time.fromSeconds (Int.toLarge split_budget_seconds))
              (fn () => blast_fails (tableauLib.BLAST_TAC []) ([], goal)) ()
            handle autoTestTimeout.TIMEOUT _ => false))
    [("",
      “(z:'a) IN A /\ (!y. y IN A ==> y = c ==> c IN B) ==>
       ?x. x IN B /\ x = c”),
     (" when nothing decides the unknown",
      “?x:'a. (x = c ==> r c) /\ split_z x”)]

(* -------------------------------------------------------------------------
 * Pelletier 1--46, 52 and 62.
 *
 * The formulae follow the corrected standard formulations used by
 * Isabelle/HOL's HOL/ex/Classical.thy.  In particular, 28 and 34 are the
 * amended versions, and 62 is the JAR 18 (1997), page 135 correction.
 * ------------------------------------------------------------------------- *)

val pelletier_corpus : (int * Term.term) list =
  [(1, “(P ==> Q) <=> (~Q ==> ~P)”),
   (2, “~~P <=> P”),
   (3, “~(P ==> Q) ==> (Q ==> P)”),
   (4, “(~P ==> Q) <=> (~Q ==> P)”),
   (5, “((P \/ Q) ==> (P \/ R)) ==> (P \/ (Q ==> R))”),
   (6, “P \/ ~P”),
   (7, “P \/ ~~~P”),
   (8, “((P ==> Q) ==> P) ==> P”),
   (9, “((P \/ Q) /\ (~P \/ Q) /\ (P \/ ~Q)) ==>
         ~(~P \/ ~Q)”),
   (10, “(Q ==> R) /\ (R ==> P /\ Q) /\ (P ==> Q \/ R) ==>
          (P <=> Q)”),
   (11, “P <=> P”),
   (12, “((P <=> Q) <=> R) <=> (P <=> (Q <=> R))”),
   (13, “(P \/ (Q /\ R)) <=> ((P \/ Q) /\ (P \/ R))”),
   (14, “(P <=> Q) <=> ((Q \/ ~P) /\ (~Q \/ P))”),
   (15, “(P ==> Q) <=> (~P \/ Q)”),
   (16, “(P ==> Q) \/ (Q ==> P)”),
   (17, “((P /\ (Q ==> R)) ==> ss) <=>
          ((~P \/ Q \/ ss) /\ (~P \/ ~R \/ ss))”),
   (18, “?y:'a. !x. P y ==> P x”),
   (19, “?x:'a. !y z. (P y ==> Q z) ==> (P x ==> Q x)”),
   (20, “(!x:'a y. ?z. !w. P x /\ Q y ==> R z /\ ss w) ==>
          ((?x y. P x /\ Q y) ==> ?z. R z)”),
   (21, “(?x:'a. P ==> Q x) /\ (?x. Q x ==> P) ==>
          ?x. P <=> Q x”),
   (22, “(!x:'a. P <=> Q x) ==> (P <=> !x. Q x)”),
   (23, “(!x:'a. P \/ Q x) <=> (P \/ !x. Q x)”),
   (24, “~(?x:'a. ss x /\ Q x) /\
          (!x. P x ==> Q x \/ R x) /\
          (~(?x. P x) ==> ?x. Q x) /\
          (!x. Q x \/ R x ==> ss x) ==>
          ?x. P x /\ R x”),
   (25, “(?x:'a. P x) /\
          (!x. L x ==> ~(M x /\ R x)) /\
          (!x. P x ==> M x /\ L x) /\
          ((!x. P x ==> Q x) \/ (?x. P x /\ R x)) ==>
          ?x. Q x /\ P x”),
   (26, “((?x:'a. p x) <=> (?x. q x)) /\
          (!x y. p x /\ q y ==> (r x <=> s y)) ==>
          ((!x. p x ==> r x) <=> (!x. q x ==> s x))”),
   (27, “(?x:'a. P x /\ ~Q x) /\
          (!x. P x ==> R x) /\
          (!x. M x /\ L x ==> P x) /\
          ((?x. R x /\ ~Q x) ==> !x. L x ==> ~R x) ==>
          !x. M x ==> ~L x”),
   (28, “(!x:'a. P x ==> !y. Q y) /\
          ((!x. Q x \/ R x) ==> ?x. Q x /\ ss x) /\
          ((?x. ss x) ==> !x. L x ==> M x) ==>
          !x. P x /\ L x ==> M x”),
   (29, “(?x:'a. ff x) /\ (?y. G y) ==>
          (((!x. ff x ==> H x) /\ (!y. G y ==> J y)) <=>
           (!x y. ff x /\ G y ==> H x /\ J y))”),
   (30, “(!x:'a. P x \/ Q x ==> ~R x) /\
          (!x. (Q x ==> ~ss x) ==> P x /\ R x) ==>
          !x. ss x”),
   (31, “~(?x:'a. P x /\ (Q x \/ R x)) /\
          (?x. L x /\ P x) /\
          (!x. ~R x ==> M x) ==>
          ?x. L x /\ M x”),
   (32, “(!x:'a. P x /\ (Q x \/ R x) ==> ss x) /\
          (!x. ss x /\ R x ==> L x) /\
          (!x. M x ==> R x) ==>
          !x. P x /\ M x ==> L x”),
   (33, “(!x:'a. P a /\ (P x ==> P b) ==> P c) <=>
          (!x. (~P a \/ P x \/ P c) /\
               (~P a \/ ~P b \/ P c))”),
   (34, “((?x:'a. !y. p x <=> p y) <=>
           ((?x. q x) <=> (!y. p y))) <=>
          ((?x. !y. q x <=> q y) <=>
           ((?x. p x) <=> (!y. q y)))”),
   (35, “?x:'a y. P x y ==> !u v. P u v”),
   (36, “(!x:'a. ?y. J x y) /\
          (!x. ?y. G x y) /\
          (!x y. J x y \/ G x y ==>
                 !z. J y z \/ G y z ==> H x z) ==>
          !x. ?y. H x y”),
   (37, “(!z:'a. ?w. !x. ?y.
             (P x z ==> P y w) /\ P y z /\
             (P y w ==> ?u. Q u w)) /\
          (!x z. ~P x z ==> ?y. Q y z) /\
          ((?x y. Q x y) ==> !x. R x x) ==>
          !x. ?y. R x y”),
   (38, “(!x:'a. p a /\ (p x ==> ?y. p y /\ r x y) ==>
                   ?z w. p z /\ r x w /\ r w z) <=>
          (!x. (~p a \/ p x \/
                 (?z w. p z /\ r x w /\ r w z)) /\
               (~p a \/ ~(?y. p y /\ r x y) \/
                 (?z w. p z /\ r x w /\ r w z)))”),
   (39, “~(?x:'a. !y. ff y x <=> ~ff y y)”),
   (40, “(?y:'a. !x. ff x y <=> ff x x) ==>
          ~(!x. ?y. !z. ff z y <=> ~ff z x)”),
   (41, “(!z:'a. ?y. !x. f x y <=> (f x z /\ ~f x x)) ==>
          ~(?z. !x. f x z)”),
   (42, “~(?y:'a. !x. p x y <=> ~(?z. p x z /\ p z x))”),
   (43, “(!x:'a y. q x y <=> (!z. p z x <=> p z y)) ==>
          (!x y. q x y <=> q y x)”),
   (44, “(!x:'a. f x ==>
                 ?y. g y /\ h x y /\ (?z. g z /\ ~h x z)) /\
          (?x. j x /\ (!y. g y ==> h x y)) ==>
          ?x. j x /\ ~f x”),
   (45, “(!x:'a. f x /\
                 (!y. g y /\ h x y ==> j x y) ==>
                 !y. g y /\ h x y ==> k y) /\
          ~(?y. l y /\ k y) /\
          (?x. f x /\ (!y. h x y ==> l y) /\
               (!y. g y /\ h x y ==> j x y)) ==>
          ?x. f x /\ ~(?y. g y /\ h x y)”),
   (46, “(!x:'a. f x /\
                 (!y. f y /\ h y x ==> g y) ==> g x) /\
          ((?x. f x /\ ~g x) ==>
           ?x. f x /\ ~g x /\
               (!y. f y /\ ~g y ==> j x y)) /\
          (!x y. f x /\ f y /\ h x y ==> ~j y x) ==>
          !x. f x ==> g x”),
   (52, “(?z w:'a. !x y. P x y <=> (x = z) /\ (y = w)) ==>
          ?w. !y. (?z. !x. P x y <=> (x = z)) <=> (y = w)”),
   (62, “(!x:'a. p a /\ (p x ==> p (f x)) ==> p (f (f x))) <=>
          (!x. (~p a \/ p x \/ p (f (f x))) /\
               (~p a \/ ~p (f x) \/ p (f (f x))))”)]

(* The bytecode interpreter is slower on the Pelletier corpus. *)
val pelletier_budget_seconds =
  if Systeml.ML_SYSNAME = "mosml" then 240 else 30
val pelletier_budget = Time.fromSeconds (Int.toLarge pelletier_budget_seconds)
val pelletier_solved = ref 0

(* Problems the tableau search does not yet solve within the budget.
   These are search deficiencies to fix, not properties of the goals.
   Entries are asserted to fail, so fixing one turns this suite red until
   it is removed from the list.  A problem is NEVER to be closed by naming
   it, or its statement, in a preprocessor, rewrite table or claset
   seed. *)
val pelletier_expected_failures = []

fun expected_failure number =
  List.exists (fn known => known = number) pelletier_expected_failures

fun run_pelletier (number, proposition) =
  let
    val expected = expected_failure number
    val name =
      "BLAST_TAC Pelletier " ^ Int.toString number ^
      (if expected then " (expected failure)" else "")
    val _ = tprint name
    val start = Time.now ()
    val timed_out = ref false
    val solved =
      autoTestTimeout.apply pelletier_budget
        (fn () =>
          case test_valid (tableauLib.BLAST_TAC [])
                 ([], proposition) of
              ([], validation) => (ignore (validation []); true)
            | _ => false) ()
      handle autoTestTimeout.TIMEOUT _ => (timed_out := true; false)
           | HOL_ERR _ => false
    val elapsed = Time.- (Time.now (), start)
    val within = Time.< (elapsed, pelletier_budget)
  in
    if solved andalso within then
      if expected then
        die (name ^ " now solves: remove it from " ^
             "pelletier_expected_failures and raise the count")
      else (pelletier_solved := !pelletier_solved + 1; OK ())
    else if expected then OK ()
    else if !timed_out orelse not within then
      die (name ^ " exceeded its " ^ Int.toString pelletier_budget_seconds ^
           " second budget")
    else
      die (name ^ " did not solve the goal")
  end

val _ = List.app run_pelletier pelletier_corpus

val _ =
  test
    ("BLAST_TAC Pelletier solved-goal count",
     fn () =>
       (!pelletier_solved =
          length pelletier_corpus - length pelletier_expected_failures)
       andalso (!pelletier_solved = 48))

(* -------------------------------------------------------------------------
 * Table-1 depths, set problems, Halting II, and robustness.
 * ------------------------------------------------------------------------- *)

val blast_regression_budget = Time.fromSeconds 30

fun timed_blast name budget tactic goal =
  let
    val _ = tprint name
    val started = Time.now ()
    val timed_out = ref false
    val solved =
      autoTestTimeout.apply budget
        (fn () => blast_solves tactic goal) ()
      handle autoTestTimeout.TIMEOUT _ => (timed_out := true; false)
           | HOL_ERR _ => false
    val elapsed = Time.- (Time.now (), started)
  in
    if solved andalso Time.< (elapsed, budget) then OK ()
    else if !timed_out orelse not (Time.< (elapsed, budget)) then
      die (name ^ " exceeded its time budget")
    else
      die (name ^ " did not solve the goal")
  end

fun timed_blast_result name budget tactic goal =
  let
    val _ = tprint name
    val started = Time.now ()
    val solved =
      autoTestTimeout.apply budget
        (fn () =>
          case total tactic goal of
              SOME ([], _) => true
            | _ => false) ()
      handle autoTestTimeout.TIMEOUT _ => false
  in
    if solved andalso Time.< (Time.- (Time.now (), started), budget) then
      OK ()
    else
      die (name ^ " did not return a proof within its time budget")
  end

fun pelletier_problem number =
  case List.find (fn (candidate, _) => candidate = number)
         pelletier_corpus of
      SOME (_, proposition) => proposition
    | NONE => raise Fail "missing Pelletier problem"

val table1_depths =
  [(24, 4), (26, 3), (28, 3), (34, 7), (38, 4), (43, 5),
   (46, 7), (52, 7), (62, 1)]

val table1_solved = ref 0

(* Entries here are search deficiencies at the published depths, not
   properties of the goals.  Each is asserted to fail, so improved
   search must shrink the list and raise the solved-goal count. *)
val table1_expected_failures = []

fun run_table1_depth (number, depth) =
  let
    val expected =
      List.exists (fn known => known = number) table1_expected_failures
    val name =
      "BLAST_DEPTH_TAC Pelletier " ^ Int.toString number ^ " at " ^
      Int.toString depth ^
      (if expected then " (expected failure)" else "")
    val proposition = pelletier_problem number
  in
    if expected then
      (tprint name;
       if blast_exceeds blast_regression_budget
            (tableauLib.BLAST_DEPTH_TAC depth []) ([], proposition)
       then OK ()
       else
         die (name ^ " now solves: remove it from " ^
              "table1_expected_failures and raise the count"))
    else
      (timed_blast name blast_regression_budget
         (tableauLib.BLAST_DEPTH_TAC depth []) ([], proposition);
       table1_solved := !table1_solved + 1)
  end

val _ = List.app run_table1_depth table1_depths

val _ =
  test
    ("Table-1 published-depth solved-goal count",
     fn () =>
       !table1_solved =
         length table1_depths - length table1_expected_failures
       andalso !table1_solved = 9)

val _ =
  test
    ("Table-1 corpus has ordinary and measured proof drift parity",
     fn () =>
       let
         val cs =
           clasetLib.add_selims
             [("blast_not_imp", clasetSeedTheory.NOT_IMP_CELIM_THM),
              ("blast_not_forall",
               clasetSeedTheory.NOT_FORALL_CELIM_THM)]
             (clasetLib.the_claset ())
         fun same (number, depth) =
           let
             val goal = ([], pelletier_problem number)
             val ordinary =
               search_goal (Context.snapshot ())
                 cs depth goal (fn proof => proof)
             val measured =
               blastSearch.searchGoalMeasured (Context.snapshot ())
                 {debug = false, stop = fn () => false}
                 cs depth goal (fn proof => proof)
           in
             #completion measured = blastSearch.Completed andalso
             same_proof_options (ordinary, #result measured)
           end
       in
         List.all same table1_depths
       end)

(* The elimination rules that decompose a negated implication or universal
   are not seeded into the default claset, so a caller passing a claset of
   its own would search without them if the entry point did not add them. *)
val _ =
  test
    ("a claset given to CS_BLAST_DEPTH_TAC gains the blast elim rules",
     fn () =>
       let
         val p = mk_var ("blast_selims_p", Type.bool)
         val q = mk_var ("blast_selims_q", Type.bool)
         val cs = clasetLib.the_claset ()
         val seeded =
           List.exists
             (fn (_, (name, _)) => name = "blast_not_imp")
             (clasetLib.rules_of cs)
       in
         not seeded andalso
         blast_solves (tableauLib.CS_BLAST_DEPTH_TAC cs 4)
           ([mk_neg (mk_imp (p, q))], p)
       end)

val _ =
  test
    ("BLAST reports claset conflicts in its elimination declaration order",
     fn () =>
       let
         val p = mk_var ("blast_selim_conflict", Type.bool)
         (* The wrong kind is deliberate: this tests the conflict warning,
            not an introduction step.  The goal closes by assumption. *)
         val cs = clasetLib.empty_cs
           |> add_sintros [("blast_not_imp", boolTheory.TRUTH)]
           |> add_intros
                [("already_intro", clasetSeedTheory.NOT_FORALL_CELIM_THM)]
         val warnings = ref []
         fun collect warning = warnings := warning :: !warnings
         val solved =
           Lib.with_flag (Feedback.WARNING_outstream, collect)
             (fn () =>
               blast_solves (tableauLib.CS_BLAST_DEPTH_TAC cs 0) ([p], p))
             ()
       in
         solved andalso
         (case rev (!warnings) of
              [duplicate, cross_kind] =>
                String.isSubstring "Ignoring duplicate safe elimination rule"
                  duplicate andalso
                String.isSubstring
                  "Rule already declared as a different unsafe introduction"
                  cross_kind
            | _ => false)
       end)

(* A tactic given facts reports a claset's duplicate of the tableau's
   elimination rule once, as merging that rule into the claset with the
   facts reports it. *)
val _ =
  test
    ("BLAST given facts reports a duplicate elimination rule once",
     fn () =>
       let
         val p = mk_var ("blast_selim_once_p", Type.bool)
         val q = mk_var ("blast_selim_once_q", Type.bool)
         val cs =
           clasetLib.add_selims
             [("own_not_imp", clasetSeedTheory.NOT_IMP_CELIM_THM)]
             clasetLib.empty_cs
         val warnings = ref []
         fun collect warning = warnings := warning :: !warnings
         val solved =
           Lib.with_flag (Feedback.WARNING_outstream, collect)
             (fn () =>
               blast_solves (tableauLib.CS_BLAST_TAC cs [boolTheory.TRUTH])
                 ([mk_neg (mk_imp (p, q))], p))
             ()
       in
         solved andalso
         length
           (List.filter
              (String.isSubstring "Ignoring duplicate safe elimination rule")
              (!warnings)) = 1
       end)

val _ =
  test
    ("Table-1 depth accounting rejects shallower bounds",
     fn () =>
       blast_fails (tableauLib.BLAST_DEPTH_TAC 2 [])
         ([], pelletier_problem 26) andalso
       blast_fails (tableauLib.BLAST_DEPTH_TAC 2 [])
         ([], pelletier_problem 28))

(* These are the classical set rules used only by this selftest.  In
   particular there is deliberately no rule for ~(x IN UNIV): the blast
   paper reports that it greatly enlarges the Singleton search space.  A
   seed change that adds one must keep these tests passing. *)

val SET_EQUAL_I =
  prove
    (“!A B:'a set. A SUBSET B ==> B SUBSET A ==> (A = B)”,
     PROVE_TAC [SUBSET_ANTISYM])

val SET_SUBSET_I =
  prove
    (“!A B:'a set. (!x. x IN A ==> x IN B) ==> A SUBSET B”,
     REWRITE_TAC [SUBSET_DEF])

val SET_SUBSET_D =
  prove
    (“!A B:'a set. !x. A SUBSET B ==> x IN A ==> x IN B”,
     REWRITE_TAC [SUBSET_DEF] THEN PROVE_TAC [])

val SET_SUBSET_CE =
  prove
    (“!A B:'a set. !x R. A SUBSET B ==>
       (x NOTIN A ==> R) ==> (x IN B ==> R) ==> R”,
     REWRITE_TAC [SUBSET_DEF] THEN PROVE_TAC [])

val SET_INTER_I =
  prove
    (“!x A B:'a set. x IN A ==> x IN B ==> x IN A INTER B”,
     REWRITE_TAC [IN_INTER] THEN PROVE_TAC [])

val SET_INTER_E =
  prove
    (“!x A B:'a set. !R. x IN A INTER B ==>
       (x IN A ==> x IN B ==> R) ==> R”,
     REWRITE_TAC [IN_INTER] THEN PROVE_TAC [])

val SET_UNION_CI =
  prove
    (“!x A B:'a set. (x NOTIN B ==> x IN A) ==> x IN A UNION B”,
     REWRITE_TAC [IN_UNION] THEN PROVE_TAC [])

val SET_UNION_E =
  prove
    (“!x A B:'a set. !R. x IN A UNION B ==>
       (x IN A ==> R) ==> (x IN B ==> R) ==> R”,
     REWRITE_TAC [IN_UNION] THEN PROVE_TAC [])

val SET_BIGUNION_I =
  prove
    (“!x (C:'a set set) A. x IN A ==> A IN C ==>
       x IN BIGUNION C”,
     REWRITE_TAC [IN_BIGUNION] THEN PROVE_TAC [])

val SET_BIGUNION_E =
  prove
    (“!x (C:'a set set) R. x IN BIGUNION C ==>
       (!A. x IN A ==> A IN C ==> R) ==> R”,
     REWRITE_TAC [IN_BIGUNION] THEN PROVE_TAC [])

val SET_BIGUNION_IMAGE_I =
  prove
    (“!y (f:'a -> 'b set) C x. x IN C ==> y IN f x ==>
       y IN BIGUNION (IMAGE f C)”,
     REWRITE_TAC [IN_BIGUNION_IMAGE] THEN PROVE_TAC [])

val SET_BIGUNION_IMAGE_E =
  prove
    (“!y (f:'a -> 'b set) C R. y IN BIGUNION (IMAGE f C) ==>
       (!x. x IN C ==> y IN f x ==> R) ==> R”,
     REWRITE_TAC [IN_BIGUNION_IMAGE] THEN PROVE_TAC [])

val SET_BIGINTER_IMAGE_I =
  prove
    (“!y (f:'a -> 'b set) C. (!x. x IN C ==> y IN f x) ==>
       y IN BIGINTER (IMAGE f C)”,
     REWRITE_TAC [IN_BIGINTER_IMAGE])

val SET_BIGINTER_IMAGE_D =
  prove
    (“!y (f:'a -> 'b set) C x. y IN BIGINTER (IMAGE f C) ==>
       x IN C ==> y IN f x”,
     REWRITE_TAC [IN_BIGINTER_IMAGE] THEN PROVE_TAC [])

val SET_BIGINTER_IMAGE_E =
  prove
    (“!y (f:'a -> 'b set) C x R.
       y IN BIGINTER (IMAGE f C) ==>
       (x NOTIN C ==> R) ==> (y IN f x ==> R) ==> R”,
     REWRITE_TAC [IN_BIGINTER_IMAGE] THEN PROVE_TAC [])

val SET_SUBSET_SINGLETON_I =
  prove
    (“!ss:'a set set.
       (!x y. x IN ss ==> y IN ss ==> (x = y)) ==>
       ?z. ss SUBSET {z}”,
     PROVE_TAC [MEMBER_NOT_EMPTY, SUBSET_DEF, IN_SING])

val SET_SINGLETON_I =
  prove
    (“!x:'a. x IN {x}”,
     REWRITE_TAC [IN_SING])

val SET_SINGLETON_E =
  prove
    (“!x y:'a. !R. x IN {y} ==> (x = y ==> R) ==> R”,
     REWRITE_TAC [IN_SING] THEN PROVE_TAC [])

val blast_set_common_rules =
  [clasetLib.SIntro SET_EQUAL_I,
   clasetLib.SIntro SET_SUBSET_I,
   clasetLib.Dest SET_SUBSET_D,
   clasetLib.Elim SET_SUBSET_CE,
   clasetLib.SIntro SET_INTER_I,
   clasetLib.SElim SET_INTER_E,
   clasetLib.SIntro SET_UNION_CI,
   clasetLib.SElim SET_UNION_E,
   clasetLib.SIntro SET_SINGLETON_I,
   clasetLib.SElim SET_SINGLETON_E]

(* A set former reaches an engine only through a rule's variable, and the
   crossing writes [P x] as [x IN P], so the beta redex an instantiation
   creates is spelled [x IN (\y. b)].  blast's normaliser has to reduce it
   as it reduces any other redex; without that the set former stays an atom
   and the subset rule's premise can never be closed. *)
val _ =
  test
    ("blast reduces a membership an instantiation put behind a set former",
     fn () =>
       blast_solves (tableauLib.BLAST_DEPTH_TAC 4 blast_set_common_rules)
         ([], “(\x:'a. x IN A) SUBSET A”) andalso
       blast_solves (tableauLib.BLAST_DEPTH_TAC 4 blast_set_common_rules)
         ([], “A SUBSET (\x:'a. x IN A)”) andalso
       blast_solves (tableauLib.BLAST_DEPTH_TAC 4 blast_set_common_rules)
         ([], “(A:'a set) SUBSET C ==> (\x. x IN A) SUBSET (\x. x IN C)”))

(* [\x. a = x] eta-contracts to [$= a], so the membership a subset rule
   states, [S IN (\x. a = x)], is held as [S IN $= a]: a membership whose
   set is a partial application of equality, which no set rule reads.  As
   a predicate it is the equation [a = S], what Isabelle's mem_Collect_eq
   reads [S : {x. a = x}] as, and the hypothesis substitution needs it in
   that spelling. *)
val _ =
  test
    ("blast reads a membership in a contracted equality as the equation",
     fn () =>
       blast_solves (tableauLib.BLAST_DEPTH_TAC 4 blast_set_common_rules)
         ([], “(\x:'a. a = x) = {a}”) andalso
       blast_solves (tableauLib.BLAST_DEPTH_TAC 4 blast_set_common_rules)
         ([], “(\x:'a. a = x) SUBSET {a}”))

(* A set is a predicate, so a variable applied to two arguments is a set
   of its last one, as a rule about [Sigma] reads it: [Q x y] is
   [y IN Q x].  Blast holds the first applied, and the two spellings have
   to meet, when a branch closes and when a rule is matched.  None of the
   goals is a corpus entry; src/HOL/Product_Type.thy:1088
   [Collect_case_prod_Sigma] needs the crossing. *)
val _ =
  test
    ("blast crosses a membership in a partial application",
     fn () =>
       List.all (blast_solves (tableauLib.BLAST_DEPTH_TAC 4 []))
         [([], “(y:'b) IN Q (x:'a) ==> Q x y”),
          ([], “Q (x:'a) (y:'b) ==> y IN Q x”),
          ([], “(!a b. b IN Q a ==> R a b) /\ Q (x:'a) (y:'b) ==> R x y”),
          ([], “(!a b. Q a b ==> R a b) /\ (y:'b) IN Q (x:'a) ==> R x y”)])

(* A projection applied to an explicit pair is a redex.  The engines
   reduce a goal's redexes on the way in, so blast closes such a goal
   without the simpset's [pairTheory.FST].  Neither goal below is a
   corpus entry; both arrive in the shape a translated [Sigma] produces,
   a set former over FST and SND crossed against a pair. *)
val _ =
  test
    ("blast reduces a projection applied to an explicit pair",
     fn () =>
       blast_solves (tableauLib.BLAST_DEPTH_TAC 4 [])
         ([], “!A a b. (FST ((a, b) : 'a # 'b)) IN A ==> a IN A”)
       andalso
       blast_solves (tableauLib.BLAST_DEPTH_TAC 4 [])
         ([], “!B a b. (SND ((a, b) : 'a # 'b)) IN B ==> b IN B”))

val blast_union_image_rules =
  blast_set_common_rules @
  [clasetLib.Intro SET_BIGUNION_IMAGE_I,
   clasetLib.SElim SET_BIGUNION_IMAGE_E]

val blast_inter_image_rules =
  blast_set_common_rules @
  [clasetLib.SIntro SET_BIGINTER_IMAGE_I,
   clasetLib.Dest SET_BIGINTER_IMAGE_D,
   clasetLib.Elim SET_BIGINTER_IMAGE_E]

val blast_singleton_rules =
  blast_set_common_rules @
  [clasetLib.SIntro SET_SUBSET_SINGLETON_I,
   clasetLib.Intro SET_BIGUNION_I,
   clasetLib.SElim SET_BIGUNION_E]

fun set_rules "Union-image" = blast_union_image_rules
  | set_rules "Inter-image" = blast_inter_image_rules
  | set_rules _ = blast_singleton_rules

val set_table1_problems : (string * int * Term.term) list =
  [("Union-image", 3,
    “BIGUNION (IMAGE (\x. f x UNION g x) C) =
     BIGUNION (IMAGE f C) UNION BIGUNION (IMAGE g C)”),
   ("Inter-image", 3,
    “BIGINTER (IMAGE (\x. f x INTER g x) C) =
     BIGINTER (IMAGE f C) INTER BIGINTER (IMAGE g C)”),
   ("Singleton I", 4,
    “(!x. x IN (ss:'a set set) ==>
          !y. y IN ss ==> x SUBSET y) ==>
     ?z. ss SUBSET {z}”),
   ("Singleton II", 4,
    “(!x. x IN (ss:'a set set) ==> BIGUNION ss SUBSET x) ==>
     ?z. ss SUBSET {z}”)]

val set_table1_solved = ref 0

fun run_set_table1 (name, depth, proposition) =
  let
    val _ =
      timed_blast ("BLAST_DEPTH_TAC " ^ name)
        blast_regression_budget
        (tableauLib.BLAST_DEPTH_TAC depth (set_rules name))
        ([], proposition)
  in
    set_table1_solved := !set_table1_solved + 1
  end

val _ = List.app run_set_table1 set_table1_problems

val _ =
  test
    ("Table-1 set-problem solved-goal count",
     fn () =>
       !set_table1_solved = length set_table1_problems andalso
       !set_table1_solved = 4)

fun selftest_level () =
  case Option.mapPartial Int.fromString
         (OS.Process.getEnv "HOLSELFTESTLEVEL") of
      SOME level => level
    | NONE => 1

val _ =
  if selftest_level () >= 2 then
    test
      ("rule-cache lookup probes scale below the linear baseline",
       fn () =>
         let
           fun run wrap size =
             let
               val formulas =
                 List.tabulate
                   (size,
                    fn index =>
                      wrap
                        (Const
                           (test_name
                              ("cache-benchmark-" ^ Int.toString index),
                            [])))
               val cache = blastRule.newCache traceUtil.silent
               val _ =
                 List.app
                   (fn formula =>
                      ignore
                        (unsafe_rules cache
                           clasetLib.empty_cs [] formula))
                   formulas
               val polls = ref 0
               val candidates = ref 0
               val conversions = ref 0
               val monitor : blastRule.monitor =
                 {checkpoint = fn () => polls := !polls + 1,
                  candidate =
                    fn () => candidates := !candidates + 1,
                  conversion =
                    fn () => conversions := !conversions + 1}
               val hits_before = blastRule.hitCount cache
               val _ =
                 List.app
                   (fn formula =>
                      ignore
                        (unsafe_rules_measured monitor cache
                           clasetLib.empty_cs [] formula))
                   formulas
               val actual = !polls
               val reference = ref 0

               fun reference_find formula =
                 let
                   fun find [] = false
                     | find (entry :: rest) =
                         (reference := !reference + 1;
                          aconv (entry, formula) orelse find rest)
                 in
                   find (rev formulas)
                 end

               val reference_hits =
                 List.all reference_find formulas
             in
               (actual, !reference, reference_hits andalso
                !candidates = 0 andalso !conversions = 0 andalso
                blastRule.hitCount cache - hits_before = size)
             end

           fun scales wrap =
             let
               val (small, linear_small, small_ok) = run wrap 256
               val (large, linear_large, large_ok) = run wrap 512
             in
               small_ok andalso large_ok andalso small > 0 andalso
               large <= 3 * small andalso
               linear_large > 3 * linear_small andalso
               linear_large > 32 * large
             end
         in
           scales I andalso scales mkGoal
         end)
  else ()

val _ = Parse.temp_remove_rules_for_term "OO"
val _ = Parse.hide "OO"

val halting_ii =
  “(((?x:'a. A x /\ (!y. C y ==> !z. D x y z)) ==>
      (?w. C w /\ (!y. C y ==> !z. D w y z))) /\
    (!w. C w /\ (!u. C u ==> !v. D w u v) ==>
      !y z.
        (C y /\ P y z ==> Q w y z /\ HaltingOutcome w g) /\
        (C y /\ ~P y z ==> Q w y z /\ HaltingOutcome w b)) /\
    ((?w. C w /\
       (!y. (C y /\ P y y ==> Q w y y /\ HaltingOutcome w g) /\
            (C y /\ ~P y y ==> Q w y y /\ HaltingOutcome w b))) ==>
     (?v. C v /\
       (!y. (C y /\ P y y ==> P v y /\ HaltingOutcome v g) /\
            (C y /\ ~P y y ==> P v y /\ HaltingOutcome v b))))) ==>
   (((?v. C v /\
       (!y. (C y /\ P y y ==> P v y /\ HaltingOutcome v g) /\
            (C y /\ ~P y y ==> P v y /\ HaltingOutcome v b))) ==>
     (?u. C u /\
       (!y. (C y /\ P y y ==> ~P u y) /\
            (C y /\ ~P y y ==> P u y /\ HaltingOutcome u b)))) ==>
    ~(?x. A x /\ (!y. C y ==> !z. D x y z)))”

val _ =
  if selftest_level () >= 2 then
    timed_blast "BLAST_DEPTH_TAC Halting II" (Time.fromSeconds 120)
      (tableauLib.BLAST_DEPTH_TAC 7 []) ([], halting_ii)
  else ()

val _ =
  test
    ("higher-order unification requirement fails cleanly",
     fn () =>
       let
         val goal = ([], “?f:'a -> 'a. f x = x”)
         val started = Time.now ()
         val failed =
           autoTestTimeout.apply blast_regression_budget
             (fn () =>
                blast_fails
                  (tableauLib.BLAST_DEPTH_TAC 2 []) goal) ()
           handle autoTestTimeout.TIMEOUT _ => false
       in
         failed andalso
         Time.< (Time.- (Time.now (), started),
                 blast_regression_budget)
       end)

(* An elimination whose conclusion is no variable cannot be used; every
   search of a claset that holds it says so, once, though its conversion
   is kept from the first. *)
val _ =
  test
    ("every search of a claset reports an ill-formed elimination once",
     fn () =>
       let
         val n = mk_var ("reported_bad_n", numSyntax.num)
         val even = mk_comb (mk_const ("EVEN", numSyntax.num --> bool), n)
         val odd = mk_comb (mk_const ("ODD", numSyntax.num --> bool), n)
         val bad = GEN n (DISCH even (DISJ1 (ASSUME even) odd))
         val claset = add_elims [("ill-formed", bad)] clasetLib.empty_cs
         val goal =
           ([mk_comb (mk_const ("EVEN", numSyntax.num --> bool),
                      numSyntax.term_of_int 2)],
            mk_var ("reported_bad_goal", bool))
         fun reports () =
           let
             val output = ref ([] : string list)
             fun collect text = output := text :: !output
             val _ =
               Lib.with_flag (Feedback.MESG_outstream, collect)
                 (fn () =>
                    search_for_replay
                      (HOLFlags.set_flagC
                         (traceUtil.flag blastRule.tracer, 1)
                         (Context.snapshot ()))
                      claset 1 goal (fn proof => proof)) ()
           in
             length
               (List.filter
                  (String.isSubstring "Ignoring ill-formed elimination rule")
                  (!output))
           end
         val first = reports ()
         val second = reports ()
       in
         first = 1 andalso second = 1
       end)

val _ =
  test
    ("weak [elim] marker warns and is skipped without aborting",
     fn () =>
       let
         val p = mk_var ("marked_weak_p", bool)
         val q = mk_var ("marked_weak_q", bool)
         val r = mk_var ("marked_weak_r", bool)
         val weak =
           GENL [p, q, r]
             (DISCH p (DISCH q (DISCH r (ASSUME r))))
         val output = ref ([] : string list)
         val old_trace = HOLFlags.current_trace "blast.trace"
         val started = Time.now ()
         fun collect text = output := text :: !output
         val _ = HOLFlags.set_trace "blast.trace" 1
         val (solved, skipped) =
           Lib.with_flag (Feedback.WARNING_outstream, collect)
             (fn () =>
                let
                  val (tagged, leftovers) =
                    clasetLib.process_claset_tags
                      [clasetLib.Elim weak] clasetLib.empty_cs
                  val converted =
                    blastRule.convertElim (blastRule.newCache level_one)
                      [] weak
                  val solved =
                    blast_solves
                      (tableauLib.BLAST_DEPTH_TAC 0
                         [clasetLib.Elim weak])
                      ([p, mk_imp (p, q)], q)
                in
                  (solved, null leftovers andalso
                           length (clasetLib.rules_of tagged) = 1 andalso
                           not (Option.isSome converted))
                end) ()
         val _ = HOLFlags.set_trace "blast.trace" old_trace
         val warning = String.concat (rev (!output))
       in
         solved andalso skipped andalso
         String.isSubstring "Ignoring weak elimination rule" warning andalso
         Time.< (Time.- (Time.now (), started),
                 blast_regression_budget)
       end)

(* A caller that hands the search the same rules at every call pays for
   them once: marking a rule, taking the mark apart and declaring it are
   done once for the theorem.  Handing the very theorems again costs a
   call fewer inferences than handing new theorems of the same
   statements. *)
val _ =
  test
    ("a rule given again costs less than a new one",
     fn () =>
       let
         val p = mk_var ("given_again_p", bool)
         val q = mk_var ("given_again_q", bool)
         val goal : Abbrev.goal =
           ([], mk_imp (mk_imp (p, q), mk_imp (mk_neg q, mk_neg p)))
         val rules = [SUBSET_TRANS, SUBSET_ANTISYM, IN_INSERT]
         fun renewed theorem = EQ_MP (REFL (concl theorem)) theorem
         fun inferences theorems =
           let
             val given = map clasetLib.Intro theorems
             val _ = Count.counting_thms true
             val _ = Count.reset_thm_count ()
             val solved = blast_solves (tableauLib.BLAST_TAC given) goal
             val total = #total (Count.thm_count ())
             val _ = Count.counting_thms false
           in
             if solved then SOME total else NONE
           end
         val _ = inferences rules
         val again = inferences rules
         val renewed = inferences (map renewed rules)
       in
         case (again, renewed) of
             (SOME again, SOME renewed) => again < renewed
           | _ => false
       end)

(* A caller that searches with the same rules at every call can put
   them in the claset it hands the search instead, where they are
   inserted once and not at every call: a rule there costs a call
   nothing the search does not use. *)
val _ =
  test
    ("a rule of a given claset costs a call nothing it does not use",
     fn () =>
       let
         val p = mk_var ("given_claset_p", bool)
         val q = mk_var ("given_claset_q", bool)
         val goal : Abbrev.goal =
           ([], mk_imp (mk_imp (p, q), mk_imp (mk_neg q, mk_neg p)))
         val named =
           [("SUBSET_TRANS", SUBSET_TRANS), ("SUBSET_ANTISYM", SUBSET_ANTISYM),
            ("IN_INSERT", IN_INSERT)]
         fun inferences tactic =
           let
             val _ = Count.counting_thms true
             val _ = Count.reset_thm_count ()
             val solved = blast_solves tactic goal
             val total = #total (Count.thm_count ())
             val _ = Count.counting_thms false
           in
             if solved then SOME total else NONE
           end
         val plain = clasetLib.the_claset ()
         val extended = add_intros named plain
         val _ = inferences (tableauLib.CS_BLAST_TAC extended [])
       in
         case (inferences (tableauLib.CS_BLAST_TAC extended []),
               inferences (tableauLib.CS_BLAST_TAC plain [])) of
             (SOME given, SOME none) => given = none
           | _ => false
       end)

(* The goal's own redexes are reduced by inference, once for all the depths
   that a failing call tries. *)
val _ =
  test
    ("BLAST reduces a goal once however many depths it tries",
     fn () =>
       let
         val goal : Abbrev.goal =
           ([``!n:num. step_p n ==> step_p (step_f n)``,
             ``!n:num. step_q n ==> step_q (step_f n)``,
             ``(step_p:num -> bool) (FST (a:num, b:num))``,
             ``(step_q:num -> bool) (SND (a:num, b:num))``],
            ``step_r:bool``)
         fun inferences limit =
           let
             val _ = Count.counting_thms true
             val _ = Count.reset_thm_count ()
             val failed =
               Lib.with_flag (tableauLib.depth_limit, limit)
                 (blast_fails (tableauLib.BLAST_TAC [])) goal
             val total = #total (Count.thm_count ())
             val _ = Count.counting_thms false
           in
             if failed then SOME total else NONE
           end
         val _ = inferences 1
       in
         case (inferences 1, inferences 4) of
             (SOME few, SOME more) => few = more
           | _ => false
       end)

(* CS_BLAST_TAC searches with the claset it is given, in place of the
   context's: a goal the given rule proves, and the context's claset
   does not, is proved, and the facts the call hands it are used. *)
val _ =
  test
    ("blast searches the claset it is given",
     fn () =>
       let
         val (a, b, c) =
           (mk_var ("a", numSyntax.num), mk_var ("b", numSyntax.num),
            mk_var ("c", numSyntax.num))
         val chain = mk_conj (numSyntax.mk_less (a, b),
                              numSyntax.mk_less (b, c))
         val goal : Abbrev.goal =
           ([], mk_imp (chain, numSyntax.mk_less (a, c)))
         val plain = clasetLib.the_claset ()
         val extended =
           add_intros [("LESS_TRANS", arithmeticTheory.LESS_TRANS)] plain
       in
         blast_solves (tableauLib.CS_BLAST_TAC extended []) goal andalso
         blast_fails (tableauLib.CS_BLAST_TAC plain []) goal andalso
         blast_solves
           (tableauLib.CS_BLAST_TAC plain
              [clasetLib.Intro arithmeticTheory.LESS_TRANS])
           goal
       end)

(* A search keeps the rules it converts for the searches after it.  A part
   of one is made only when a proof is rebuilt, and by then the search that
   converted the rule may have spent its budget. *)
val _ =
  test
    ("a search that spent its budget spoils no rule for a later one",
     fn () =>
       let
         fun later_search units =
           let
             fun predicate name =
               let
                 val constant = name ^ Int.toString units
                 val variable = mk_var (constant, ``:num -> bool``)
               in
                 Definition.new_definition
                   (constant ^ "_def", ``^variable (x:num) <=> T``)
               end
             val premise = predicate "kept_p"
             val conclusion = predicate "kept_q"
             fun at value definition =
               Term.mk_comb
                 (Term.rator (lhs (snd (strip_forall (concl definition)))),
                  value)
             val x = mk_var ("x", ``:num``)
             (* No premise holds [y], so its cell is made afresh. *)
             val statement =
               list_mk_forall
                 ([x, mk_var ("y", ``:num``)],
                  mk_imp (at x premise, at x conclusion))
             val rule =
               Tactical.prove
                 (statement, Rewrite.REWRITE_TAC [premise, conclusion])
             val cs = add_intros [("kept", rule)] (clasetLib.the_claset ())
             val budget =
               searchBudget.create
                 {candidates = SOME units, applications = NONE,
                  normalization = NONE}
             val _ =
               resumable_search
                 (Context.snapshot ()) budget cs 1
                 ([], at ``0n`` conclusion) (fn proof => proof)
             (* The same statement as another theorem. *)
             val cs =
               add_intros [("kept", Thm.CONJUNCT1 (Thm.CONJ rule rule))]
                 (clasetLib.the_claset ())
           in
             blast_solves (tableauLib.CS_BLAST_TAC cs [])
               ([at ``0n`` premise], at ``0n`` conclusion)
           end
       in
         List.all later_search (List.tabulate (24, fn n => 20 * (n + 1)))
       end)

(* Every fixed-depth run reports its depth, branches and inferences to the
   shared meter, so a caller can tell a searched proof from a rewritten
   one without reading blast's own statistics record. *)
val _ =
  test
    ("tableau search charges the shared work meter",
     fn () =>
       let
         val p = mk_var ("work_meter_p", bool)
         val q = mk_var ("work_meter_q", bool)
         val goal : Abbrev.goal =
           ([], mk_imp (mk_imp (p, q), mk_imp (mk_neg q, mk_neg p)))
         val (solved, work) =
           searchWork.measure
             (fn () => blast_solves (tableauLib.BLAST_TAC []) goal)
       in
         solved andalso #tableau_branches work > 0 andalso
         #inferences work > 0
       end)

(* [CARD_SUBSET] is [!s. FINITE s ==> !t. t SUBSET s ==> CARD t <= CARD s],
   Isabelle's [card_mono] with its second parameter bound after the first
   premise.  An introduction rule is read in hhf, so the search reaches the
   atom it proves. *)
val _ =
  test
    ("a supplied introduction rule is used through its nested binder",
     fn () =>
       blast_solves
         (tableauLib.BLAST_TAC [clasetLib.Intro pred_setTheory.CARD_SUBSET])
         ([], ``!A B : 'a set. FINITE B ==> A SUBSET B ==> CARD A <= CARD B``))

(* A safe introduction rule is invertible only as stated: lifted, the rule
   below would apply to every [blast_nested_dd a 1] and leave [EVEN 1].
   Not a corpus entry; the review of 2026-12-20 found it. *)
val blast_nested_dd_def =
  new_definition
    ("blast_nested_dd_def",
     ``blast_nested_dd (x:num) (y:num) <=> x <= x + y``)

val _ =
  test
    ("blast keeps the binder a safe introduction rule states",
     fn () =>
       let
         val rule =
           Tactical.prove
             (``!x:num. x <= x ==> !y. EVEN y ==> blast_nested_dd x y``,
              Rewrite.REWRITE_TAC
                [blast_nested_dd_def, arithmeticTheory.LESS_EQ_ADD])
       in
         blast_solves (tableauLib.BLAST_TAC [clasetLib.SIntro rule])
           ([``!n:num. blast_nested_dd n 1``],
            ``blast_nested_dd (a:num) 1``)
       end)

(* A witness the search never has to fix is any value, but one value: a
   relation applied to two unfixed points, a predicate of an unfixed
   argument, and a function whose argument type only its unfixed
   arguments tell are each read as one term of one type throughout the
   proof. *)
val _ =
  test
    ("blast proves goals whose witnesses the search leaves unfixed",
     fn () =>
       List.all
         (fn goal => blast_solves (tableauLib.BLAST_TAC []) ([], goal))
         [``?(R:'a->'a->bool) (a:'a) (b:'a). R a b ==> R a b``,
          ``?(f:num->bool) (y:num). f y \/ ~f y``,
          ``?(f:'a->'b->bool) x y. f x y \/ ~f x y``,
          ``?(F:(num->bool)->num->bool) g y. F g y \/ ~F g y``,
          ``?(f:num->bool->bool) x b. f x b \/ ~f x b``])

(* A goal's type may be a variable [Type.gen_tyvar] made, as a fact's
   schematic view is; the witnesses the proof leaves unfixed are then of
   that type, with nothing to warn about. *)
val _ =
  let
    val generated = Type.gen_tyvar ()
    fun quietly goal =
      let
        val strict = !Feedback.WARNINGs_as_ERRs
        val _ = Feedback.WARNINGs_as_ERRs := true
        val result =
          blast_solves (tableauLib.BLAST_TAC []) ([], goal)
          handle e => (Feedback.WARNINGs_as_ERRs := strict; raise e)
      in
        Feedback.WARNINGs_as_ERRs := strict;
        result
      end
  in
    test
      ("blast leaves a generated type variable as it is",
       fn () =>
         List.all (quietly o Term.inst [alpha |-> generated])
           [``?(f:'a->bool) y. f y \/ ~f y``,
            ``?(R:'a->'a->bool) a b. R a b ==> R a b``])
  end

(* A supplied rule's binder that the statement never uses, and a type
   variable only a premise's bound variable carries, leave the proof
   nothing to fix them by: each is still given one value. *)
val _ =
  let
    val n = ``n:num``
    val unused_binder =
      Thm.GEN ``y:'a`` arithmeticTheory.ZERO_LESS_EQ
    val premise_type =
      Thm.GEN n
        (Thm.DISCH ``?f:'b->'c. T`` (Thm.SPEC n arithmeticTheory.ZERO_LESS_EQ))
  in
    test
      ("blast uses a rule whose binders and types the proof leaves free",
       fn () =>
         List.all
           (fn rule =>
              blast_solves (tableauLib.BLAST_TAC [clasetLib.Intro rule])
                ([], ``0 <= (k:num)``))
           [unused_binder, premise_type])
  end

(* A supplied rule's hypothesis is discharged by the goal's assumption
   that states it, however differently blast spells the two. *)
val _ =
  let
    val hypothesis = ``(\x:num. (Q:num->bool) x) a``
  in
    test
      ("blast discharges a rule's hypothesis it spells anew",
       fn () =>
         blast_solves
           (tableauLib.BLAST_TAC
              [clasetLib.Intro
                 (Drule.ADD_ASSUM hypothesis arithmeticTheory.ZERO_LESS_EQ)])
           ([hypothesis], ``0 <= (k:num)``))
  end

(* A rule's hypothesis is an assumption of the goal the caller posed,
   as a fact proved in a context from one of its assumptions is in
   Isabelle2025-2, where blast applies it whatever the search has done
   to the branch's premises: here the tableau splits the conjunction. *)
local
  val s = mk_var ("context_rule_s", ``:'a set``)
  val u = mk_var ("context_rule_u", ``:'a set``)
  fun member name = mk_var (name, Type.alpha)
  val (x, y, a, b) =
    (member "context_rule_x", member "context_rule_y",
     member "context_rule_a", member "context_rule_b")
  val both = ``^x IN ^s /\ ^y IN ^s``
  val base =
    GENL [x, y]
      (DISCH both
         (EQ_MP (SYM (Drule.SPECL [s, u, x] IN_UNION))
            (DISJ1 (CONJUNCT1 (ASSUME both)) ``^x IN ^u``)))
  val pair = ``^y IN ^u /\ ^x IN ^u``
  val goal = ([pair, ``^a IN ^s``, ``^b IN ^s``], ``^a IN ^s UNION ^u``)
in
val _ =
  test
    ("BLAST_TAC applies a rule whose hypothesis the posed goal assumes",
     fn () =>
       blast_solves
         (tableauLib.BLAST_TAC [clasetLib.Intro (Drule.ADD_ASSUM pair base)])
         goal)

(* One the goal does not assume holds all the same, as Isabelle2025-2's
   blast applies a fact whatever hyps it carries: the proof keeps it. *)
val _ =
  test
    ("BLAST_TAC applies a rule whose hypothesis the goal does not assume",
     fn () =>
       let
         val (asl, w) = (tl (#1 goal), #2 goal)
         val (residues, validation) =
           tableauLib.BLAST_TAC
             [clasetLib.Intro (Drule.ADD_ASSUM pair base)] (asl, w)
             (Context.snapshot ())
         val theorem = validation []
       in
         List.null residues andalso Term.aconv (concl theorem) w andalso
         tmem pair (hyp theorem) andalso
         List.all (fn h => tmem h (pair :: asl)) (hyp theorem)
       end)
end

(* A cited hypothesis fixes a variable that the goal does not mention.
   Another rule, existential introduction, takes it for a witness.  Keep
   the hypothesis as the theorem has it, also where the search reads it
   as a membership. *)
val _ =
  let
    val _ = new_constant ("fixed_witness_c", ``:num -> num -> bool``)
    val k = mk_var ("fixed_witness_k", numSyntax.num)
    val s = mk_var ("fixed_witness_s", ``:num -> bool``)
    fun proves relation () =
      let
        val goal = ([``5n IN ^s``], ``?y z. ^relation y z``)
        val rule = ASSUME ``!y. y IN ^s ==> ^relation y ^k``
        val (residues, validation) =
          tableauLib.BLAST_TAC [clasetLib.Intro rule] goal
            (Context.snapshot ())
        val theorem = validation []
      in
        List.null residues andalso
        Term.aconv (concl theorem) (#2 goal) andalso
        List.all (fn h => tmem h (#1 goal @ hyp rule)) (hyp theorem)
      end
      handle HOL_ERR _ => false
  in
    test ("BLAST_TAC takes a variable only a hypothesis has for a witness",
          proves ``fixed_witness_c``);
    test ("BLAST_TAC does so where the hypothesis applies a variable to it",
          proves (mk_var ("fixed_witness_m", ``:num -> num -> bool``)))
  end

(* Substitution with k = a has to leave k for the introduction, in
   either order of the equation.  Only the cited hypotheses mention k. *)
val _ =
  let
    val _ = new_constant ("fixed_source", ``:num -> bool``)
    val _ = new_constant ("fixed_target", ``:num -> bool``)
    val target = ASSUME ``fixed_target k``
    fun proves equation goal =
      let
        val source = ASSUME equation
        val rules = [clasetLib.Dest source, clasetLib.Intro target]
        val (left, validate) =
          tableauLib.BLAST_TAC rules goal (Context.snapshot ())
        val th = validate []
        val allowed = #1 goal @ hyp source @ hyp target
      in
        null left andalso Term.aconv (concl th) (#2 goal) andalso
        List.all (fn h => tmem h allowed) (hyp th)
      end
      handle HOL_ERR _ => false
    fun both goal () =
      proves ``!y. fixed_source y ==> (k = y)`` goal andalso
      proves ``!y. fixed_source y ==> (y = k)`` goal
  in
    test ("BLAST_TAC substitutes a cited variable for a goal variable",
          both ([``fixed_source a``], ``fixed_target a``));
    test ("BLAST_TAC substitutes a cited variable for a parameter",
          both ([], ``!a. fixed_source a ==> fixed_target a``))
  end

(* Isabelle's blast proves [using_k] from [p 3] and [q 4] using
   [p 3 /\ q 4 ==> using_k]: the inserted implication is taken apart and
   its premise proved from the assumptions.  The destruction rule the
   call makes of it first needs an assumption [p 3 /\ q 4], which the
   goal does not have. *)
val using_k_def =
  Definition.new_definition ("using_k_def", ``using_k = T``)
val _ =
  tprint "BLAST_TAC proves an implication's premise as using does";
val _ =
  let
    val implication =
      Tactical.prove
        (``(p:num -> bool) 3 /\ (q:num -> bool) 4 ==> using_k``,
         Rewrite.REWRITE_TAC [using_k_def])
  in
    if blast_solves (tableauLib.BLAST_TAC [implication])
         ([``(p:num -> bool) 3``, ``(q:num -> bool) 4``], ``using_k``)
    then OK ()
    else die "failed"
  end

(* An inserted induction theorem applies to every goal it leaves, and the
   search with it goes on at every depth.  The user has not asked for that
   search, so it has a budget. *)
val _ =
  tprint "BLAST_TAC fails with an induction theorem cited in vain";
val _ =
  if autoTestTimeout.apply
       (Time.fromSeconds (if Systeml.ML_SYSNAME = "mosml" then 300 else 60))
       (blast_fails (tableauLib.BLAST_TAC [numTheory.INDUCTION]))
       ([], ``p ==> (q:bool)``)
     handle autoTestTimeout.TIMEOUT _ => false
  then OK ()
  else die "failed"

(* A plain fact's type variables stay open, so the tableau also reads it
   as an introduction rule at any type.  A transitive or symmetric fact
   read so meets the premise it leaves again, and the search has to end
   at its depth all the same, as Isabelle's does. *)
local
  val goal = ([], ``(s:num set) SUBSET t /\ t SUBSET u ==> s SUBSET u``)
  val unprovable = ([], ``p ==> (q:bool)``)
  fun within tactic goal =
    autoTestTimeout.apply (Time.fromSeconds 10) (tactic goal) ()
    handle autoTestTimeout.TIMEOUT _ => false
  fun solves tactic goal () = blast_solves tactic goal
  fun fails tactic goal () = blast_fails tactic goal
in
val _ =
  test
    ("BLAST tactics prove an instance of a transitive polymorphic fact",
     fn () =>
       within (solves (tableauLib.BLAST_TAC [SUBSET_TRANS])) goal andalso
       List.all
         (fn depth =>
            within
              (solves (tableauLib.BLAST_DEPTH_TAC depth [SUBSET_TRANS]))
              goal)
         [4, 8])

val _ =
  List.app
    (fn (name, theorem) =>
       test
         ("BLAST_DEPTH_TAC ends beside the polymorphic fact " ^ name,
          fn () =>
            within (fails (tableauLib.BLAST_DEPTH_TAC 2 [theorem]))
              unprovable))
    [("EQ_SYM", boolTheory.EQ_SYM),
     ("EQ_SYM_EQ", boolTheory.EQ_SYM_EQ),
     ("SUBSET_TRANS", SUBSET_TRANS),
     ("FINITE_SURJ", FINITE_SURJ),
     ("SUBSET_FINITE_I", SUBSET_FINITE_I),
     ("BIJ_SYM_IMP", BIJ_SYM_IMP),
     ("SUBSET_TRANS and EQ_SYM",
      CONJ SUBSET_TRANS boolTheory.EQ_SYM)]
end

(* The polymorphic fact is needed backwards, at a type only the other
   facts mention, so neither its destruction rule nor its instances at
   the goal's types prove the goal.  Isabelle's blast proves a goal of
   this form using the facts.  The others can be rules of the call as
   well. *)
local
  val start_def =
    Definition.new_definition ("typed_use_start_def", ``typed_use_start = T``)
  val stop_def =
    Definition.new_definition ("typed_use_stop_def", ``typed_use_stop = T``)
  val low_def =
    Definition.new_definition
      ("typed_use_low_def", ``typed_use_low = ({} : num set)``)
  val high_def =
    Definition.new_definition
      ("typed_use_high_def", ``typed_use_high = ({} : num set)``)
  fun fact proposition =
    prove
      (proposition,
       Rewrite.REWRITE_TAC
         [stop_def, low_def, high_def, FINITE_EMPTY, EMPTY_SUBSET])
  val others =
    [fact ``typed_use_start ==> FINITE typed_use_high``,
     fact ``typed_use_start ==> typed_use_low SUBSET typed_use_high``,
     fact ``FINITE typed_use_low ==> typed_use_stop``]
in
val _ =
  List.app
    (fn (name, tactic) =>
       test
         (name,
          fn () =>
            autoTestTimeout.apply (Time.fromSeconds 10)
              (fn () =>
                 blast_solves tactic
                   ([], ``typed_use_start ==> typed_use_stop``)) ()
            handle autoTestTimeout.TIMEOUT _ => false))
    [("BLAST_DEPTH_TAC proves a fact's premise at a type of another fact",
      tableauLib.BLAST_DEPTH_TAC 2 (SUBSET_FINITE_I :: others)),
     ("BLAST_TAC proves a fact's premise at a type of a rule",
      tableauLib.BLAST_TAC (SUBSET_FINITE_I :: map clasetLib.Intro others))]
end

(* An implication that does not prove its own conclusion.  The search
   meets it at the goal's type only, where it is inserted, and has to
   give the goal up as it does with the implication as an assumption. *)
val _ =
  List.app
    (fn (name, theorem) =>
       test
         ("BLAST_TAC gives up the conclusion of the implication " ^ name,
          fn () =>
            let
              val types =
                map (fn ty => ty |-> ``:num``)
                  (type_vars_in_term (concl theorem))
              val statement = concl (Drule.SPEC_ALL (INST_TYPE types theorem))
            in
              autoTestTimeout.apply (Time.fromSeconds 10)
                (blast_fails (tableauLib.BLAST_TAC [theorem]))
                ([], snd (dest_imp statement))
              handle autoTestTimeout.TIMEOUT _ => false
            end))
    [("PREIMAGE_SUBSET", PREIMAGE_SUBSET),
     ("disjoint_insert", disjoint_insert),
     ("EQC_MONOTONE", relationTheory.EQC_MONOTONE)]

(* [~P <=> Q] declared [iff] opens a goal [P] by its refutation, and an
   assumption [~P] by the same step.  Where that step gives nothing new,
   the search must not try it again at every depth. *)
val _ =
  let
    val _ =
      app Theory.new_constant
        [("once_step", ``:num -> num -> bool``), ("once_tag", ``:num -> num``),
         ("once_good", ``:num -> bool``), ("once_side", ``:num -> bool``)]
    val still = Definition.new_definition
      ("once_still_def", ``once_still x = !y. ~once_step x y``)
    val bad = Definition.new_definition
      ("once_bad_def", ``once_bad x = ~once_good (once_tag x)``)
    val idle = Definition.new_definition
      ("once_idle_def", ``once_idle x = ~once_side x``)
    val alike = Definition.new_definition
      ("once_alike_def", ``once_alike x y = (once_tag x = once_tag y)``)
    val first = Definition.new_definition
      ("once_first_def", ``once_first x = once_bad x``)
    val path = Definition.new_definition
      ("once_path_def", ``once_path (x : num) = !y z. once_step y z``)
    val fork = Definition.new_definition
      ("once_fork_def", ``once_fork x = (once_side x \/ once_good x)``)
    val either = Definition.new_definition
      ("once_either_def", ``once_either x = (once_side x \/ once_good x)``)
    val rank = Definition.new_definition
      ("once_rank_def", ``once_rank (n : num) x = once_side x``)
    val zero = Definition.new_definition
      ("once_zero_def", ``once_zero x = (x = 0n)``)
    val pair = Definition.new_definition
      ("once_pair_def", ``once_pair x = (once_side x /\ once_good x)``)
    val spread = Definition.new_definition
      ("once_spread_def",
       ``once_spread x = !y. once_step x y \/ once_good y``)
    val link = Definition.new_definition
      ("once_link_def", ``once_link (n : num) (x : num) = T``)
    fun fact term =
      prove (term,
             Tactical.THEN
               (Rewrite.REWRITE_TAC
                  [still, bad, idle, alike, first, path, fork, either,
                   zero, pair, rank, spread, link],
                metisLib.METIS_TAC []))
    (* The rules of [iff] declarations beside those of the context. *)
    fun iff terms =
      let
        fun rules term =
          clasetLib.iff_rules ("once" ^ Parse.term_to_string term)
            (fact term)
      in
        List.foldl
          (fn ((spec, named), claset) => clasetLib.add_rule spec named claset)
          (clasetLib.the_claset ()) (List.concat (map rules terms))
      end
    val moves = iff [``!x. ~once_still x <=> ?y. once_step x y``]
    val sided =
      iff [``!x. once_side x ==> (~once_bad x <=> once_good (once_tag x))``]
    val linked =
      iff [``!x y. once_alike x y ==>
                   (~once_bad x <=> once_good (once_tag y))``]
    val both =
      iff [``!x. ~once_idle x <=> once_side x``,
           ``!x. ~once_bad x <=> once_good (once_tag x)``]
    val at_zero = iff [``~once_idle 0 <=> once_side 0``]
    fun ends attempt goal =
      autoTestTimeout.apply
        (Time.fromSeconds (if Systeml.ML_SYSNAME = "mosml" then 120 else 10))
        attempt goal
      handle autoTestTimeout.TIMEOUT _ => false
  in
    List.app
      (fn (name, cs, goal) =>
         test ("BLAST_TAC gives up a goal opened by " ^ name,
               fn () =>
                 ends (blast_fails (tableauLib.CS_BLAST_TAC cs [])) goal))
      [("an [iff] fact with an existential", moves,
        ([], ``?y. !x. once_still x \/ once_step x y``)),
       ("an [iff] fact with a side condition", sided,
        ([``~once_good (once_tag a)``], ``once_bad a``)),
       ("an [iff] fact with an unknown in its condition", linked,
        ([``once_alike a b``, ``once_alike b a``, ``once_alike b c``,
          ``~once_good (once_tag c)``], ``once_bad a``)),
       ("two [iff] facts with an unknown between them", both,
        ([``~once_side a``, ``~once_good (once_tag b)``],
         ``?x. once_idle x /\ once_bad x``))];
    List.app
      (fn (name, cs, goal) =>
         test ("BLAST_TAC proves a goal opened by " ^ name,
               fn () =>
                 ends (blast_solves (tableauLib.CS_BLAST_TAC cs [])) goal))
      [("an [iff] fact with an existential", moves,
        ([``!y. ~once_step a y``], ``once_still a``)),
       ("an [iff] fact with a side condition", sided,
        ([``~once_good (once_tag a)``, ``once_side a``], ``once_bad a``)),
       ("an [iff] fact with an unknown in its condition", linked,
        ([``once_alike a c``, ``once_alike a b``,
          ``~once_good (once_tag b)``], ``once_bad a``)),
       ("two [iff] facts with an unknown between them", both,
        ([``~once_side a``, ``~once_good (once_tag a)``],
         ``?x. once_idle x /\ once_bad x``))];
    (* The fact binds the goal's unknown to 0, which leads nowhere: that
       must be undone, for the value from the assumptions. *)
    test
      ("BLAST_DEPTH_TAC leaves the value that an [iff] fact gave an unknown",
       fn () =>
         List.all
           (fn depth =>
              ends
                (blast_solves (tableauLib.CS_BLAST_DEPTH_TAC at_zero depth))
                ([``!x. once_good x ==> once_idle x``, ``once_good a``],
                 ``?x. once_idle x``))
           [2, 3, 4]);
    (* A formula opened for nothing must not take the depth that the
       others need, whether it is opened before them, to a formula that
       is instantiated again and again, or to another one like itself. *)
    List.app
      (fn (name, opening, idles) =>
         test
           ("BLAST_DEPTH_TAC reaches a proof past " ^ name,
            fn () =>
              List.all
                (fn depth =>
                   blast_solves
                     (tableauLib.BLAST_DEPTH_TAC depth
                        (map (clasetLib.Dest o fact)
                           [opening, ``!x. once_first x ==> once_bad x``,
                            ``!x. once_bad x ==> ~once_good (once_tag x)``]))
                     (``once_first 0`` :: idles, ``~once_good (once_tag 0)``))
                [2, 3, 4]))
      [("formulas opened for nothing", ``!x. once_idle x ==> ~once_side x``,
        [``once_idle 1``, ``once_idle 2``, ``once_idle 3``, ``once_idle 4``,
         ``once_idle 5``]),
       ("a universal formula that is not needed",
        ``!x. once_still x ==> !y. ~once_step x y``,
        [``once_still 1``, ``once_still 2``, ``once_still 3``,
         ``once_still 4``, ``once_still 5``])];
    (* A formula opened for nothing that splits the branch, or rewrites
       it, must still be undone. *)
    List.app
      (fn (name, openings) =>
         test
           ("BLAST_DEPTH_TAC reaches a proof past formulas that split " ^ name,
            fn () =>
              List.all
                (fn (count, depth) =>
                   ends
                     (blast_solves
                        (tableauLib.BLAST_DEPTH_TAC depth
                           (openings @
                            map (clasetLib.Dest o fact)
                              [``!x. once_first x ==> once_bad x``,
                               ``!x. once_bad x ==>
                                     ~once_good (once_tag x)``])))
                     (``once_first 0`` ::
                      List.tabulate
                        (count, fn n =>
                           Term.mk_comb
                             (``once_fork``, numSyntax.term_of_int (n + 1))),
                      ``~once_good (once_tag 0)``))
                [(5, 4), (10, 4), (18, 2), (18, 3), (18, 4)]))
      [("at once",
        [clasetLib.Dest
           (fact ``!x. once_fork x ==> once_side x \/ once_good x``)]),
       ("below an existential",
        [clasetLib.Dest
           (fact ``!x. once_fork x ==> ?y. once_side y \/ once_good y``)]),
       ("by another safe rule",
        clasetLib.Dest (fact ``!x. once_fork x ==> once_either x``) ::
        reversible_dest either)];
    (* Each step gives three formulas for one, which must not all be opened
       before the chain that is needed. *)
    List.app
      (fn steps =>
         test
           ("BLAST_DEPTH_TAC follows a chain of " ^ Int.toString steps ^
            " beside formulas that multiply",
            fn () =>
              let
                fun ranked n =
                  Term.mk_comb (``once_rank``, numSyntax.term_of_int n)
                fun link n =
                  boolSyntax.mk_forall
                    (``x : num``,
                     boolSyntax.mk_imp
                       (Term.mk_comb (ranked n, ``x : num``),
                        Term.mk_comb (ranked (n + 1), ``x : num``)))
              in
                ends
                  (blast_solves
                     (tableauLib.BLAST_DEPTH_TAC 8
                        (map (clasetLib.Dest o fact)
                           (``!x. once_path x ==>
                                  once_path (x + 1) /\ once_path (x + 2) /\
                                  once_path (x + 3)`` ::
                            List.tabulate (steps, link)))))
                  ([Term.mk_comb (ranked 0, ``0n``), ``once_path 0``],
                   Term.mk_comb (ranked steps, ``0n``))
              end))
      [5, 7];
    test
      ("BLAST_TAC undoes an equation that takes a variable from a rule",
       fn () =>
         List.all
           (fn assumptions =>
              ends
                (blast_solves
                   (tableauLib.BLAST_TAC
                      [clasetLib.Dest (fact ``!x. once_zero x ==> (x = 0)``),
                       clasetLib.Dest
                         (Drule.UNDISCH
                            (fact ``once_side v ==>
                                    once_good v ==> once_pair v``))]))
                (assumptions, ``once_pair v``))
           [[``once_side v``, ``once_good v``, ``once_zero v``],
            [``once_zero v``, ``once_good v``, ``once_side v``]]);
    (* What an opened formula adds is looked at before the search decides
       what to charge for it. *)
    List.app
      (fn (name, depth, facts, assumptions) =>
         test
           ("BLAST_DEPTH_TAC soon gives up beside " ^ name,
            fn () =>
              ends
                (blast_fails (tableauLib.BLAST_DEPTH_TAC depth facts))
                (assumptions, ``once_bad 0``)))
      [("universal formulas that split", 8,
        [clasetLib.Dest
           (fact ``!x. once_spread x ==> !y. once_step x y \/ once_good y``)],
        List.tabulate
          (30, fn n =>
             Term.mk_comb (``once_spread``, numSyntax.term_of_int (n + 1)))),
       ("a formula with many safe steps to come", 16,
        clasetLib.Dest (fact ``!x. once_first x ==> once_link 0 x``) ::
        List.concat
          (List.tabulate
             (16, fn n =>
                let
                  val linked = Term.mk_comb
                    (``once_link``, numSyntax.term_of_int n)
                  val next = Term.mk_comb
                    (``once_link``, numSyntax.term_of_int (n + 1))
                in
                  List.concat (map (reversible_dest o fact)
                    [``!x. ^linked x <=> ^next x``,
                     ``!x. ^linked x <=> ^next (once_tag x)``,
                     ``!x. ^linked x <=> ^next (x + 1)``])
                end)),
        [``once_first 0``])];
    List.app
      (fn (steps, goal) =>
         test
           ("BLAST_TAC proves a goal beside an endless chain in " ^ steps,
            fn () =>
              ends
                (blast_solves
                   (tableauLib.BLAST_TAC
                      [clasetLib.Dest
                         (fact ``!x. once_path x ==>
                                     ?y. once_step x y /\ once_path y``)]))
                ([``once_path 0``], goal)))
      [("one step", ``?x. once_step 0 x``),
       ("two steps", ``?x y. once_step 0 x /\ once_step x y``)];
    (* The generator is an assumption, not a supplied rule. Its second
       use needs the first witness. Replay must keep its original spelling,
       including the uncontracted existential. *)
    let
      val path = [``!x. once_path x ==> ?y. once_step x y``,
                  ``once_path 0``, ``!x y. once_step x y ==> once_path y``]
      fun check (asl, w) =
        let val th = test_tac_proof ((asl, w), tableauLib.BLAST_TAC [])
        in HOLset.equal (hypset th, HOLset.addList (empty_tmset, asl)) end
      fun blocked goal ctxt =
        searchBudget.with_at_most (valOf (clasetLib.reading_budget ctxt))
          searchBudget.Candidate 0 (tableauLib.BLAST_TAC [] goal) ctxt
      val retry = clasetLib.closing_retry {own_budget = NONE}
        Tactical.ALL_TAC (fn _ => SOME blocked)
      val direct = ``?x y z. once_step x y /\ once_step y z``
    in
      test ("a guarded generator respects an enclosing reading's budget",
            fn () => length (#1 (test_valid retry (path, direct))) = 1);
      List.app
        (fn (label, asl, w) =>
           test ("BLAST_TAC reuses a guarded generator " ^ label,
                 fn () => ends check (asl, w) andalso ends check (rev asl, w)))
        [("directly", path, direct),
         ("through a consequence",
          path @ [``!x y. once_path x /\ once_step x y ==> once_link x y``],
          ``?x y z. once_link x y /\ once_link y z``)]
    end;
    (* A step that the rest of the proof does not use is left out of the
       proof, and only such a step. *)
    List.app
      (fn (name, facts, assumptions, conclusion, needed) =>
         test
           ("BLAST_TAC's proof assumes no more than it needs beside " ^ name,
            fn () =>
              case total
                     (test_valid
                        (tableauLib.BLAST_TAC
                           (map (clasetLib.Dest o fact)
                              (``!x. once_pair x ==> once_side x`` ::
                               ``!x. once_bad x ==>
                                     ~once_good (once_tag x)`` :: facts))))
                     (assumptions, conclusion) of
                  SOME ([], validation) =>
                    HOLset.equal
                      (hypset (validation []),
                       HOLset.addList (empty_tmset, needed))
                | _ => false))
      [("formulas opened for nothing", [``!x. once_first x ==> once_bad x``],
        [``once_first 0``, ``once_pair 1``, ``once_pair 2``],
        ``~once_good (once_tag 0)``, [``once_first 0``]),
       ("an unknown that is bound", [],
        [``!x. once_first x ==> once_bad x``, ``once_first 0``,
         ``once_pair 1``],
        ``?x. ~once_good (once_tag x)``,
        [``!x. once_first x ==> once_bad x``, ``once_first 0``]),
       ("a formula that splits the goal",
        [``!x. once_fork x ==> once_side x \/ once_good x``],
        [``once_fork 0``, ``~once_side 0``, ``once_pair 1``],
        ``once_good 0``, [``once_fork 0``, ``~once_side 0``])];
    (* The step on an assumption that is a rule's hypothesis in another
       spelling adds nothing to use, but the hypothesis is still the
       assumption. *)
    test
      ("BLAST_TAC finds a rule's hypothesis in an assumption it takes apart",
       fn () =>
         can
           (test_valid
              (tableauLib.BLAST_TAC
                 [clasetLib.Dest
                    (Drule.UNDISCH
                       (fact ``(?x. once_pair x) ==>
                               !x. once_first x ==> once_bad x``))]))
           ([``?y. once_pair y``, ``once_first 0``], ``once_bad 0``))
  end

(* The implication is needed at a type that the goal shows only inside
   the type of an equation, or that only another fact has. *)
val _ =
  let
    val sole = Definition.new_definition
      ("typed_sole_def", ``typed_sole (x:'a) = (!y:'a. y = x)``)
    val lone = Definition.new_definition
      ("typed_lone_def", ``typed_lone (x:'a) = typed_sole x``)
    val ending = Definition.new_definition ("typed_end_def", ``typed_end = T``)
    val tag = Definition.new_definition
      ("typed_tag_def", ``typed_tag (x:'a) = 0n``)
    val zero = Definition.new_definition
      ("typed_zero_def", ``typed_zero n = (n = 0n)``)
    fun proved term =
      prove
        (term,
         Tactical.THEN
           (Rewrite.REWRITE_TAC
              [lone, sole, ending, tag, zero, boolTheory.FUN_EQ_THM],
            metisLib.METIS_TAC [oneTheory.one]))
    val equal =
      proved ``!x y:'a. typed_sole x /\ typed_sole y ==> (x = y)``
    val ends = proved ``!x:'a. typed_sole x ==> typed_end``
    val units = clasetLib.Intro (proved ``!x:one. typed_sole x``)
    val unit = clasetLib.Intro (proved ``typed_sole ()``)
    val cited = proved ``!x:'a. typed_lone x ==> typed_sole x``
    val leads = clasetLib.Intro cited
    val back = proved ``!x:'a. typed_sole x ==> typed_lone x``
    val tagged = clasetLib.Intro (proved ``!x:one. typed_zero (typed_tag x)``)
    val valued =
      clasetLib.Intro (proved ``!x:one. typed_lone x ==> (typed_tag x = 0n)``)
    val functions = clasetLib.Intro (proved ``!f:'b -> one. typed_lone f``)
  in
    List.app
      (fn (name, facts, goal) =>
         test
           ("BLAST_DEPTH_TAC uses an implication at the type of " ^ name,
            fn () =>
              autoTestTimeout.apply (Time.fromSeconds 10)
                (fn () =>
                  blast_solves (tableauLib.BLAST_DEPTH_TAC 5 facts) goal) ()
              handle autoTestTimeout.TIMEOUT _ => false))
      [("a pair's component", [equal, units],
        ([], ``((a:one), 3n) = (b, 3n)``)),
       ("a function's values", [equal, units],
        ([], ``(f:num -> one) = g``)),
       ("a rule", [ends, units], ([], ``typed_end``)),
       ("a rule about a constant", [ends, unit], ([], ``typed_end``)),
       ("a rule for another implication", [ends, cited, functions],
        ([], ``typed_end``)),
       ("a rule that another leads to", [ends, leads, functions],
        ([], ``typed_end``)),
       ("a value found for an unknown", [back, valued, tagged, units],
        ([], ``?n. typed_zero n /\ (n = 0n)``)),
       ("an assumption that a rule leads to", [ends, leads],
        ([``typed_lone (s:num list)``], ``typed_end``))]
  end

(* A safe rule takes the assumption it opens from the branch, so [a = b] is
   used before [first_p a] is opened, wherever the two stand. Give the
   converse by contraposition: a direct introduction for the fact that
   the safe step took would hide losing it from the branch. *)
val _ = Theory.new_constant ("first_p", ``:num -> bool``)
val first_q_def = new_definition ("first_q_def", ``first_q x <=> first_p x``)
fun contra th = Drule.GEN_ALL (Drule.CONTRAPOS (Drule.SPEC_ALL th))
val first_rules =
  let val (pq, qp) = directions (Conv.GSYM first_q_def)
  in [clasetLib.SDest pq, clasetLib.Intro (contra qp)] end

val _ =
  test
    ("BLAST_TAC substitutes with an equation before a safe rule takes a fact",
     fn () =>
       let
         val asms = [``first_p a``, ``(a:num) = b``, ``~first_p b``]
         fun solves asms =
           blast_solves (tableauLib.BLAST_TAC first_rules)
             (asms, ``F``)
       in
         solves asms andalso solves (List.rev asms)
       end)

val _ =
  test
    ("BLAST_TAC uses a definition without expanding its shared arguments",
     fn () =>
       let
         val _ = Theory.new_constant ("join_arg", ``:num -> num -> num``)
         fun var i = Term.mk_var ("a" ^ Int.toString i, ``:num``)
         fun rhs i =
           Term.list_mk_comb (``join_arg``, [var (i + 1), var (i + 1)])
         val defs = List.tabulate (28, fn i => mk_eq (var i, rhs i))
         val asms = defs @ [``first_p a0``]
         val target = ``first_p (join_arg a1 a1)``
         fun close goal = blast_solves (tableauLib.BLAST_TAC []) goal
       in
         autoTestTimeout.preempt (Time.fromSeconds 5)
           (fn () => close (asms, target) andalso
                     close (asms @ [mk_neg target], ``F``)) ()
         handle autoTestTimeout.TIMEOUT _ => false
       end)

val _ =
  test
    ("BLAST_TAC transports a literal with a projection and an eta redex",
     fn () =>
       let
         val _ = Theory.new_constant ("pair_test",
           ``:num # num -> num -> (num -> num) -> bool``)
       in
         blast_solves (tableauLib.BLAST_TAC [])
           ([``(x:num # num) = (y,z)``, ``z = (f:num -> num) t``,
             ``pair_test x (FST x) (\u. f u)``],
            ``pair_test (y,z) (FST (x:num # num)) (\u. f u)``)
       end)

(* The equation comes out of another formula only after the safe rule has
   taken [first_p a], in the one order or in the other. *)
val _ = Theory.new_constant ("first_e", ``:num -> bool``)
val first_u_def =
  new_definition ("first_u_def", ``first_u (x:num) y <=> (x = y)``)

val _ =
  List.app
    (fn (name, asms) =>
       test
         ("BLAST_TAC substitutes in an assumption that a safe rule took, " ^
          name,
          fn () =>
            let
              val rules = first_rules @ reversible_dest first_u_def
              fun solves asms =
                blast_solves (tableauLib.BLAST_TAC rules)
                  (asms, ``first_p b``)
            in
              solves asms andalso solves (List.rev asms)
            end))
    [("the equation in a conjunction",
      [``(a:num = b) /\ first_e a``, ``first_p a``]),
     ("two equations", [``c = (b:num)``, ``(a:num) = c``, ``first_p a``]),
     ("the equation after an implication",
      [``first_e a ==> (a:num = b)``, ``first_e a``, ``first_p a``]),
     ("the equation in a disjunction",
      [``(a:num = b) \/ (b = a)``, ``first_p a``]),
     ("the equation from a rule", [``first_u a b``, ``first_p a``])]

(* A safe rule that gives back the assumption it opens doesn't open it
   again.  The assumption stays for unsafe rules and to close a branch. *)
val _ = Theory.new_constant ("again_t", ``:num -> bool``)
val again_s_def =
  new_definition ("again_s_def", ``again_s x (y:num) <=> again_t x``)
(* Either alternative with [again_r] entails [again_s x y] too. *)
val again_r_def =
  new_definition ("again_r_def",
                  ``again_r (x:num) y <=> (x = y) /\ (!z. again_t z)``)
val again_back =
  Tactical.prove
    (``!x y. again_s x y ==> again_s x y \/ again_r y y``,
     Tactical.REPEAT Tactic.STRIP_TAC THEN Rewrite.ASM_REWRITE_TAC [])
val (again_on, again_from_t) = directions again_s_def
val again_from_r = clasetLib.Intro (Tactical.prove
  (``!x y z. again_r z z ==> again_s x y``,
   Rewrite.REWRITE_TAC [again_r_def, again_s_def] THEN PROVE_TAC []))

val _ =
  List.app
    (fn (name, asms, conclusion) =>
       test
         ("BLAST_TAC ends a safe rule that gives its fact back, " ^ name,
          fn () =>
            let
              val rules =
                [clasetLib.SDest again_back, clasetLib.Dest again_on,
                 again_from_r]
            in
              autoTestTimeout.apply (Time.fromSeconds 10)
                (blast_solves (tableauLib.BLAST_TAC rules)) (asms, conclusion)
              handle autoTestTimeout.TIMEOUT _ => false
            end))
    [("and opens the next fact", [``p /\ q``, ``again_s c c``], ``q:bool``),
     ("and tries unsafe rules on it",
      [``~again_r c c``, ``again_s c c``], ``again_t c``),
     ("and closes with it",
      [``~again_r c c``, ``!x. ~again_s x x``, ``again_s c c``], ``F``)]

val _ =
  test
    ("BLAST_TAC tries the next safe rule on a fact that others give back",
     fn () =>
       let
         val back_too =
           Tactical.prove
             (``!x y. again_s x y ==> again_s x y \/ again_r x x``,
              Tactical.REPEAT Tactic.STRIP_TAC THEN
              Rewrite.ASM_REWRITE_TAC [])
       in
         List.all
           (fn rules =>
              autoTestTimeout.apply (Time.fromSeconds 10)
                (blast_solves
                   (tableauLib.BLAST_TAC
                      (again_from_r :: clasetLib.Intro again_from_t ::
                       List.map clasetLib.SDest rules)))
                ([``~again_r c c``, ``again_s c c``], ``again_t c``)
              handle autoTestTimeout.TIMEOUT _ => false)
           [[again_back, again_on], [again_on, again_back],
            [again_on, back_too, again_back]]
       end)

(* A safe rule takes the assumption it opens from the branch, but what it
   asks for beside may need that assumption: the rule below meets both its
   premises with [twice_s a a].  The arguments matter to matching, not to
   the proposition: the second premise is implied by the first, and the
   result recovers it. *)
val _ = Theory.new_constant ("twice_p", ``:num -> bool``)
val twice_q_def =
  new_definition ("twice_q_def", ``twice_q (z:num) <=> ?x. twice_p x``)
val twice_s_def =
  new_definition ("twice_s_def", ``twice_s (x:num) (y:num) <=> twice_q x``)

val _ =
  test
    ("BLAST_TAC meets a safe rule's second premise with the same assumption",
     fn () =>
       let
         val unsafe =
           Tactical.prove
             (``!x. twice_p x ==> twice_s x x``,
              Rewrite.REWRITE_TAC [twice_s_def, twice_q_def] THEN
              PROVE_TAC [])
         fun rule tm = Tactical.prove
           (tm, Rewrite.REWRITE_TAC [twice_s_def, twice_q_def])
         val safe = rule ``!x y z. twice_s x y ==> twice_s y z ==> twice_q z``
         val side = rule ``!x y z. twice_s x y ==> twice_s y z``
         val back = rule ``!x y z. twice_q z ==> twice_s x y``
       in
         blast_solves
           (tableauLib.BLAST_TAC
              [clasetLib.Dest unsafe, clasetLib.SDest safe,
               clasetLib.Intro side, clasetLib.Intro back])
           ([``twice_p a``], ``twice_q a``)
       end)

(* Here the assumption is needed on the way to the premise that the rule
   asks for, and on the branch the rule goes on with. *)
val _ = Theory.new_constant ("beside_g", ``:num -> bool``)
val beside_h_def =
  new_definition ("beside_h_def", ``beside_h x <=> beside_g x``)

val _ =
  List.app
    (fn (name, asms) =>
       test
         ("BLAST_TAC uses an assumption that a safe rule took, " ^ name,
          fn () =>
            let
              val rule =
                Tactical.prove
                  (``!x. beside_h x ==> beside_g x ==> beside_g x``,
                   Tactical.REPEAT Tactic.STRIP_TAC THEN
                   Rewrite.ASM_REWRITE_TAC [])
              val (hg, gh) = directions beside_h_def
            in
              blast_solves
                (tableauLib.BLAST_TAC
                   [clasetLib.SDest rule, clasetLib.Intro (contra gh),
                    clasetLib.Dest hg])
                (asms, ``F``)
            end))
    [("for what the rule asks",
      [``beside_h a ==> beside_g a``, ``~beside_g a``, ``beside_h a``]),
     ("after the rule",
      [``~beside_g a``, ``beside_h b ==> beside_g a``, ``beside_h a``,
       ``beside_h b``])]

(* From [turn_s c c] and the rules the goal follows for [c].  Only with
   the goal's own assumptions taken last first, and what comes from them as
   it comes, is that within the depth: the other formulas, opened before,
   leave too little of it. *)
val turn_p_def = new_definition ("turn_p_def", ``turn_p (x:num) <=> T``)
val turn_q_def = new_definition ("turn_q_def", ``turn_q (x:num) <=> T``)
val turn_r_def =
  new_definition ("turn_r_def", ``turn_r (x:num) (y:num) <=> T``)
val _ = Theory.new_constant ("turn_a", ``:num -> bool``)
val _ = Theory.new_constant ("turn_s", ``:num -> num -> bool``)

val _ =
  test
    ("BLAST_DEPTH_TAC takes the goal's own assumptions last first",
     fn () =>
       let
         fun rule goal =
           clasetLib.Dest
             (Tactical.prove
               (goal, Rewrite.REWRITE_TAC [turn_p_def, turn_q_def]))
         val rules =
           map rule
             [``!x y. turn_s x y ==> turn_q y \/ turn_q y``,
              ``!x y. turn_r x y ==> turn_s y y ==> turn_p x``]
         val asms =
           [``!x. turn_q x ==> turn_r x x``,
            ``!x y. turn_p x ==> turn_a y ==> turn_r y y``, ``turn_s c c``,
            ``?y. turn_s 0 y /\ turn_p y``, ``turn_a c``]
       in
         blast_solves (tableauLib.BLAST_DEPTH_TAC 3 rules)
           (asms, ``?x. turn_r x x /\ turn_p x``)
       end)
