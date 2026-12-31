structure blastReconstruct :> blastReconstruct =
struct

open Abbrev HolKernel boolSyntax

type proof = blastSearch.proof

fun failure function message =
  raise mk_HOL_ERR "blastReconstruct" function message

(* A stored rule as the replay states it: its canonical form spelt as the
   search spelt it (blastRule's conversion crosses the premises and the
   conclusion with the rule's own variables as holes) with its outer
   variables free, so that one instantiation states a step, those
   variables, and the binder and antecedent counts of the premises a step
   turns into subgoals.  A hypothesis is spelt as the goal's assumptions
   are, which is where the step discharges it. *)
type statement =
  {theorem : thm,
   outer : term list,
   prefixes : clasetReplay.exact_prefix_descriptor list}

fun spine_conv conversion tm =
  if is_imp_only tm then
    Conv.THENC
      (Conv.LAND_CONV conversion, Conv.RAND_CONV (spine_conv conversion)) tm
  else conversion tm

fun spell_hypothesis (hypothesis, theorem) =
  let
    val equality = blastRule.crossed_conv hypothesis
    val spelt = rhs (concl equality)
  in
    if aconv spelt hypothesis then theorem
    else Drule.PROVE_HYP (EQ_MP (SYM equality) (ASSUME spelt)) theorem
  end

fun compute_statement is_elim theorem =
  let
    val kind = if is_elim then clasetRules.Elim else clasetRules.Intro
    val canonical = clasetRules.canonical_rule_of kind theorem
    val (bound, _) = strip_forall (concl canonical)
    (* A binder may share its name with a variable the hypotheses have
       free; the instantiation that states a step must reach the binder
       alone. *)
    val outer =
      if null (hyp canonical) then bound
      else clasetRules.fresh_forall_vars canonical bound
    fun hole variable = tmem variable outer
    val spelt =
      Conv.CONV_RULE
        (spine_conv (Conv.QCONV (blastRule.crossed_conv_with hole)))
        (Drule.SPECL outer canonical)
    val spelt = List.foldl spell_hypothesis spelt (hyp spelt)
    val (premises, _) = strip_imp_only (concl spelt)
    val minors = if is_elim then tl premises else premises
  in
    {theorem = spelt, outer = outer,
     prefixes = map clasetReplay.exact_prefix_descriptor minors}
  end

(* The statement is a function of the rule's statement, met again by
   every search that applies the rule, so a hypothesis-free one is kept. *)
fun bool_compare (false, true) = LESS
  | bool_compare (true, false) = GREATER
  | bool_compare _ = EQUAL

val statement_memo :
  unit -> (bool * term, statement) Redblackmap.dict ref =
  memoUtil.per_thread (fn () =>
    ref (Redblackmap.mkDict
           (Portable.pair_compare (bool_compare, Term.compare))))

fun remembered_statement is_elim theorem =
  if not (null (hyp theorem)) then compute_statement is_elim theorem
  else
    let val key = (is_elim, concl theorem)
    in
      case Redblackmap.peek (!(statement_memo ()), key) of
          SOME statement => statement
        | NONE =>
            let val statement = compute_statement is_elim theorem
            in
              statement_memo () :=
                Redblackmap.insert (!(statement_memo ()), key, statement);
              statement
            end
    end

(* A reconstruction applies a few rules many times, each as the same
   theorem, which is found again without comparing statements. *)
val recent_statement =
  memoUtil.per_thread_function (fn () =>
    memoUtil.bounded_memo 16
      (fn (is_elim, theorem) => fn (is_elim', theorem') =>
         is_elim = is_elim' andalso Portable.pointer_eq (theorem, theorem'))
      (fn (is_elim, theorem) => remembered_statement is_elim theorem))

fun statement_of is_elim theorem = recent_statement (is_elim, theorem)

(* The rule instantiated where the search applied it.  An elimination's
   conclusion stands for the branch's goal in the tableau, which is the
   conclusion of the goal the step replays on.  The canonical forms of a
   rule, of its rotations and of its duplicate bind the same variables in
   the same order, and so do statements equal up to bound names, which
   share a memo entry; so the statement's variables meet the search's
   cells by position. *)
fun instantiate unassigned translation conclusion_target
      ({theorem = stated, outer, prefixes} : statement)
      ({outer = cell_outer, cells, conclusion} : blastRule.instance) =
  let
    val {terms, types} = Portable.HOLSusp.force cells
    (* A variable only a rule's hypothesis fixes is a free variable,
       not a parameter.  Both have names private to the search. *)
    val atoms = {skolem = translation, fvar = translation}
    fun is_conclusion variable =
      case conclusion of
          SOME target => aconv variable target
        | NONE => false
    val pairs = ListPair.zipEq (outer, ListPair.zipEq (cell_outer, terms))
    val values =
      List.mapPartial
        (fn (variable, (cell_variable, cell)) =>
           if is_conclusion cell_variable then NONE
           else SOME (type_of variable, cell))
        pairs
    val () =
      blastRule.inferUnassigned unassigned atoms
        {types = types, values = values}
    (* A rule stated at the goal's own type variable is instantiated at
       it, and the kernel rebuilds a theorem even for that. *)
    val type_substitution =
      List.filter (fn {redex, residue} => redex <> residue)
        (List.map (fn (ty, cell) => ty |-> blastRule.holType unassigned cell)
           types)
    val typed = INST_TYPE type_substitution stated
    val translate = blastRule.holTerm unassigned atoms
    fun value (variable, (cell_variable, cell)) =
      if is_conclusion cell_variable then conclusion_target
      else translate (type_of (Term.inst type_substitution variable)) cell
  in
    (INST
       (map
          (fn pair as (variable, _) =>
             Term.inst type_substitution variable |-> value pair)
          pairs)
       typed,
     prefixes)
  end

fun forall_type tm =
  case total dest_forall tm of
      SOME (bound, _) => type_of bound
    | NONE =>
        (case clasetReplay.eta_forall_predicate tm of
             SOME (bound, _) => type_of bound
           | NONE => failure "forall_type" "the goal is no universal")

fun skolem_name (blastTerm.Skolem (name, _, _)) = name
  | skolem_name _ = failure "skolem_name" "a binder is not a Skolem"

fun single_child [child] = child
  | single_child _ =
      failure "single_child" "a move-back step changed the goal count"

(* Whether [theorem], the proof of the only child of an elimination on
   [goal], uses none of the [added] assumptions that the child has in front
   of the goal's: then it proves the goal without the step. *)
fun needless (_, conclusion) added (assumptions, child_conclusion) theorem =
  aconv conclusion child_conclusion andalso
  not (List.exists (fn assumption => tmem assumption (hyp theorem))
         (List.take (assumptions, added)))

(* Definitions followed by a literal close can expand a shared value
   into a very large tree. Follow the recorded positions on the original
   terms. If substituting just the outer definitions already identifies
   the two literals, their dependencies can stay as parameters. *)
fun compact ctxt (asl, w) script =
  let
    open blastSearch
    val origin = ("blastReconstruct", "compact")
    fun get asl i = clasetNorm.nth1 origin asl i
    exception Miss
    fun ends (HypSubst _ :: rest) = ends rest
      | ends [CloseAssume _] = true
      | ends [CloseContradiction _] = true
      | ends _ = false
    (* SUBST_ALL_TAC leaves ignored assumptions alone. An assumption
       head can also be supplied by one of the definitions. *)
    val ignored = Portable.HOLSusp.delay (fn () => Tactic.get_ignores_of ctxt)
    fun check_head tm =
      let val head = #1 (strip_comb tm)
      in
        if not (is_const head) then ()
        else
          let val {Thy, Name, ...} = Term.dest_thy_const head
          in
            if HOLset.member (Portable.HOLSusp.force ignored,
                              {Thy = Thy, Name = Name})
            then raise Miss else ()
          end
      end
    fun close defs p q =
      let
        val free = Term.FVL [p, q] Term.empty_varset
        val relevant = List.filter (fn (v, _) => HOLset.member (free, v)) defs
        fun value (_, th) = lhs (concl th)
        val used = Term.FVL (map value relevant) Term.empty_varset
        val outer = List.filter
          (fn (v, _) => not (HOLset.member (used, v))) relevant
        val theta = map (fn entry => #1 entry |-> value entry) outer
        val template = mk_eq (p, q)
        (* SUBST returns its input if the instantiation does not match. *)
        val bridge =
          SUBST (map (op |->) outer) template (REFL (subst theta p))
      in
        if aconv (concl bridge) template then EQ_MP bridge (ASSUME p)
        else raise Miss
      end
    fun walk asl seen used defs
          (HypSubst {equality, changed, side} :: rest) =
          let
            val eq = get asl equality
            val back =
              case side of
                  clasetStep.EliminateLeft => SYM (ASSUME eq)
                | clasetStep.EliminateRight => ASSUME eq
            val (t, v) = dest_eq (concl back)
            val _ = check_head t
            val used = Term.FVL [t] used
            (* Earlier expansions cannot change this variable or
               introduce it into its value. *)
            val _ =
              if is_var v andalso not (clasetMeta.is_meta v orelse is_abs t
                  orelse HOLset.member (seen, v)
                  orelse HOLset.member (used, v))
              then () else raise Miss
            val others = clasetNorm.delete_nth origin asl equality
          in
            walk (clasetReplay.blast_reorder changed others)
              (HOLset.add (seen, v)) used ((v, back) :: defs) rest
          end
      | walk asl _ _ defs [CloseAssume {assumption}] =
          close defs (get asl assumption) w
      | walk asl _ _ defs [CloseContradiction {negative, positive}] =
          let val n = get asl negative
              val p = close defs (get asl positive) (dest_neg n)
          in Drule.CONTR w (MP (NOT_ELIM (ASSUME n)) p) end
      | walk _ _ _ _ _ = raise Miss
  in
    (case script of
         HypSubst _ :: HypSubst _ :: rest =>
           if ends rest then
             (List.app check_head asl;
              SOME (walk asl Term.empty_varset Term.empty_varset [] script))
           else NONE
       | _ => NONE)
    handle Miss => NONE
         | HOL_ERR _ => NONE
  end

fun perform ctxt goal
      ({script, goal_frees, ...} : proof) =
  let
    val (assumptions, conclusion) = goal
    (* The goal as the search took it in: see blastRule.crossed_conv. *)
    val conclusion_spelling = blastRule.crossed_conv conclusion
    val spellings = map blastRule.crossed_conv assumptions
    val eigens = ref (Redblackmap.mkDict String.compare)
    val cited = Context.Data.get clasetLib.assumed_hypotheses ctxt
    (* Search names are private, but any spelling of a HOL variable is
       legal in a goal or a cited hypothesis. Choose replay names once,
       at the binder, and translate rule instances through that choice. *)
    val used_names = Portable.HOLSusp.delay (fn () =>
      let
        fun add (v, names) = HOLset.add (names, #1 (dest_var v))
        val fixed = Redblackmap.foldl (fn (_, v, names) => add (v, names))
          (HOLset.empty String.compare) goal_frees
      in ref (HOLset.foldl add fixed (Term.FVL cited Term.empty_varset)) end)
    val unassigned = blastRule.newUnassigned ()
    fun translation name =
      case Redblackmap.peek (goal_frees, name) of
          SOME free => free
        | NONE =>
            (case Redblackmap.peek (!eigens, name) of
                 SOME variable => variable
               | NONE =>
                   failure "translation" "a Skolem has no HOL variable yet")
    fun register (skolem, ty) =
      let
        val used = Portable.HOLSusp.force used_names
        fun taken name = HOLset.member (!used, name)
        val v =
          Term.gen_variant taken "register" [] (mk_var ("%" ^ skolem, ty))
        val name = #1 (dest_var v)
      in
        used := HOLset.add (!used, name);
        eigens := Redblackmap.insert (!eigens, skolem, v);
        name
      end

    val remaining = ref script
    fun next () =
      case !remaining of
          step :: rest => (remaining := rest; step)
        | [] => failure "perform" "the script ends with goals open"

    fun prove current = run (next ()) current

    and close current (children, validation) =
      clasetNorm.align_goal current (validation (map prove children))

    and run step current =
      case step of
          blastSearch.HypSubst {equality, changed, side} =>
            close current
              (clasetReplay.BLAST_HYP_SUBST_TAC_AT
                 {position = equality, changed = changed, side = side}
                 current ctxt)
        | blastSearch.CloseAssume {assumption} =>
            close current
              (clasetReplay.strict_assumption_action assumption
                 clasetMeta.empty current ctxt)
        | blastSearch.CloseContradiction {negative, positive} =>
            close current
              (clasetReplay.contradiction_action (negative, positive)
                 clasetMeta.empty current ctxt)
        | blastSearch.DeferGoal =>
            close current (clasetReplay.GOAL_NEGATION_TAC current ctxt)
        | blastSearch.SafeRule {rule, duplicate, major, ...} =>
            apply_rule duplicate major rule current
        | blastSearch.UnsafeRule {rule, duplicate, major, ...} =>
            apply_rule duplicate major rule current

    and apply_rule duplicate major (rule : blastRule.tableau_rule)
          (current as (_, w)) =
      case #origin rule of
          blastRule.ImpIntro => close current (Tactic.DISCH_TAC current ctxt)
        | blastRule.AllIntro =>
            let
              val skolem =
                case #eigens (blastRule.resolveProvenance rule) of
                    [[binder]] => skolem_name binder
                  | _ =>
                      failure "apply_rule"
                        "an introduction of a universal binds no Skolem"
              val name = register (skolem, forall_type w)
            in
              close current (clasetReplay.GEN_NAMED_TAC name current ctxt)
            end
        | blastRule.Stored {is_elim, theorem} =>
            let
              val {instance, eigens = binders} =
                blastRule.resolveProvenance rule
              val instance =
                case instance of
                    SOME instance => instance
                  | NONE =>
                      failure "apply_rule" "a stored rule has no instance"
              val duplicated = duplicate andalso is_elim
              val stated_theorem =
                if duplicated then clasetRules.REV_DUP_ELIM_RULE theorem
                else theorem
              val (instantiated, prefixes) =
                instantiate unassigned translation w
                  (statement_of is_elim stated_theorem) instance
              val (premises, _) = strip_imp_only (concl instantiated)
              val minors = if is_elim then tl premises else premises
              fun names (premise, (descriptor, skolems)) =
                let
                  val bounds =
                    clasetReplay.exact_prefix_bounds descriptor premise
                  val skolem_names = map skolem_name skolems
                in
                  ListPair.mapEq
                    (fn (skolem, bound) => register (skolem, type_of bound))
                    (skolem_names, bounds)
                end
              val eigenvariables =
                ListPair.mapEq names
                  (minors, ListPair.zipEq (prefixes, binders))
              val (children, validation) =
                clasetReplay.rule_action
                  (fn _ =>
                     {theorem = instantiated, elim = is_elim,
                      consumed = major, parameters = [],
                      eigenvariables = eigenvariables,
                      prefixes = prefixes})
                  clasetMeta.empty current ctxt
              (* The duplicate's minor premises restate the major premise
                 first; the tableau queues it last. *)
              fun moved child =
                let
                  val (goals, move) =
                    clasetReplay.MOVE_ASSUMPTION_TO_BACK_TAC 1 child ctxt
                in
                  move [prove (single_child goals)]
                end
              val theorems =
                map (if duplicated then moved else prove) children
              fun step () =
                clasetNorm.align_goal current (validation theorems)
            in
              case (is_elim, children, theorems) of
                  (true, [child], [theorem]) =>
                    let
                      val kept = length (#1 current) - 1
                      val added = length (#1 child) - kept
                    in
                      (* A rule's hypothesis can be the assumption that the
                         step consumes, in another spelling. *)
                      if needless current added child theorem then
                        clasetNorm.align_goal current theorem
                      else step ()
                    end
                | _ => step ()
            end

    fun spelt equality = rhs (concl equality)
    val stated = (map spelt spellings, spelt conclusion_spelling)
    val spelt_theorem =
      case compact ctxt stated script of
          NONE => prove stated
        | SOME th => th
    val used = hypset spelt_theorem
    fun restate (assumption, equality, current) =
      if HOLset.member (used, spelt equality) then
        Drule.PROVE_HYP (EQ_MP equality (ASSUME assumption)) current
      else current
    val theorem =
      ListPair.foldl restate
        (EQ_MP (SYM conclusion_spelling) spelt_theorem)
        (assumptions, spellings)
    (* A rule keeps a hypothesis its branch does not pose
       ([clasetReplay.RULE_TAC]); the proof holds where the goal or the
       invocation's theorems assume it.  A cited hypothesis, like a goal
       assumption, may need its original spelling back. *)
    val assumed = assumptions @ cited
    fun accepted th = List.all (fn h => tmem h assumed) (hyp th)
    val theorem =
      if accepted theorem then theorem
      else
        let
          val restored = ListPair.foldl restate theorem
            (cited, map blastRule.crossed_conv cited)
        in
          if accepted restored then restored
          else failure "perform" "a rule hypothesis is not an assumption"
        end
  in
    ([], fn [] => theorem
          | _ => failure "perform" "a closed goal received theorems")
  end

fun reconstructWith ctxt goal proof = total (perform ctxt goal) proof

end
